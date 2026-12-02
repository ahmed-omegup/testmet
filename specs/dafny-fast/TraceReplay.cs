using System.Diagnostics;
using System.Globalization;
using System.Numerics;
using System.Text;
using System.Text.Json;
using FastEngine;
using LightningDB;

internal static class FastTraceReplay {
  private sealed record Doc(long Id, long Score);
  private sealed record Item(string Kind, Doc[]? Docs = null, long Id = 0, long? Old = null,
    long? New = null, long Min = 0, long Max = 0, long Limit = 0);

  private sealed class LmdbStore : IDisposable {
    private readonly string directory;
    private readonly LightningEnvironment environment;
    private readonly LightningDatabase database;

    public LmdbStore() {
      directory = Path.Combine(Path.GetTempPath(), "thunderdb-fast-" + Guid.NewGuid().ToString("N"));
      environment = new LightningEnvironment(directory, new EnvironmentConfiguration { MapSize = 2L * 1024 * 1024 * 1024 });
      environment.Open(EnvironmentOpenFlags.NoSync | EnvironmentOpenFlags.NoMetaSync | EnvironmentOpenFlags.NoMemoryInitialization);
      using var transaction = environment.BeginTransaction();
      database = transaction.OpenDatabase();
      Check(transaction.Commit());
    }

    private static void Check(MDBResultCode result) {
      if (result != MDBResultCode.Success) throw new InvalidOperationException($"LMDB error: {result}");
    }

    private static byte[] Key(long id) => Encoding.UTF8.GetBytes(id.ToString(CultureInfo.InvariantCulture));
    private static byte[] Value(long score) => JsonSerializer.SerializeToUtf8Bytes(new { scoreValue = score });

    public void Seed(Doc[] docs) {
      if (docs.Length == 0) return;
      using var transaction = environment.BeginTransaction();
      foreach (var doc in docs) Check(transaction.Put(database, Key(doc.Id), Value(doc.Score)));
      Check(transaction.Commit());
    }

    public void Change(long id, long? score) {
      using var transaction = environment.BeginTransaction();
      var result = score.HasValue
        ? transaction.Put(database, Key(id), Value(score.Value))
        : transaction.Delete(database, Key(id));
      if (result != MDBResultCode.NotFound || score.HasValue) Check(result);
      Check(transaction.Commit());
    }

    public List<_ILoadedDocument> Load(Dafny.ISequence<BigInteger> ids) {
      var loaded = new List<_ILoadedDocument>();
      using var transaction = environment.BeginTransaction(TransactionBeginFlags.ReadOnly);
      foreach (var id in ids) {
        var (result, _, value) = transaction.Get(database, Key(checked((long)id)));
        if (result == MDBResultCode.NotFound) continue;
        Check(result);
        using var document = JsonDocument.Parse(value.AsSpan().ToArray());
        var score = Number(document.RootElement.GetProperty("scoreValue"));
        loaded.Add(LoadedDocument.create_LoadedDocument(id, score));
      }
      return loaded;
    }

    public void Dispose() {
      database.Dispose();
      environment.Dispose();
      Directory.Delete(directory, true);
    }
  }

  private static long Number(JsonElement value) => value.ValueKind == JsonValueKind.String
    ? long.Parse(value.GetString()!, CultureInfo.InvariantCulture) : value.GetInt64();

  private static long? Score(JsonElement value) => value.ValueKind == JsonValueKind.Null
    ? null : Number(value.GetProperty("scoreValue"));

  private static List<Item> Load(string path) {
    var items = new List<Item>();
    foreach (var line in File.ReadLines(path)) {
      if (string.IsNullOrWhiteSpace(line)) continue;
      using var document = JsonDocument.Parse(line);
      var root = document.RootElement;
      switch (root.GetProperty("kind").GetString()) {
        case "seed-docs":
          items.Add(new Item("seed-docs", root.GetProperty("docs").EnumerateArray()
            .Select(doc => new Doc(Number(doc.GetProperty("id")), Number(doc.GetProperty("state").GetProperty("scoreValue")))).ToArray()));
          break;
        case "query-adds":
          foreach (var spec in root.GetProperty("specs").EnumerateArray())
            items.Add(new Item("query-add", Min: Number(spec.GetProperty("minScore")), Max: Number(spec.GetProperty("maxScore")), Limit: Number(spec.GetProperty("limit"))));
          break;
        case "query-removes":
          foreach (var id in root.GetProperty("ids").EnumerateArray()) items.Add(new Item("query-remove", Id: Number(id)));
          break;
        case "doc-changes":
          foreach (var change in root.GetProperty("changes").EnumerateArray())
            items.Add(new Item("doc-change", Id: Number(change.GetProperty("id")), Old: Score(change.GetProperty("old")), New: Score(change.GetProperty("new"))));
          break;
        default: throw new InvalidDataException("Unknown trace record kind");
      }
    }
    return items;
  }

  private static long Safe(BigInteger value) {
    var number = checked((long)value);
    if (number < -9007199254740991L || number > 9007199254740991L) throw new InvalidDataException("Trace integer exceeds JavaScript safe integer range");
    return number;
  }

  private static object Input(Item item) => item.Kind switch {
    "seed-docs" => new { kind = item.Kind, docs = item.Docs!.Select(doc => new { id = doc.Id, score = doc.Score }).ToArray() },
    "query-add" => new { kind = item.Kind, minScore = item.Min, maxScore = item.Max, limit = item.Limit },
    "query-remove" => new { kind = item.Kind, id = item.Id },
    _ => new { kind = item.Kind, id = item.Id, old = item.Old, @new = item.New }
  };

  private static object RetrievalEvent(Dafny.ISequence<_IRetrieval> retrievals) => new {
    kind = "retrieval",
    docs = retrievals.Select(doc => new { docId = Safe(doc.dtor_docId), score = Safe(doc.dtor_score), queries = new[] { Safe(doc.dtor_queryId) } }).ToArray()
  };

  private static Dafny.ISequence<_IRetrievedDocument> Drain(Engine engine, LmdbStore? store) {
    engine.BeginRetrieval(out var started, out _, out var ids);
    if (!started) return Dafny.Sequence<_IRetrievedDocument>.Empty;
    var loaded = store?.Load(ids) ?? new List<_ILoadedDocument>();
    if (store == null) {
      foreach (var id in ids) {
        engine.Lookup(id, out var found, out var score);
        if (found) loaded.Add(LoadedDocument.create_LoadedDocument(id, score));
      }
    }
    return engine.FinishRetrieval(Dafny.Helpers.SeqFromArray(loaded.ToArray()));
  }

  private static int Main(string[] args) {
    var trace = args.Contains("--trace");
    var deferred = args.Contains("--deferred");
    var lmdb = args.Contains("--lmdb");
    var paths = args.Where(arg => arg != "--trace" && arg != "--deferred" && arg != "--lmdb").ToArray();
    if (paths.Length != 1 || args.Length != 1 + (trace ? 1 : 0) + (deferred ? 1 : 0) + (lmdb ? 1 : 0) || (lmdb && !deferred)) {
      Console.Error.WriteLine("usage: TraceReplay [--trace] [--deferred [--lmdb]] <workload.jsonl>");
      return 2;
    }
    var items = Load(paths[0]);
    var documentCapacity = items.Where(item => item.Kind == "seed-docs").Sum(item => item.Docs!.Length)
      + items.Count(item => item.Kind == "doc-change" && item.Old == null && item.New != null);
    var queryCapacity = items.Count(item => item.Kind == "query-add");
    var engine = new Engine();
    engine.__ctor(lmdb ? 0 : documentCapacity, queryCapacity);
    using var store = lmdb ? new LmdbStore() : null;
    long matches = 0, evictions = 0, retrievalBatches = 0, retrievalDocs = 0;
    var allocatedBefore = GC.GetTotalAllocatedBytes(true);
    var gen0Before = GC.CollectionCount(0);
    var gen1Before = GC.CollectionCount(1);
    var gen2Before = GC.CollectionCount(2);
    var stopwatch = Stopwatch.StartNew();
    foreach (var item in items) {
      var events = trace ? new List<object>() : null;
      BigInteger queryId = 0;
      Dafny.ISequence<_IRetrieval> retrievals = Dafny.Sequence<_IRetrieval>.Empty;
      switch (item.Kind) {
        case "seed-docs":
          if (store != null) store.Seed(item.Docs!);
          foreach (var doc in item.Docs!) {
            if (store != null) engine.SeedExternal(doc.Id, doc.Score);
            else engine.Seed(doc.Id, doc.Score);
          }
          break;
        case "query-add":
          if (deferred) queryId = engine.AddQueryDeferred(item.Min, item.Max, item.Limit);
          else engine.AddQuery(item.Min, item.Max, item.Limit, out queryId, out retrievals);
          break;
        case "query-remove":
          if (item.Id >= 0) engine.RemoveQuery(item.Id);
          break;
        case "doc-change":
          if (store != null) store.Change(item.Id, item.New);
          var result = store != null
            ? engine.ChangeDeferredExternal(item.Id, item.Old.HasValue, item.Old ?? 0, item.New.HasValue, item.New ?? 0)
            : deferred ? engine.ChangeDeferred(item.Id, item.Old.HasValue, item.Old ?? 0, item.New.HasValue, item.New ?? 0)
            : engine.Change(item.Id, item.Old.HasValue, item.Old ?? 0, item.New.HasValue, item.New ?? 0);
          if (result.dtor_matchedOld.Count > 0 || result.dtor_matchedNew.Count > 0 || result.dtor_evictions.Count > 0) {
            matches++;
            evictions += result.dtor_evictions.Count;
            if (trace) events!.Add(new {
              kind = "match", docId = Safe(result.dtor_docId),
              old = result.dtor_hasOld ? Safe(result.dtor_oldScore) : (long?)null,
              @new = result.dtor_hasNew ? Safe(result.dtor_newScore) : (long?)null,
              matchesOld = result.dtor_matchedOld.Select(Safe).ToArray(),
              matchesNew = result.dtor_matchedNew.Select(Safe).ToArray(),
              evictions = result.dtor_evictions.Select(eviction => new[] { Safe(eviction.dtor_queryId), Safe(eviction.dtor_docId) }).ToArray()
            });
          }
          if (!deferred) retrievals = result.dtor_retrievals;
          break;
      }
      if (retrievals.Count > 0) {
        retrievalBatches++;
        retrievalDocs += retrievals.Count;
        if (trace) events!.Add(RetrievalEvent(retrievals));
      }
      if (deferred) {
        var grouped = Drain(engine, store);
        if (grouped.Count > 0) {
          retrievalBatches++;
          retrievalDocs += grouped.Count;
          if (trace) events!.Add(new {
            kind = "retrieval",
            docs = grouped.Select(doc => new { docId = Safe(doc.dtor_docId), score = Safe(doc.dtor_score), queries = doc.dtor_queries.Select(Safe).ToArray() }).ToArray()
          });
        }
      }
      if (trace) Console.WriteLine(JsonSerializer.Serialize(new { input = Input(item), queryId = Safe(queryId), events }));
    }
    stopwatch.Stop();
    if (!trace) {
      var allocated = GC.GetTotalAllocatedBytes(true) - allocatedBefore;
      Console.WriteLine($"items={items.Count} elapsed_ms={stopwatch.Elapsed.TotalMilliseconds:F3} matches={matches} evictions={evictions} retrievalBatches={retrievalBatches} retrievalDocs={retrievalDocs} allocatedBytes={allocated} gc0={GC.CollectionCount(0) - gen0Before} gc1={GC.CollectionCount(1) - gen1Before} gc2={GC.CollectionCount(2) - gen2Before}");
    }
    return 0;
  }
}