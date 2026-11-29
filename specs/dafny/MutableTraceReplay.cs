using System.Globalization;
using System.Numerics;
using System.Text.Json;
using System.Diagnostics;
using Dafny;
using ThunderDbMutable;
using ThunderDbStack;

internal static class MutableTraceReplay {
  private static BigInteger ReadInteger(JsonElement value) {
    return value.ValueKind == JsonValueKind.String
      ? BigInteger.Parse(value.GetString()!, CultureInfo.InvariantCulture)
      : new BigInteger(value.GetInt64());
  }

  private static _IMaybeDocState ReadState(JsonElement value) {
    if (value.ValueKind == JsonValueKind.Null) {
      return MaybeDocState.create_NoState();
    }
    return MaybeDocState.create_HasState(ReadInteger(value.GetProperty("scoreValue")));
  }

  private static List<_IStreamItem> LoadItems(string path) {
    var items = new List<_IStreamItem>();
    using var reader = File.OpenText(path);
    string? line;
    while ((line = reader.ReadLine()) is not null) {
      if (line.Length == 0) continue;
      using var document = JsonDocument.Parse(line);
      var root = document.RootElement;
      var kind = root.GetProperty("kind").GetString();
      switch (kind) {
        case "seed-docs": {
          var docsJson = root.GetProperty("docs");
          var docs = new _ISeedDoc[docsJson.GetArrayLength()];
          var index = 0;
          foreach (var doc in docsJson.EnumerateArray()) {
            docs[index++] = SeedDoc.create_SeedDoc(
              ReadInteger(doc.GetProperty("id")),
              ReadInteger(doc.GetProperty("state").GetProperty("scoreValue")));
          }
          items.Add(StreamItem.create_SeedDocsItem(Helpers.SeqFromArray(docs)));
          break;
        }
        case "query-adds": {
          foreach (var spec in root.GetProperty("specs").EnumerateArray()) {
            var querySpec = QuerySpec.create_QuerySpec(
              ReadInteger(spec.GetProperty("minScore")),
              ReadInteger(spec.GetProperty("maxScore")),
              ReadInteger(spec.GetProperty("limit")));
            items.Add(StreamItem.create_QueryAddItem(querySpec));
          }
          break;
        }
        case "query-removes": {
          foreach (var id in root.GetProperty("ids").EnumerateArray()) {
            items.Add(StreamItem.create_QueryRemoveItem(ReadInteger(id)));
          }
          break;
        }
        case "doc-changes": {
          foreach (var change in root.GetProperty("changes").EnumerateArray()) {
            items.Add(StreamItem.create_DocChangeItem(
              ReadInteger(change.GetProperty("id")),
              ReadState(change.GetProperty("old")),
              ReadState(change.GetProperty("new"))));
          }
          break;
        }
        default:
          throw new InvalidDataException($"Unsupported trace item kind: {kind}");
      }
    }
    return items;
  }

  private static long ToInt64(BigInteger value) => checked((long)value);

  private static long[] ToInt64Array(Dafny.ISequence<BigInteger> values) {
    var result = new long[values.Count];
    var index = 0;
    foreach (var value in values) result[index++] = ToInt64(value);
    return result;
  }

  private static long? ScoreOrNull(_IMaybeDocState state) {
    return state.is_HasState ? ToInt64(state.dtor_state) : null;
  }

  private static object ToTraceInput(_IStreamItem item) {
    if (item.is_SeedDocsItem) {
      var docs = new List<object>();
      foreach (var doc in item.dtor_docs) {
        docs.Add(new { id = ToInt64(doc.dtor_id), score = ToInt64(doc.dtor_state) });
      }
      return new { kind = "seed-docs", docs };
    }
    if (item.is_QueryAddItem) {
      var spec = item.dtor_spec;
      return new { kind = "query-add", minScore = ToInt64(spec.dtor_minScore), maxScore = ToInt64(spec.dtor_maxScore), limit = ToInt64(spec.dtor_limit) };
    }
    if (item.is_QueryRemoveItem) {
      return new { kind = "query-remove", id = ToInt64(item.dtor_id) };
    }
    return new {
      kind = "doc-change",
      id = ToInt64(item.dtor_id),
      old = ScoreOrNull(item.dtor_oldState),
      @new = ScoreOrNull(item.dtor_newState)
    };
  }

  private static object[] ToTraceEvents(Dafny.ISequence<_IDownstreamEvent> events) {
    var result = new List<object>();
    foreach (var downstream in events) {
      if (downstream.is_MatchEvent) {
        var payload = downstream.dtor_payload;
        result.Add(new {
          kind = "match",
          docId = ToInt64(payload.dtor_docId),
          old = ScoreOrNull(payload.dtor_oldState),
          @new = ScoreOrNull(payload.dtor_newState),
          matchesOld = ToInt64Array(payload.dtor_matchesOld),
          matchesNew = ToInt64Array(payload.dtor_matchesNew),
          evictions = payload.dtor_evictions.Select(eviction => new[] { ToInt64(eviction.dtor_queryId), ToInt64(eviction.dtor_docId) }).ToArray()
        });
      } else {
        result.Add(new {
          kind = "retrieval",
          docs = downstream.dtor_docs.Select(doc => new {
            docId = ToInt64(doc.dtor_docId),
            score = ToInt64(doc.dtor_state),
            queries = ToInt64Array(doc.dtor_queries)
          }).ToArray()
        });
      }
    }
    return result.ToArray();
  }

  private static int EmitTrace(List<_IStreamItem> items) {
    var engine = new MutableEngine();
    engine.__ctor(new BigInteger(524288), new BigInteger(10000));
    foreach (var item in items) {
      engine.ProcessItem(item, out var events, out var queryId);
      Console.WriteLine(JsonSerializer.Serialize(new {
        input = ToTraceInput(item),
        queryId = ToInt64(queryId),
        events = ToTraceEvents(events)
      }));
    }
    return 0;
  }

  private static int Main(string[] args) {
    if (args.Length == 2 && args[0] == "--trace") {
      return EmitTrace(LoadItems(args[1]));
    }
    if (args.Length != 1) {
      Console.Error.WriteLine("usage: MutableTraceReplay [--trace] <trace.jsonl>");
      return 2;
    }

    var items = LoadItems(args[0]);
    var engine = new MutableEngine();
    engine.__ctor(new BigInteger(524288), new BigInteger(10000));
    long matches = 0;
    long evictions = 0;
    long retrievalBatches = 0;
    long retrievalDocs = 0;

    var stopwatch = Stopwatch.StartNew();
    foreach (var item in items) {
      engine.ProcessItem(item, out var events, out _);
      foreach (var downstream in events) {
        if (downstream.is_MatchEvent) {
          matches++;
          evictions += downstream.dtor_payload.dtor_evictions.Count;
        } else if (downstream.is_RetrievalEvent) {
          retrievalBatches++;
          retrievalDocs += downstream.dtor_docs.Count;
        }
      }
    }
    stopwatch.Stop();

    Console.WriteLine($"items={items.Count} elapsed_ms={stopwatch.Elapsed.TotalMilliseconds:F3} matches={matches} evictions={evictions} retrievalBatches={retrievalBatches} retrievalDocs={retrievalDocs}");
    return 0;
  }
}
