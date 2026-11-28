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

  private static int Main(string[] args) {
    if (args.Length != 1) {
      Console.Error.WriteLine("usage: MutableTraceReplay <trace.jsonl>");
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
