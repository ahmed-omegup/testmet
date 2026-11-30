using System.Diagnostics;
using System.Globalization;
using System.Net;
using System.Net.Sockets;
using System.Numerics;
using System.Text.Json;
using FastEngine;

internal static class FastSocketWorker {
  private static BigInteger Number(JsonElement value) => value.ValueKind == JsonValueKind.String
    ? BigInteger.Parse(value.GetString()!, CultureInfo.InvariantCulture)
    : new BigInteger(value.GetInt64());

  private static BigInteger Score(JsonElement value) => Number(value.GetProperty("scoreValue"));

  private static async Task Send(StreamWriter writer, object message) {
    await writer.WriteLineAsync(JsonSerializer.Serialize(message));
  }

  private static async Task HandleClient(TcpClient client) {
    using (client)
    using (var stream = client.GetStream())
    using (var reader = new StreamReader(stream))
    using (var writer = new StreamWriter(stream) { AutoFlush = true }) {
      var engine = new Engine();
      engine.__ctor(0, 0);
      var handshake = false;
      var finished = false;
      var timer = new Stopwatch();
      long processed = 0, matches = 0, evictions = 0;
      string? line;
      while ((line = await reader.ReadLineAsync()) != null) {
        JsonDocument document;
        try { document = JsonDocument.Parse(line); }
        catch (JsonException) { await Send(writer, new { type = "error", message = "invalid json" }); continue; }
        using (document) {
          var root = document.RootElement;
          var type = root.TryGetProperty("type", out var typeValue) ? typeValue.GetString() : null;
          if (type == "hello") {
            if (handshake) { await Send(writer, new { type = "error", message = "duplicate hello" }); continue; }
            if (!root.TryGetProperty("version", out var version) || version.GetInt32() != 1) {
              await Send(writer, new { type = "error", message = "protocol version mismatch" });
              return;
            }
            handshake = true;
            timer.Start();
            await Send(writer, new { type = "hello", role = "worker", version = 1 });
            continue;
          }
          if (!handshake) { await Send(writer, new { type = "error", message = "handshake required" }); continue; }
          if (finished) { await Send(writer, new { type = "error", message = "run already ended" }); continue; }
          if (type == "end") {
            finished = true;
            var end = timer.Elapsed.TotalMilliseconds;
            await Send(writer, new { type = "summary", summary = new {
              matchEvents = matches, evictions, retrievalBatches = 0, retrievalDocs = 0,
              eventsProcessed = processed, startTs = 0, endTs = end
            } });
            continue;
          }
          if (type != "event") { await Send(writer, new { type = "error", message = "unknown message type" }); continue; }
          try {
            var item = root.GetProperty("item");
            switch (item.GetProperty("kind").GetString()) {
              case "seed-docs":
                foreach (var doc in item.GetProperty("docs").EnumerateArray())
                  engine.Seed(Number(doc.GetProperty("id")), Score(doc.GetProperty("state")));
                processed++;
                break;
              case "query-adds":
                foreach (var spec in item.GetProperty("specs").EnumerateArray()) {
                  engine.ranges.AddQuery(Number(spec.GetProperty("minScore")), Number(spec.GetProperty("maxScore")), Number(spec.GetProperty("limit")));
                  processed++;
                }
                break;
              case "query-removes":
                foreach (var id in item.GetProperty("ids").EnumerateArray()) {
                  var queryId = Number(id);
                  if (queryId >= 0) engine.RemoveQuery(queryId);
                  processed++;
                }
                break;
              case "doc-changes":
                foreach (var change in item.GetProperty("changes").EnumerateArray()) {
                  var oldState = change.GetProperty("old");
                  var newState = change.GetProperty("new");
                  var hasOld = oldState.ValueKind != JsonValueKind.Null;
                  var hasNew = newState.ValueKind != JsonValueKind.Null;
                  var result = engine.Change(Number(change.GetProperty("id")), hasOld, hasOld ? Score(oldState) : 0, hasNew, hasNew ? Score(newState) : 0);
                  if (result.dtor_matchedOld.Count > 0 || result.dtor_matchedNew.Count > 0 || result.dtor_evictions.Count > 0) {
                    matches++;
                    evictions += result.dtor_evictions.Count;
                  }
                  processed++;
                }
                break;
              default: throw new InvalidDataException("unknown item kind");
            }
          } catch (Exception error) when (error is JsonException or InvalidOperationException or FormatException or OverflowException or KeyNotFoundException or InvalidDataException) {
            await Send(writer, new { type = "error", message = "failed to ingest event" });
          }
        }
      }
    }
  }

  private static async Task Main() {
    var host = Environment.GetEnvironmentVariable("WORKER_HOST") ?? "0.0.0.0";
    var port = int.Parse(Environment.GetEnvironmentVariable("WORKER_PORT") ?? "4040", CultureInfo.InvariantCulture);
    var listener = new TcpListener(IPAddress.Parse(host), port);
    listener.Start();
    Console.WriteLine($"[worker] listening on {host}:{port}");
    while (true) {
      var client = await listener.AcceptTcpClientAsync();
      _ = HandleClient(client);
    }
  }
}