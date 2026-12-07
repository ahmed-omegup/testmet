# Performance-first Dafny port

The [verification plan](VERIFICATION_PLAN.md) tracks proved contracts, remaining
milestones, and trusted boundaries for this implementation.

This independent port leaves the existing Dafny engines unchanged. It contains
mutable document and query treaps, a mutable query registry and document table,
change/eviction/refill processing, and a pending/processing retrieval state
machine. The .NET replay host supplies the trace and controls retrieval batches.
Treap sources and their smoke tests are in [treaps/](treaps/).
`RangeQueries` accepts `DocIndex` and `QueryIndex` implementations defined in
[`Indexes.dfy`](Indexes.dfy); the engine supplies the treap adapters from
[`DocsIndex.dfy`](DocsIndex.dfy) and [`QueryIndex.dfy`](QueryIndex.dfy).
The adapters and every `RangeQueries` method verify under explicit
preconditions. Construction establishes document-update readiness for the empty
registry, and a verified smoke test exercises the first document insertion.
The engine's `Seed`, `SeedExternal`, `RemoveQuery`, and synchronous `AddQuery`
verify under explicit preconditions. `BeginRetrieval` and `FinishRetrieval`
verify under a valid worker precondition; finish proves soundness and coverage
of loaded documents, unique output document IDs, and selection of the first
loaded score for duplicate IDs. Output follows the processing batch order,
omitting entries without a loaded document.
`Change` and `ChangeCore` also verify under explicit ownership,
registry, document membership and removal-readiness preconditions, preserving
table and index validity and the exact document pair-set update. Verified smoke
tests compose construction with two additions, an initial query, and retrieval
start/finish. The deferred query and change callers (`AddQueryDeferred`,
`ChangeDeferredCore` and its wrappers) also verify, under worker validity and
footprint-separation preconditions, preserving index and worker validity. The
complete range-query lifecycle is not yet proved.
The document treap separates its view model and proofs, node/core operations,
insertion, removal, and rank/range operations into refinement modules.
Verify all stages with
`dafny verify specs/dafny-fast/treaps/DocsTreap.dfy --verify-included-files`.

The engine uses Dafny `int`, compiled to .NET `BigInteger`. The replay host
accepts integer scores and IDs within signed 64-bit range; the TS score type also
allows fractional values, which this host does not support. Methods marked
`{:verify false}` are not proved. The TCP worker implements the TS benchmark
protocol with retrieval disabled, matching the default TS socket worker. It uses
the in-memory document table. The replay host also offers an LMDB-backed mode;
the TCP worker and a production asynchronous I/O scheduler do not use it.

The engine's change result carries the document ID, before/after presence and
scores, matched query IDs, evictions, and retrieval requests. This is an
internal value-bearing result, not a client wire event; the TCP worker still
uses the benchmark protocol and does not deliver per-document notifications.

## Injected snapshot source

[`ServicePlugins.dfy`](ServicePlugins.dfy) defines the snapshot-source contract
and an in-memory implementation. [`ServiceBootstrap.dfy`](ServiceBootstrap.dfy)
injects a source and seeds a new engine with exactly its unique documents, or
returns the source error without creating an engine. The
[`PostgresSnapshotSource.cs`](PostgresSnapshotSource.cs) adapter captures one
read-only, repeatable-read snapshot and caches it. It expects
`public.docs(id, score)` with non-null PostgreSQL integer values and rejects
duplicate IDs or other types. It does not read column families.

The C# adapter, Npgsql and PostgreSQL are trusted, not Dafny-proved. This is
only a snapshot: there is no coordinated WAL position, change-stream plugin,
durable outbox, WebSocket delivery or full service proof. The ghost outbox in
[`ServiceRefinement.dfy`](ServiceRefinement.dfy) is a conditional model, not
an implemented queue. Its increasing sequence numbers are abstract and are
not PostgreSQL LSNs. It models the changed document only, not top-k evictions
or retrievals affecting other documents.

To build and test the snapshot adapter, choose an absolute writable output
directory and an **empty disposable PostgreSQL database** (the smoke test
creates and alters `public.docs`):

```sh
export OUTPUT_DIR=/absolute/path/to/output
mkdir -p "$OUTPUT_DIR"
docker run --rm --cpus=1 --memory=1g --memory-swap=1g \
  -v "$PWD:/work:ro" -v "$OUTPUT_DIR:/output" -w /work xtrm0/dafny:4.11.0 \
  dafny build specs/dafny-fast/ServiceBootstrap.dfy --no-verify --allow-warnings \
  -o /output/ServiceBootstrapBuild
dotnet build specs/dafny-fast/PostgresSnapshotSmoke.csproj \
  --artifacts-path "$OUTPUT_DIR/artifacts" \
  -p:DafnyPluginAssembly="$OUTPUT_DIR/ServiceBootstrapBuild.dll"
POSTGRES_TEST_CONNECTION='Host=...;Username=...;Database=...' \
  dotnet "$OUTPUT_DIR/artifacts/bin/PostgresSnapshotSmoke/debug/PostgresSnapshotSmoke.dll"
```

The build command does not verify the Dafny program. Proof checks and their
limits are described in the [verification plan](VERIFICATION_PLAN.md).

## TCP worker

```sh
bash specs/dafny-fast/run-worker.sh
```

The worker listens on `127.0.0.1:4040` by default; `WORKER_BIND_HOST` and
`WORKER_PORT` change its host-side binding. It accepts the TS JSONL hello,
event, and end messages and returns the worker summary. Scores must be signed
64-bit integers. The worker does not persist documents across sessions.

In three full 400k trace sessions with 3 GB and 2 CPUs per worker, the TS remote
client reported 5.397, 4.677, and 4.700 seconds against this Dafny worker and
8.657, 8.606, and 8.723 seconds against the TS worker. Retrieval was disabled
and TS worker progress logging was disabled. Each session reported 319,092
matches and 437,463 evictions. The medians were 4.700 and 8.657 seconds; this
is not a retrieval-enabled or persistence-enabled comparison.

## Shared-trace benchmark

```sh
# Generate the 400k-document workload and run the deferred replay.
bash specs/dafny-fast/run-trace.sh

# Use an existing TS-generated JSONL trace and compare emitted content to TS.
CHECK_EVENTS=1 bash specs/dafny-fast/run-trace.sh /absolute/path/to/workload.jsonl

# Use LMDB for document storage and retrieval in deferred mode.
STORE_MODE=lmdb CHECK_EVENTS=1 bash specs/dafny-fast/run-trace.sh /absolute/path/to/workload.jsonl
```

Set `OUTPUT_DIR` to retain the trace and build at a chosen location. Set
`RETRIEVAL_MODE=synchronous` to use immediate ungrouped retrieval instead of the
default deferred mode. The script runs Dafny replay with 3 GB and 2 CPUs. The
replay parses the trace before timing and reports managed allocations and GC
counts. Deferred mode starts and completes a retrieval batch after each input;
it does not reproduce Node's real asynchronous scheduling.

LMDB mode uses LightningDB 0.24.0, a 2 GiB map, and the same relaxed sync flags
as the TS local benchmark. It batches seed writes, commits each document change,
and reads each retrieval batch in a read transaction. The database is temporary
and deleted after the replay; this is not a persistent service. LMDB replay
defaults to the `mcr.microsoft.com/dotnet/runtime:9.0-noble` image because the
LightningDB native library requires a newer glibc than the Dafny build image.
Override `RUNTIME_IMAGE` to select another compatible runtime image.

For a closer TS comparison, `PERF_SYNC_RETRIEVAL=1` makes the TS local runner
perform synchronous LMDB lookups, allowing its existing per-item event-loop
yield to drain each retrieval batch. `PERF_QUIET_PROGRESS=1` disables progress
logging. The default async retrieval behavior remains unchanged. The two hosts
still differ: TS yields to the event loop per item and uses its LMDB binding's
MessagePack encoding and compression; C# executes synchronously and stores
JSON without compression. Their bindings and read-transaction behavior also
differ, so this is not an exact engine-only or production comparison.

On a reconstructed historical-default trace (SHA-256
`1c2462ddc9cdda9e2ed9e02eb7fc4f6eab5efb7adf0d6065fad4acb60b6a5e57`), with
1,000,000 seeded documents, 100,000 queries, and 350,000 mixed changes, each
container limited to 3 GB and 2 CPUs, aligned TS runs took 33.442, 33.391, and
33.730 seconds; Dafny LMDB runs took 20.757, 20.592, and 20.800 seconds. Every
run reported 348,681 matches, 1,474,553 evictions, 396,877 retrieval batches,
and 5,948,025 retrieved documents. This trace is a reconstruction, not the
unrecorded historical workload in the original conclusions.

To repeat the aligned TS run on that trace, mount its directory at `/output`:

```sh
docker run --rm --memory=3g --cpus=2 \
  -e PERF_DOCUMENTS=1000000 -e PERF_CUSTOMERS=100000 -e PERF_DURATION=5 \
  -e PERF_UPDATE_RATE=0.05 -e PERF_INSERT_RATE=0.01 -e PERF_DELETE_RATE=0.01 \
  -e PERF_QUERY_LIMIT=50 -e PERF_DENSITY=10 -e PERF_REMOTE_WORKER=0 \
  -e PERF_ENABLE_RETRIEVAL=true -e PERF_SYNC_RETRIEVAL=1 -e PERF_QUIET_PROGRESS=1 \
  -e PERF_TRACE_INPUT=/output/historical-candidate.jsonl \
  -v "$PWD/thunderdb-ts:/work" -v /tmp:/output -w /work \
  node:24-slim node --require ts-node/register src/perf.ts
```

The LMDB-backed Dafny replay also passed the full 400,000-document shared-trace
event comparison: 360,098 steps, no match/query content mismatches and no
retrieval-association mismatches. Batch timing and delivery order are not checked.

On the shared 400,000-document, 10,000-query, 350,000-update trace (SHA-256
`fdac125cbed178e5cb8b166a495252124fc6d4674081eaef0157b28a9289ed13`), three
deferred replay runs took 5.267, 5.237, and 5.108 seconds, allocating about
1.14 GB each. Full event comparison reported zero per-step match/query content
mismatches and zero global retrieval-association mismatches across 360,098
items. Retrieval timing and batch boundaries are not compared. The TS replay
measured 16.456 seconds in a separate run, but includes LMDB and per-item
asynchronous scheduling, so this is not an engine-only or end-to-end speedup
claim.

Before the scratch-buffer change, Dafny replay took 30.688 seconds. A managed
profile showed substantial time in immutable-array creation and copying; the
generated C# converted the entire 10,000-entry query scratch array to a sequence
on each lookup. Starting the buffer at eight entries and growing on demand
eliminated those oversized copies for this workload.

## Smoke tests

Each `*Smoke.dfy` file has its own `Main`. For example:

```sh
docker run --rm -v "$PWD:/work" -v /tmp:/output -w /work xtrm0/dafny:4.11.0 \
  dafny build specs/dafny-fast/EngineSmoke.dfy --no-verify --allow-warnings -o /output/FastEngineSmoke
docker run --rm -v /tmp:/output xtrm0/dafny:4.11.0 dotnet /output/FastEngineSmoke.dll
```