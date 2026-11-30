# Performance-first Dafny port

This independent port leaves the existing Dafny engines unchanged. It contains
mutable document and query treaps, a mutable query registry and document table,
change/eviction/refill processing, and a pending/processing retrieval state
machine. The .NET replay host supplies the trace and controls retrieval batches.

The engine uses Dafny `int`, compiled to .NET `BigInteger`. The replay host
accepts integer scores and IDs within signed 64-bit range; the TS score type also
allows fractional values, which this host does not support. Methods marked
`{:verify false}` are not proved. This folder does not implement TS network
transport, LMDB persistence, or a production asynchronous I/O scheduler.

## Shared-trace benchmark

```sh
# Generate the 400k-document workload and run the deferred replay.
bash specs/dafny-fast/run-trace.sh

# Use an existing TS-generated JSONL trace and compare emitted content to TS.
CHECK_EVENTS=1 bash specs/dafny-fast/run-trace.sh /absolute/path/to/workload.jsonl
```

Set `OUTPUT_DIR` to retain the trace and build at a chosen location. Set
`RETRIEVAL_MODE=synchronous` to use immediate ungrouped retrieval instead of the
default deferred mode. The script runs Dafny replay with 3 GB and 2 CPUs. The
replay parses the trace before timing and reports managed allocations and GC
counts. Deferred mode starts and completes a retrieval batch after each input;
it does not reproduce Node's real asynchronous scheduling.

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