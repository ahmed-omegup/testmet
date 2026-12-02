#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
OUTPUT_DIR="${OUTPUT_DIR:-$(mktemp -d /tmp/thunderdb-dafny-fast.XXXXXX)}"
DAFNY_IMAGE="${DAFNY_IMAGE:-xtrm0/dafny:4.11.0}"
NODE_IMAGE="${NODE_IMAGE:-node:24-slim}"
RETRIEVAL_MODE="${RETRIEVAL_MODE:-deferred}"
STORE_MODE="${STORE_MODE:-memory}"
case "$RETRIEVAL_MODE" in
  deferred) REPLAY_ARGS=(--deferred) ;;
  synchronous) REPLAY_ARGS=() ;;
  *) printf 'Unknown RETRIEVAL_MODE: %s\n' "$RETRIEVAL_MODE" >&2; exit 2 ;;
esac
case "$STORE_MODE" in
  memory) ;;
  lmdb)
    if [[ "$RETRIEVAL_MODE" != deferred ]]; then
      printf 'LMDB requires deferred retrieval\n' >&2; exit 2
    fi
    REPLAY_ARGS+=(--lmdb) ;;
  *) printf 'Unknown STORE_MODE: %s\n' "$STORE_MODE" >&2; exit 2 ;;
esac
if [[ "$STORE_MODE" == memory ]]; then
  RUNTIME_IMAGE="${RUNTIME_IMAGE:-$DAFNY_IMAGE}"
else
  RUNTIME_IMAGE="${RUNTIME_IMAGE:-mcr.microsoft.com/dotnet/runtime:9.0-noble}"
fi
mkdir -p "$OUTPUT_DIR"

if [[ $# -gt 1 ]]; then
  printf 'usage: bash specs/dafny-fast/run-trace.sh [workload.jsonl]\n' >&2
  exit 2
fi
if [[ $# -eq 1 ]]; then
  cp -- "$1" "$OUTPUT_DIR/workload.jsonl"
else
  docker run --rm \
    -e PERF_SEED=42 -e PERF_DOCUMENTS=400000 -e PERF_CUSTOMERS=10000 \
    -e PERF_DURATION=5 -e PERF_UPDATE_RATE=0.175 -e PERF_INSERT_RATE=0 \
    -e PERF_DELETE_RATE=0 -e PERF_QUERY_LIMIT=50 -e PERF_DENSITY=10 \
    -e PERF_TRACE_WRITE=/output/workload.jsonl \
    -v "$ROOT/thunderdb-ts:/work" -v "$OUTPUT_DIR:/output" -w /work \
    "$NODE_IMAGE" node --require ts-node/register src/perf.ts
fi

sha256sum "$OUTPUT_DIR/workload.jsonl"
docker run --rm -v "$ROOT:/work" -v "$OUTPUT_DIR:/output" -w /work \
  "$DAFNY_IMAGE" dafny build specs/dafny-fast/EngineSmoke.dfy --no-verify --allow-warnings -o /output/FastEngineSmoke
docker run --rm -v "$ROOT:/work" -v "$OUTPUT_DIR:/output" -w /work \
  "$DAFNY_IMAGE" dotnet build specs/dafny-fast/TraceReplay.csproj -c Release -o /output/FastTraceReplay -p:BaseIntermediateOutputPath=/output/replay-obj/
printf 'Retrieval mode: %s\n' "$RETRIEVAL_MODE"
printf 'Store mode: %s\n' "$STORE_MODE"
docker run --rm --memory=3g --cpus=2 -v "$OUTPUT_DIR:/output" \
  "$RUNTIME_IMAGE" dotnet /output/FastTraceReplay/TraceReplay.dll "${REPLAY_ARGS[@]}" /output/workload.jsonl

if [[ "${CHECK_EVENTS:-0}" == 1 ]]; then
  docker run --rm --memory=3g --cpus=2 -v "$OUTPUT_DIR:/output" \
    "$RUNTIME_IMAGE" dotnet /output/FastTraceReplay/TraceReplay.dll --trace "${REPLAY_ARGS[@]}" /output/workload.jsonl > "$OUTPUT_DIR/events.jsonl"
  docker run --rm --memory=3g --cpus=2 -v "$ROOT/thunderdb-ts:/work" -v "$OUTPUT_DIR:/output" -w /work \
    "$NODE_IMAGE" npm run compare:dafny -- --records-file /output/events.jsonl
fi
printf 'Trace and build: %s\n' "$OUTPUT_DIR"