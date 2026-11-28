#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
OUTPUT_DIR="${OUTPUT_DIR:-/tmp/thunderdb-mutable-trace-$(date +%s)}"
NODE_IMAGE="${NODE_IMAGE:-node:24-slim}"
DAFNY_IMAGE="${DAFNY_IMAGE:-xtrm0/dafny:4.11.0}"
TRACE="/output/workload.jsonl"
mkdir -p "$OUTPUT_DIR"

PERF_ARGS=(
  -e PERF_SEED=42
  -e PERF_DOCUMENTS=400000
  -e PERF_CUSTOMERS=10000
  -e PERF_DURATION=5
  -e PERF_UPDATE_RATE=0.175
  -e PERF_INSERT_RATE=0
  -e PERF_DELETE_RATE=0
  -e PERF_QUERY_LIMIT=50
  -e PERF_DENSITY=10
  -e PERF_ENABLE_RETRIEVAL=true
  -e PERF_REMOTE_WORKER=0
  -e PERF_PROGRESS_STEP=1000000
)

docker run --rm "${PERF_ARGS[@]}" \
  -e "PERF_TRACE_WRITE=$TRACE" \
  -v "$ROOT/thunderdb-ts:/work" \
  -v "$OUTPUT_DIR:/output" \
  -w /work \
  "$NODE_IMAGE" node --require ts-node/register src/perf.ts

sha256sum "$OUTPUT_DIR/workload.jsonl"
wc -l "$OUTPUT_DIR/workload.jsonl"

docker run --rm \
  --memory=3g --cpus=2 \
  "${PERF_ARGS[@]}" \
  -e "PERF_TRACE_INPUT=$TRACE" \
  -v "$ROOT/thunderdb-ts:/work" \
  -v "$OUTPUT_DIR:/output" \
  -w /work \
  "$NODE_IMAGE" node --require ts-node/register src/perf.ts | tee "$OUTPUT_DIR/typescript.txt"

docker run --rm \
  -v "$ROOT:/work" \
  -v "$OUTPUT_DIR:/output" \
  -w /work \
  "$DAFNY_IMAGE" \
  dafny build specs/dafny/ThunderDbMutablePerf.dfy --no-verify --allow-warnings -o /output/MutablePerfApi

docker run --rm \
  -v "$ROOT:/work" \
  -v "$OUTPUT_DIR:/output" \
  -w /work \
  "$DAFNY_IMAGE" \
  dotnet build specs/dafny/MutableTraceReplay.csproj -c Release -o /output/MutableTraceReplay

docker run --rm --memory=3g --cpus=2 \
  -v "$OUTPUT_DIR:/output" \
  "$DAFNY_IMAGE" \
  dotnet /output/MutableTraceReplay/MutableTraceReplay.dll "$TRACE" | tee "$OUTPUT_DIR/dafny.txt"

printf 'Trace and results: %s\n' "$OUTPUT_DIR"
