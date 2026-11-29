#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
OUTPUT_DIR="${OUTPUT_DIR:-/tmp/thunderdb-mutable-event-parity-$(date +%s)}"
NODE_IMAGE="${NODE_IMAGE:-node:24-slim}"
DAFNY_IMAGE="${DAFNY_IMAGE:-xtrm0/dafny:4.11.0}"
TRACE="/output/workload.jsonl"
PROFILE="${PARITY_PROFILE:-small}"
case "$PROFILE" in
  small)
    DOCUMENTS=1000
    CUSTOMERS=20
    DURATION=1
    UPDATE_RATE=0.25
    QUERY_LIMIT=100
    ;;
  full)
    DOCUMENTS=400000
    CUSTOMERS=10000
    DURATION=5
    UPDATE_RATE=0.175
    QUERY_LIMIT=50
    ;;
  *)
    echo "Unknown PARITY_PROFILE: $PROFILE (use small or full)" >&2
    exit 2
    ;;
esac
mkdir -p "$OUTPUT_DIR"

docker run --rm \
  -e PERF_SEED=42 \
  -e "PERF_DOCUMENTS=$DOCUMENTS" \
  -e "PERF_CUSTOMERS=$CUSTOMERS" \
  -e "PERF_DURATION=$DURATION" \
  -e "PERF_UPDATE_RATE=$UPDATE_RATE" \
  -e PERF_INSERT_RATE=0 \
  -e PERF_DELETE_RATE=0 \
  -e "PERF_QUERY_LIMIT=$QUERY_LIMIT" \
  -e PERF_DENSITY=10 \
  -e "PERF_TRACE_WRITE=$TRACE" \
  -v "$ROOT/thunderdb-ts:/work" \
  -v "$OUTPUT_DIR:/output" \
  -w /work \
  "$NODE_IMAGE" node --require ts-node/register src/perf.ts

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
  -v "$ROOT:/work" \
  -v "$OUTPUT_DIR:/output" \
  "$DAFNY_IMAGE" \
  dotnet /output/MutableTraceReplay/MutableTraceReplay.dll --trace "$TRACE" > "$OUTPUT_DIR/dafny-events.jsonl"

npm --prefix "$ROOT/thunderdb-ts" run compare:dafny -- --records-file "$OUTPUT_DIR/dafny-events.jsonl"
printf 'Trace and Dafny events: %s\n' "$OUTPUT_DIR"
