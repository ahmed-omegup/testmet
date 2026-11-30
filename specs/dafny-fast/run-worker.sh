#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
OUTPUT_DIR="${OUTPUT_DIR:-$(mktemp -d /tmp/thunderdb-dafny-worker.XXXXXX)}"
DAFNY_IMAGE="${DAFNY_IMAGE:-xtrm0/dafny:4.11.0}"
BIND_HOST="${WORKER_BIND_HOST:-127.0.0.1}"
PORT="${WORKER_PORT:-4040}"
mkdir -p "$OUTPUT_DIR"

docker run --rm -v "$ROOT:/work" -v "$OUTPUT_DIR:/output" -w /work \
  "$DAFNY_IMAGE" dafny build specs/dafny-fast/EngineSmoke.dfy --no-verify --allow-warnings -o /output/FastEngineSmoke
docker run --rm -v "$ROOT:/work" -v "$OUTPUT_DIR:/output" -w /work \
  "$DAFNY_IMAGE" dotnet build specs/dafny-fast/SocketWorker.csproj -c Release -o /output/FastSocketWorker -p:BaseIntermediateOutputPath=/output/worker-obj/
printf 'Worker listening on %s:%s; build: %s\n' "$BIND_HOST" "$PORT" "$OUTPUT_DIR"
docker run --rm --memory=3g --cpus=2 -p "$BIND_HOST:$PORT:4040" -v "$OUTPUT_DIR:/output" \
  "$DAFNY_IMAGE" dotnet /output/FastSocketWorker/SocketWorker.dll