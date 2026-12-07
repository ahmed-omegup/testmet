# Working Instructions (Persistent)

Last updated: 2026-03-05

This document persists user instructions and our operating agreements. It is authoritative for how we build, communicate, and evolve the system.

## Transparency & Communication
- MUST: Clearly state what is implemented vs. what is planned or not implemented yet. No silent omissions.
- MUST: When a feature is discussed but deferred, record it here and in the roadmap with status.
- MUST: Summarize protocol or behavior changes in PRs/commits and reference the relevant spec section.

## Instruction Retention
- MUST: Persist any instruction given by the user into this file promptly (with date) and adjust specs/roadmap as needed.
- MUST: Keep this file up to date and link it from `specs/README.md`.

## Protocol Agreements
- Notifications over WebSocket (connection-centric):
  - added: `{ type: "added", id, new: { score?, timestamp? } }`
  - updated: `{ type: "updated", id, old: { score?, timestamp? }, new: { score?, timestamp? } }`
  - removed: `{ type: "removed", id, old: { score?, timestamp? } }`
- Subscribed/Unsubscribed server messages include `query_id`; other notifications do not carry `query_id`.
- Keep `waitRegistered`, `rankResult`, and `rangeCountResult` message types for ad-hoc queries and tests.

## Internal Representation & Storage
- Connection IDs are `u64` internally; encoded as fixed 8-byte big-endian in LMDB keys. JSON boundary may expose connection_id as string.
- LMDB map size is configurable via env: `LMDB_MAP_SIZE_BYTES` or `LMDB_MAP_SIZE_MB` (default 10GB).
- Timestamp is a normal field; no special-casing in notifications beyond inclusion in DocState.
- Default subscription limit for tests uses `u32::MAX` unless explicitly specified.

## Multiplexing & Notification Semantics
- Authoritative state: two LMDB maps track (conn,query,doc) transitions and per-(doc,conn) counts.
- Notifications are driven strictly by per-connection counts (0↔>0) rather than per-query payloads.
- Overlapping queries per connection are correctly handled; counts verified by unit tests.

## Hole-Filling (Top-K / Limited Queries)
- Current status: proactive backfill for limited queries is NOT implemented yet.
  - Initial subscribe seeds documents from DB.
  - Inserts/updates add when they cross into a query; deletes emit removed but do not proactively fetch replacements.
- Planned (Roadmap Phase 2): implement a refill job to fill holes for queries with finite `num_docs`.
  - First approach: DB-driven backfill on deficit (fetch next candidates and apply via state machine).
  - Optional: In-memory successor/k-th selection for faster local backfills.

## This Instruction (2025-11-15)
- “Please don’t let me be unaware; make it clear in your instructions. Store every instruction I give.”
  - Actioned: This file created; commitment to update on each new instruction. Transparency rules added above.

## This Instruction (2026-03-05)
- “Let’s do with Dafny what is already possible; start with docs index; then treap implementation.”
  - Actioned: added `specs/dafny/DocsIndexModel.dfy` for contract/reference semantics and `specs/dafny/DocsIndexTreap.dfy` for first treap implementation layer with verified checks.

## This Instruction (2026-03-05, later)
- “I meant the whole stack, not just the Doc Index Treap, try to reimplement the whole thunderdb-ts in Dafny, using clear structures and contracts, resolving the current problems in the ts implementation. Don't use similar DocsIndexBench-py, actually I want you to remove that folder you created to test the solution and use instead Dafny alone.”
  - Actioned: added `specs/dafny/ThunderDbStack.dfy` and `specs/dafny/ThunderDbStackBench.dfy` as the executable whole-stack Dafny worker path and pure-Dafny benchmark harness; removed the temporary Python-target benchmark artifacts from `/tmp`.

## This Instruction (2026-11-25)
- Inspect all branches and consolidate the latest useful work, resolving competing implementations with the eventual goal of implementing the intended whole system in Dafny.
- The `dafny-integration` branch combines `main3` with the source from `origin/binclean`. See the roadmap for the remaining branch differences, validation limits, and deferred work.
- Continue substantial work toward a high-performance Dafny implementation whose intended behavior is fully proved. Distinguish checked contracts, executable tests, assumptions, and unproved behavior; do not trade correctness for speed.
- Resolve the performance gap and keep progressing toward the full verified-system goal; use equivalent workloads and report remaining limitations explicitly.
- Continue with a shared workload and output comparison, then optimize toward TypeScript performance without weakening the verification goal.

## This Instruction (2026-11-26)
- Prioritize proving whole-system correctness over performance and other work. Record proved contracts, assumptions, and remaining gaps explicitly.
- Continue the per-query delivery proof while monitoring runtime performance; proof-only changes must not silently add execution overhead.
- Address missing-document handling and retrieval load failures; distinguish authoritative absence from retryable failure and report the remaining proof and integration gaps.

## This Instruction (2026-11-30)
- The goal is a fully proved implementation; create a complete plan and track progress against it. Preserve the separate implementation versions and keep performance checks alongside the correctness work. See `specs/dafny-fast/VERIFICATION_PLAN.md`.
- Keep verification from exhausting the user's machine: run Docker verification with at most one CPU, 1 GiB of RAM, no container swap, one Dafny solver core, and an overall timeout unless the user approves a different budget. Treat timeouts as incomplete checks.

## This Instruction (2026-12-06)
- “Make this checks e2e, including callers establishing the relevant membership and absence preconditions. Full top-k/event refinement and service-level reachability.
After making sure the required behaviour is rigorously formalized and proved, move to including the missing pieces including the different components and the postresql communication, everything that links between the final db (for now postgresql) and connections websockets”
- Actioned in progress: added and verified `TableIndexConsistent` for the synchronous in-memory Dafny path, including a composed two-insert caller and selected-document membership derivation for `AddQuery`; added a Dafny connection-projection model; began closing the PostgreSQL/WebSocket gaps. Full top-k/event refinement, mode-aware deferred/external callers, consistent PostgreSQL snapshot/WAL integration, LMDB atomicity, and end-to-end service tests remain open. Track completion in `specs/dafny-fast/VERIFICATION_PLAN.md` and `specs/change-events.md`.
  Focused `ChangeDeferredCore`, `ChangeDeferred`, and `ChangeDeferredExternal` body checks also pass, but verified callers establishing all deferred/external preconditions remain open. The focused `Change`/`AddQuery` proofs expose full index/table separation, and a caller composes query creation, a real Dafny engine insertion, and per-connection `Added` classification. The score-changing connection-event proof also passes in isolation; these are not full-suite or service-level proofs.
