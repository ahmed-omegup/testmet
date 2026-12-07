# Connection-Centric Change Notifications (Current Spec)

This document describes the current, connection-centric event model used by the B-Tree PubSub worker. It supersedes earlier query-centric “ChangeEvent” drafts.

## Goals
- Notify each connection about document changes it cares about.
- Keep queries as internal routing state only; they MUST NOT appear in the payload.
- Scale via LMDB multiplexing and binary keys; support u32 document IDs end-to-end.

## Payloads (WebSocket)
- `added`: `{"type":"added","id":u32,"new":DocState}`
- `updated`: `{"type":"updated","id":u32,"old":DocState,"new":DocState}`
- `removed`: `{"type":"removed","id":u32,"old":DocState}`
- `DocState`: `{"score":i32|null,"timestamp":i32|null}`

Missing metadata is serialized as `null`; query IDs are not included.
- No `query_id` is included. A connection may have multiple queries; the server deduplicates per-connection and emits a single event per document change.

## Semantics
- Insert: emit `added` to every connection that has at least one query matching the new document.
- Update: for every connection, compute before/after membership across all its queries for this document:
  - If it transitions from not-watched → watched: emit `added`.
  - If it stays watched: emit `updated` (with new score/timestamp).
  - If it transitions from watched → not-watched: emit `removed`.
- Delete: emit `removed` to every connection that was watching the document.

## Routing and Multiplexing
- In-memory index: `RangeQueryIndex` tracks query definitions and which documents they match; it also maps `query_id -> {connections}`.
- LMDB:
  - `connection_documents` (Bytes → I8): key `[conn][0x00][query_id:BE u32][doc_id:BE u32]` → state (-1,0,1)
  - `document_connections` (Bytes → U32): key `[doc_id:BE u32][0x00][conn]` → per-connection refcount
  - State machine: replication inserts/updates set state→1; DB backfill applies -1→0, 0→1, 1→1; deletions drop the key or set -1 and decrement counts.
  - Keys are binary for performance; IDs are `u32`.

## Type Discipline
- Document IDs: `u32` everywhere (DB INTEGER, replication decode, indexes, LMDB keys, notifications).
- Query IDs: internal only (u32); never exposed in notifications.

## Ordering & Idempotency
- Events follow logical replication order; per-connection dedup ensures at most one event per document change.
- Clients can treat `updated` idempotently and recompute view state.

## Backfill / Subscription
- On subscribe, the server queries the DB and applies results to LMDB using the state machine, then sends `{ type: "subscribed", initial_count }`.
- Subsequent replication changes drive `added`/`updated`/`removed`.

## PostgreSQL-to-WebSocket Refinement Contract (In Progress)

The logical PostgreSQL commit is the source-of-truth ordering point. For each
committed document change, the worker must apply the old-to-new transition to
the document/query indexes and LMDB before making its notification visible to
WebSocket senders. Processing must preserve commit order for each document and
for every connection's outbound stream.

For a document and connection, define the reference count as the number of
distinct subscribed query IDs that currently select/match that document. The
count is derived from the query engine's old/new match sets and the
`query_id -> connections` relation. A connection receives exactly one event
per document transition:

- `0 -> positive`: `added`
- `positive -> positive`: `updated`
- `positive -> 0`: `removed`
- `0 -> 0`: no event

Every per-query LMDB association and the `(document, connection)` count must
be updated in one storage transaction; a query removal or disconnect must
remove its associations and decrement counts exactly once. An event must not
be sent if the required storage transition failed.

Subscription backfill must use a PostgreSQL snapshot coordinated with a
logical-replication position. Changes after that snapshot are queued and
applied after backfill, so a change racing subscription cannot be lost or
applied twice. The subscription becomes active only after its index, LMDB
state, and initial client state have been established; an SQL, LMDB, or send
failure must roll back or explicitly report a failed subscription. The
existing wire response does not yet define how initial rows are delivered;
the protocol must settle this before claiming snapshot convergence.

WebSocket delivery is currently best-effort while connected; the protocol has
no client acknowledgement or durable per-client cursor. A reconnect therefore
requires a fresh consistent snapshot. Exactly-once delivery across disconnects
is not claimed.

`specs/dafny-fast/ConnectionProjection.dfy` proves the per-connection
refcount-to-event classification for a supplied query-connection map and
engine result. A verified caller creates a query through the Dafny engine,
inserts a matching document through `Engine.Change`, and proves the subscribed
connection is classified as `added`; a separate score-changing caller checks
the update classification. These proofs do not establish that the supplied
query-connection map is the Rust registry or LMDB state. The PostgreSQL
snapshot/WAL adapter, LMDB transaction, asynchronous sender, and Rust
implementation remain explicit refinement and runtime-test gates.

## Implementation Notes
- WebSocket sender forwards `Notification` from `ConnectionRegistry` directly; these are already connection-scoped payloads.
- A failed WebSocket send now terminates the sender task and signals the connection loop to run subscription cleanup. Errors from message handlers are also returned only after disconnect cleanup runs.
- Replication handlers propagate LMDB write and refill-read failures; processing stops before emitting the corresponding notification, and the replication task fails rather than silently continuing. This is fail-stop handling, not transaction-wide rollback: earlier changes in the same PostgreSQL transaction may already have been applied. Closed connection channels are logged and evicted from the registry without stopping replication.
- `SubscriptionStore::apply_document_transitions` applies all query-association deltas and the per-document connection refcount in one LMDB write transaction for a document/connection pair. It does not make updates across multiple connections or a full PostgreSQL transaction atomic.
- `broadcast_timestamp_update` emits `updated` with current timestamp and `score=0` when only timestamp changes.
- Retrieval-job arrivals (`waitForDoc`) use the same per-connection deduplication set as range-match insertion events, so the same connection gets at most one `added` for a document arrival.
- The PostgreSQL reader now buffers decoded row changes by transaction ID and applies them only after the matching `COMMIT`. This prevents pre-commit notifications, but does not make the multiple LMDB/index/socket effects of a committed transaction atomic or provide crash-safe replication-slot acknowledgements.

## Open Items
- Optional: expose a debug/admin endpoint to list LMDB entries per connection.
- Optional: batch multiple doc events into a single frame if needed.
