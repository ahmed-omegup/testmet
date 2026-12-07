# Fast Dafny Verification Plan

Last updated: 2026-12-03

## Goal and scope

Prove that the actual mutable fast Dafny implementation refines a precise
behavioral specification, not merely that a separate model is consistent.
Keep the existing versions intact and use shared-trace and performance tests as
regression checks, not as substitutes for proofs.

The immediate target is the TS-shaped per-query engine, including document
indexes, top-k selection, change events and retrieval state. The repository's
connection-centric B-tree worker specification describes a different service
surface; decide and document any intended connection-level semantics before
claiming a verified complete service. Reconcile conflicting specifications with
the intended behavior rather than assuming TS or an older model is authoritative.

Status labels: **Done** means the stated gate is met; **In progress** means only
the listed part is complete; **Not started** means no proof of this fast
implementation is claimed. No percentage is inferred from verifier counts.

## Snapshot injection and service model

`ServicePlugins.dfy` verifies a source contract, an in-memory implementation
and a framework caller. Success returns a stable snapshot with unique document
IDs; failure carries a nonempty message. `ServiceBootstrap.Initialize` composes
the injected source with a fresh actual `Engine`, proving that success seeds
exactly the snapshot pairs and preserves the table/index consistency, and that
failure returns no engine. It does not establish a complete service lifecycle.
`Engine.Seed` additionally exposes frame and freshness facts for this loop.

With Dafny 4.11.0, Docker limited to one CPU and 1 GiB with no extra swap,
one solver core, and a 20-second per-assertion limit, checks passed for
`ServicePlugins.dfy` (17 verified), `ServiceBootstrap.dfy` (194 verified),
the focused `Engine.Seed` and `ConnectionProjection.ChangeAndProject` symbols
(2 each), and `ServiceRefinement.dfy` (134 verified). These checks do not
verify all included files. `ServiceRefinement` proves conditional ghost
association and outbox properties after an engine change; it assumes the
prior associations and increasing abstract event sequence. The model is not a
durable outbox and the sequence is not a PostgreSQL LSN. It only updates
associations for the changed document; eviction and retrieval effects on other
documents are not modeled.

The C# PostgreSQL adapter implements the generated interface as a trusted
boundary. Its smoke test passed against an isolated PostgreSQL 15 container,
including empty and nonempty engine initialization, stable rereads, updated
snapshots, source failure, and duplicate, null and non-integer rejection.
The adapter assumes the stated schema and PostgreSQL/Npgsql snapshot behavior.
No snapshot/WAL handoff, change stream, crash recovery, WebSocket transport,
or proof of real adapter compliance or end-to-end delivery is present.

## Milestones

1. **Behavioral contract and trust boundaries - In progress.** Define the
   abstract document, query, change and retrieval state; valid inputs; ordering
   and tie-breaking; query removal; idempotency; missing documents; retries;
   and atomicity. Specify how updates relate old and new states. Resolve integer
   versus fractional scores and the connection-centric/per-query distinction.
   Existing specifications and prior Dafny models are reference material, not
   proofs of refinement. Gate: reviewed contracts and explicit assumptions for
   every externally visible operation and environmental failure.

2. **Retrieval entries and batches - In progress.** `BatchEntry` construction,
  `Add` and `Remove` prove initial uniqueness and preservation of query-ID
  uniqueness, as well as precise sequence behavior under the stated bounds
  preconditions. `Batch.Find` proves first-match lookup; `RemoveAt` proves
  exact sequence removal; `Resolve` composes them and preserves non-null
  active entries. `Batch.Register` and `Cancel` preserve the shared validity
  invariant and all unrelated document-query associations, with a ghost map
  proved equivalent to array membership. Focused capped checks also verify
  worker `Register` and `Cancel`, including unrelated-association preservation,
  stale-batch no-op behavior, and pending/processing ownership. The complete
  included-file verification still needs to pass within the resource cap.
  `Batch.Resolve` proves document absence from the snapshot when its original
  state is valid; the weaker structural preconditions do not imply snapshot
  validity or unique document IDs. The full worker file verified at the
  20-second base limit with 4 cores: 2,149 verified, 0 errors.
  Unrelated-association preservation is split into forward and backward
  witness lemmas; all focused assertion batches verified under 20 seconds.
  Gate: all methods preserve the invariant and refine a finite-map/set model;
  verified callers establish all preconditions.

3. **Retrieval state machine - In progress.** Focused checks pass for worker
  `Register`, `Cancel`, `Resolve`, `Begin` and `Finish`, conditional on their stated
  preconditions and called-method contracts. Cancellation checks the batch
  number, leaves processing and unrelated pending associations unchanged, and
  preserves the ownership invariant. A zero/stale resolution hint is specified
  to prefer the processing batch when both batches contain the document; a
  current pending hint prefers pending. Both priority lemmas and runtime smoke
  cases pass. Resolution selects one target from initial membership using
  batch-specific helpers, which verify independently. Result and structural
  postconditions and the complete composed worker `Resolve` verify at the
  5-second base limit using its existing time-limit multiplier.
  `LoadFailed`, `RetryFailed` and `Stop` have checked transition contracts; a
  verified smoke helper establishes exhaustion after four failures when
  processing is nonempty and the initial failure count is zero. Next recheck
  all dependencies together and prove the remaining lifecycle. Model
  interleavings, absence
  versus failure, and liveness only under explicit environmental assumptions.
  Gate: implementation refines the agreed transition model, including
  concurrent or asynchronous host interactions.

4. **Document index - In progress.** `DocNode.SortedIds` captures active-ID
  bounds and strict ordering. The constructor, `LowerBound` partition contract,
  and `InsertId` sortedness, duplicate/capacity-growth behavior, and
  exact ID-set insertion verify. `RemoveId` proves sortedness and exact ID-set
  removal. `InsertAt` and `RemoveAt` now prove exact score/ID pair-set insertion
  and removal, including preservation of all other pairs. Rotation and merge
  contracts prove pair-set preservation.
  The doc-treap smoke builds with included verification and passes at runtime.
  `Pull` proves cached-size recomputation when the node has no direct self
  child. Rotations, insertion, merge and removal also preserve their stated
  shape, heap and ownership invariants under their respective preconditions.
  The constructor establishes the root-level `Valid` invariant, and public
  `Add` and `Remove` preserve it and prove exact pair-set insertion and removal.
  The invariant bridges the bounded shape and global formulations used by the
  underlying methods. `Rank`, `CountAtMost` and `GetAtRank` now verify against
  recursive immutable-view models. Rank handles before-score positioning and
  lower-bound ID ties; selection proves exact modeled output, out-of-range
  behavior and membership in the view's pair set. Rank, count, selection and
  range collection are related to the ordered in-order sequence. Composition
  with range-query callers remains unproved.
  The document treap is split into view-model, model-proof, core, insertion,
  removal, and rank/range refinement files; `FastDocsTreap` remains the public
  module. Verify all stages with `dafny verify
  specs/dafny-fast/treaps/DocsTreap.dfy --verify-included-files`.
  With Dafny 4.11.0, two CPUs/solver cores, 3 GiB and a 20-second per-batch
  limit, included-file verification passed with 3,446 verified and 0 errors.
  In single runs on the shared machine, whole verification took about 4m 59s,
  versus 4m 54s before the split. The largest batch fell from 17.58s
  (`RotateLeft`) to 11.88s (`Merge`); the isolated `RotateLeft` batches peaked
  at 4.36s. These are batch limits, not limits on a whole method's runtime.
  Gate: all exported
  index operations refine their contracts,
  including ties, duplicates, empty trees and absent removals.

5. **Query index - In progress.** `Indexes.dfy` defines index interfaces;
    `DocsIndex.dfy` and `QueryIndex.dfy` provide verified treap adapters.
    `QueryIndexModel.dfy` relates the query treap's matching traversal to an
    abstract entry set and proves insertion, score-shift, removal and
    duplicate-free collection model lemmas. The query adapter composes those
    results with the mutable treap and preserves its ownership frame.
    Query-node bucket construction, insertion
   and deletion preserve active-entry bounds and exact local maxima/caps.
   Insertion preserves the active prefix and appends the new entry, including
   on growth. It proves the appended entry is fresh and the bucket array is
   fresh exactly when the old array is full; `InsertAtExistingKey` and the
   restricted same-root-key case of public `Add` expose these ownership facts.
   Deletion removes the first matching ID, preserves the remaining
   order, and leaves an absent ID unchanged; the empty-bucket invariant does
   not constrain stale maxima. Callers must establish bucket preconditions.
   `InsertAtExistingKey` composes bucket insertion with `Pull`: for an existing
   valid nonempty bucket/cache and non-self child links, it proves exact lazy
   score adjustment, preserves links and node identity fields, and restores
   exact cache recomputation. `Pull` proves exact local recomputation of
   subtree caches; `Push` proves preservation of the parent and immediate
   children's valid caches and effective bucket scores under explicit
   non-aliasing conditions. `PushOwned` lifts this to a whole valid, ordered,
   bucket-owned shape and preserves accumulated lazy offsets for the root key
   and keys whose first search step enters an existing child. The latter
   includes all existing keys, but not every absent key: pushing into an empty
   child changes that absent key's path offset. A two-state framing lemma and
   a verified multi-level caller support this contract. Existing-key insertion
   separates root-bucket insertion from descendant recursion and cache repair;
   the dispatcher and both cases verify against the same ownership, bucket,
   score and framing guarantees. `AddAtRecursiveOwned`
   composes shape-aware push, arbitrary-depth recursion and arbitrary-subtree
   rotations in both directions. Its verified contract preserves shape,
   ordering, bucket ownership, cache and bucket validity, existing bucket
   entries, existing-node priorities and existing-key score offsets; it specifies
   exact node-set growth and the new entry's effective score. `AddOwned` exposes this on a tree with
   a caller-provided ghost shape, and a verified caller composes insertions.
   Rotation accepts a stale parent cache and restores it without an extra pull.
   `ShapeHeapOrdered` defines the treap heap-priority invariant. Lazy push
   preserves it, and child linking and rebalancing preserve it when both
   subtrees are heaps and the unaffected and middle subtree roots satisfy the
   stated priority bounds. Recursive owned insertion establishes these bounds
   and preserves heap order from an initially heap-ordered shape, including
   rotations. `AddOwned` and the general shape-witness case of public `Add`
   expose this conditional guarantee.
   Production `Add` uses `AddOwned` for the general recursive case with a
   caller-provided ghost shape, while retaining its existing optimized cases.
   Its general-case contract returns the resulting shape existentially. No
   persistent shape witness is maintained, and unchecked callers have not
   established this precondition. `AddAt` also routes its general case
   through verified recursive insertion when given a valid shape witness; the
   unchecked recursive insertion fallback has been removed. `ApplySubtreeAddOwned`
   proves that a whole-subtree lazy increment preserves the shape, bucket and
   conditional heap invariants while shifting accumulated scores by the delta.
   `Split` now uses a verified recursive shape-witness implementation. It
   partitions nodes at the requested key, preserves bucket entries, ownership,
   caches and heap order, and preserves each existing key's accumulated score.
   Its verified callers must supply the original valid heap shape.
   `ShapeSplitMergePreconditions` proves that
   the split outputs have disjoint nodes and bucket arrays and ordered keys.
   `PushMergeRootsOwned` verifies the two-root lazy push used by merge,
   preserving both shapes, buckets, heap order and existing-key offsets.
   A verified caller composes split with this helper. `LinkMergeChildOwned`
   verifies grafting an already ordered, owned heap-shaped child and repairing the parent cache,
   preserving bucket contents and accumulated offsets. A focused caller tests
   both link directions with pending lazy offsets. `MergeOwned` now verifies
   the recursive merge of two key-separated owned shapes (0 errors with a
   300 s per-assertion limit, once the proof was split into explicit facts): the result is valid, ordered, owned, bucket-valid and
   heap-ordered, has exactly the union of nodes, and preserves every key's
   accumulated offset. A smoke caller composes `Split` with it. The public
   range update and removal now use the owned implementations, including
   `MergeOwned`; the previous unchecked merge and removal helpers were removed.
   `InsertNewLeftWithoutRotation` proves attachment
   of a fresh left leaf when its key is smaller and its deterministic priority
   does not exceed the parent's; it preserves the parent's bucket and recomputes
   exact caches while incorporating the inherited lazy offset. It does not yet
   prove recursive descent. `InsertNewRightWithoutRotation` proves the symmetric
   right-leaf attachment under the same key, priority, cache and lazy-offset
   conditions. A concrete two-level path caller composes a left-leaf insertion
   under a right child with a parent `Pull`, proving lazy-offset accounting and
   exact caches at both levels. `AddAtLeaf` composes same-key and left/right
   leaf insertion in a verified leaf-only entry method. Shape-witness leaf
   adapters return explicit updated `QueryShape` values for both left and right
   no-rotation attachments and establish whole-shape validity, ordering, bucket
   validity, and node-set growth. A depth-two adapter composes insertion of a
   fresh left leaf under a root's right child and proves local link, bucket/cache,
   freshness and accumulated lazy-offset facts through a verified caller.
   `AddNewKeyNoRotationOwned` now proves recursive insertion at arbitrary depth
   when the new key is absent and its deterministic priority does not exceed
   every node on the search path. It preserves shape/link/cache invariants,
   proves exact node-set growth, and returns the inserted node and lazy-offset
   score equation. A three-level caller verifies the recursive path and checks
   the concrete links and caches. This restricted helper does not handle any
   rotation. `AddAtOwned` composes the recursive existing-key and no-rotation
   paths with a shape witness. It also proves rotations at a singleton root and
   immediately above a leaf child of the root on either side, provided the new
   priority exceeds the child but not the root. A right-right path case now
   verifies a rotation immediately above a leaf two levels below the root,
   provided the new priority remains below both ancestors; it composes the leaf
   helper, updates the ancestor cache and preserves accumulated lazy-score
   accounting. Focused callers exercise the supported cases. Other deeper
   rotations, and cases where the new priority exceeds a non-leaf ancestor,
   remain unsupported by this older restricted entry point. The newer general
   `AddAt` path requires the shape witness described above.
   `CollectInto` and `CollectForValue` now verify exact in-order query-ID
   sequences against `ShapeMatchIds`, including bucket filtering, lazy offsets,
   cache pruning and ordered-tree pruning. The query treap is split into
   `QueryNodes.dfy` (nodes and buckets), `QueryShapes.dfy` (ghost models and
   lemmas), and a chain of `QueryTreap*.dfy` refinement modules for core
   operations, insertion, split/merge, and updates. `QueriesTreap.dfy` adds
   collection and the owned wrapper; it remains the entry point for clients.
   The refinement order is `Core`, `RecursiveInsert`, `SplitMerge`, `Insert`,
   `InsertRotations`, then `Update`. Each stage adds methods to the same treap
   class; it does not introduce another runtime object.
   None has remaining `{:verify false}` methods. To verify them together, run
   `dafny verify specs/dafny-fast/treaps/QueriesTreap.dfy --verify-included-files`.
   Clients using node or shape declarations import `FastQueryNodes` or
   `FastQueryShapes` as well as `FastQueriesTreap`. `CollectInto` states the
   result of the right recursive collection and sequence associativity
   separately, keeping its final output proof smaller without changing the
   contract.
   The included query-treap smoke and implementation verify together with
   Dafny 4.11.0 using a 4 GB container, two cores and a 300-second
   per-assertion limit (8207 verified, 0 errors). Grouping the
   insertion and smoke assertions avoids the overhead of isolating each one;
   `AddExistingKeyOwned` still uses isolated assertions.
   `RotateLeft` and `RotateRight`
   verify as local rewiring operations after lazy offsets are pushed; they prove
   both affected nodes retain valid buckets/caches and exact links even when
   their incoming caches are stale. Under its restricted precondition, public
   `Add` proves empty-root insertion, same-key root insertion, distinct-key
   leaf insertion with or without rotation, and no-rotation insertion into an
   empty child of a non-leaf root. Existing unverified callers do not establish
   this restriction; end-to-end insertion callers remain unproved.
   The restricted public precondition must be replaced with a tree-wide
   ownership invariant and a verified recursive contract. An isolated
   initial broad shape-witness experiment for existing-key descent remains
   incomplete; the path-footprint helper described below supersedes it.
   The separate `AddExistingKeyOwned` path verifies recursive updates when the
   key already exists and the caller supplies a valid, ordered shape with
   disjoint bucket-array ownership. `ShapeValid` captures topology and cache
   validity; `ShapeBucketsValid` separately captures bucket validity because
   the latter reads bucket arrays and cannot be framed through the helper's
   path-only modifies set. The helper preserves both predicates, ordering and
   bucket-array ownership and all node links, priorities and lazy offsets; it
   preserves the target's old entries and all other buckets exactly. It also
   proves whether the target array is retained or freshly grown, and returns
   the updated node, exact old count, append index and inherited lazy offset,
   with an exact score equation. The verified tree-owned `AddExistingKey`
   entry point exposes this behavior while keeping the root unchanged, and a
   verified depth-two caller exercises it and checks the append contract.
   This entry point is not wired into general `Add`/`AddAt`; production tree
   operations do not yet establish or preserve its tree-wide shape and
   ownership preconditions.
   `AccumulatedAddAtKey` now verifies termination and its exact sum of lazy
   offsets along the searched path, including the matching node's local offset
   only when the key is found. Its precondition requires a finite linked shape;
   `ShapeValidIsLinked` proves any valid query shape satisfies it. A separate
   lemma proves the result does not depend on the chosen shape witness. The
   existing unverified range-query caller does not yet establish this
   precondition, and tree mutations do not yet preserve the shape invariant.
   `QueryShape` describes an acyclic, disjoint node tree with recursive cache
   validity, while `ShapeBucketsValid` separately captures recursive bucket
   validity. `ShapePrunes` proves either cached bound excludes every match
   throughout a tree satisfying both predicates. `ShapeSkipRight` also proves the key-based
   right-subtree skip under the separate ordered-tree predicate. Shape ownership
   implies the alias preconditions for `Push`. Prove these shape and ordering
   properties are established and preserved by the actual tree operations,
   along with lazy range updates, merge and scratch growth. Prove the
   collector returns exactly all matching queries.
   Gate: operations refine an unoptimized query model for every valid state.

6. **Range queries and top-k - In progress.** `SeedDocument` preserves document
   index validity and exact pair insertion under its framing preconditions.
   `GetDocs` proves missing IDs return no documents and present IDs return the
   bounded, filtered in-order document sequence. `InitialSelection`, now used
   by `AddQuery`, proves its initial match count equals the length of that
   sequence and its starting rank is the number of entries below the minimum.
   The registry constructor establishes `RegistryValid`, an empty registry,
   and `UpdateReady` for every document operation. A verified composition smoke
   proves insertion of the first document. The helpers used
   by `AddQuery` and `RemoveQuery` verify monotonic ID reservation, array growth
   and preservation of old entries, exact query-info storage, and clearing
   without changing other slots. Reservation proves numeric freshness relative
   to previously issued IDs, not that every unissued slot is null.
   `RangeQueries` now accepts the index interfaces, with treap adapters supplied
   by the engine. All `RangeQueries` methods now verify under explicit
   framing, registry and input preconditions. Document updates prove their
   pair-set changes, query-index score shifts, affected query IDs and counter
   updates. The engine's `Seed`, `SeedExternal`, and `RemoveQuery` verify under
   explicit framing and validity preconditions. Document removal, insertion
   and gap filling preserve `IndexesReady`, a structural ownership and registry
   invariant that implies readiness to add. The other engine callers do not yet
   establish all preconditions; the complete lifecycle and top-k refinement
   remain unproved.
   Connect both indexes to the query registry. Prove ID allocation/removal,
   visible selection, limits, gap filling and eviction, with score/ID ties,
   zero limits and boundaries.
   Gate: results equal the specified selected set after every valid transition.

7. **Document table and engine - In progress.** `Find` verifies normalized
  signed-ID probing, an in-bounds result, and a reusable-slot flag that prevents
  insertion from overwriting an active slot. A returned reusable slot has no
  empty predecessor on its probe path; with valid slot states, a non-reusable
  result implies the table is full. The `ProbeReachable` predicate specifies
  that every active key has no empty predecessor. Under this explicit condition,
  `Find` and `Lookup` prove that an unsuccessful search means the key is absent;
  a successful lookup returns a score from an active slot. The constructor
  proves the table starts empty and satisfies `TableValid`; its assertions are
  isolated to keep each verification batch under 20 seconds. `TableValid`
  combines array shape and distinctness, valid slot states, key uniqueness,
  probe reachability and an exact count of occupied slots. `Find` proves a
  valid non-full table has a reusable slot. `Delete` proves it tombstones only
  the located slot, preserves the array references and all other slots, and
  decrements the count exactly when the prior count is positive. If keys and
  slots are distinct, deletion preserves reachability and key uniqueness; with
  unique keys, a successful deletion removes the key. `StoreAt` preserves
  reachability and, if its new key is absent, uniqueness; `UpdateValueAt`
  preserves both when its value array is distinct from the key and slot arrays.
  These operations also preserve `TableValid` under their stated conditions
  and preserve the ID/score associations of other keys. Lookup returns the
  unique value associated with a present key. A verified lifecycle caller
  composes construction, insertion, update, deletion and tombstone reuse.
  `ChangeCore` and synchronous `Change` verify under explicit table/index
  ownership, document membership, and removal-readiness preconditions.
  `TableIndexConsistent` equates table ID/score associations with the document
  index pair set. Construction and `Seed` establish it; synchronous `Change`
  requires and preserves it. A smoke composes two insertions, deriving the
  second ID's document-index absence from the preceding transition. Synchronous
  `AddQuery` derives selected-document table membership from this invariant and
  the range-index sequence; its caller no longer supplies selected IDs as an
  assumption. EngineSmoke passed with this lifecycle (1,335 verified, 0 errors).
  External changes and deferred changes still need a mode-aware invariant and
  composed callers; the current relation describes only the synchronous
  in-memory path. The methods preserve
  table and structural index validity, ownership separation, the result's input
  fields, and the exact document pair-set update. Construction establishes the
  ownership and index state needed for initial additions. Synchronous
  `AddQuery` verifies under explicit registry, ownership and table/index
  consistency preconditions and preserves structural index readiness. Registry
  growth initializes new slots to null to prove preservation of that invariant.
  `BeginRetrieval` and `FinishRetrieval` verify under worker validity, with
  soundness, coverage, unique output IDs, and first-loaded-score selection for
  duplicate document IDs. An increasing sequence of batch positions proves
  that output preserves processing order while omitting unloaded entries.
  Smoke proofs cover empty, single-document, duplicate-loaded-document, and
  reordered/partially loaded retrieval.
  `RetrievalWorker.RegisterAll` and `RegisterAndResolve` verify under worker
  validity and `RetrievalWorker.Footprint` separation from index and table
  state. Full top-k/event
  refinement and reachable-state establishment of all preconditions remain
  unproved. `ConnectionProjection.dfy` now formalizes per-connection refcounts
  as the number of subscribed query IDs in a document's old/new match sets and
  classifies exactly one Added/Updated/Removed/NoEvent kind per connection.
  A composed caller constructs an empty engine, creates a query through
  `Engine.AddQuery`, inserts a matching document through `ChangeAndProject`,
  and proves an `Added` event reaches its subscribed connection (139 verified,
  0 errors). A separate caller composes a score-changing `Engine.Change` with
  connection event classification (2 verified, 0 errors). Focused checks also
  pass for public `Change` (279 verified), `AddQuery` (232 verified), and the
  two-insert/query lifecycle (166 verified), all with 0 errors under the
  one-CPU/1-GiB/one-core/20-second verification budget. Focused body checks
  also pass for `ChangeDeferredCore` (285 verified) and its in-memory and
  external wrappers (2 verified each), but no verified live caller yet
  establishes every mode-specific precondition. The constructor exposes worker
  validity and empty batches, but not the active-state flags or the full
  worker-footprint separation needed by a caller; a focused live-caller
  verification attempt exceeded the 1-GiB/120-second cap (exit 137). These
  filtered successes do not imply full `EngineSmoke` verification; full
  top-k/event refinement and
  reachable-state establishment of all preconditions remain unproved. The
  connection projection is not yet a refinement proof of Rust, LMDB,
  PostgreSQL, or WebSocket execution. The PostgreSQL reader now buffers row
  messages until their transaction commits; focused Rust tests were added, but
  could not run because the build requires unavailable `protoc`. Replication
  now propagates LMDB transition/refill-read failures, batches each
  document/connection's association and refcount changes in one LMDB
  transaction, and runs connection cleanup after message-handler or sender
  failures. These Rust changes are also uncompiled pending `protoc`; they do
  not provide transaction-wide rollback, crash-safe slot acknowledgement, or
  PostgreSQL snapshot/WAL coordination. `GrowStore`
  now proves termination of cyclic probing, exact preservation of every key/value
  association, count and table invariants across rehash. `Put` proves
  insertion or replacement, exact count change, preservation of other entries
  and the invariant, including when growth occurs. Both require `TableValid`;
  a composed verification example exercises insertion, growth, update, deletion
  and reinsertion. Next prove seeding, query
  changes and document changes refine the abstract event semantics. Cover
  deferred retrieval and external-store behavior. Gate: a composed invariant
  proves all exported engine operations, including event payloads and store/index
  consistency under their stated preconditions.

   The 2026-12-07 engine repair makes `TableIndexConsistent` well formed by
   guarding `HasValue` with the table-array length equalities. `ChangeCore`
   now exposes those equalities before its value postcondition and separates
   the index transition (`RangeQueries.ChangeDocuments`) from query refilling
   (`Engine.RefillChanges`). Explicit phase frames preserve table contents,
   index validity, and allocation freshness across calls and loops; the
   existing core postconditions remain enabled.

   Focused checks pass with Dafny 4.11.0, one CPU, 1 GiB RAM/no extra swap,
   one solver core, and a 20-second assertion limit:
   `ChangeCore` (466 obligations), `ChangeDocuments` (184),
   `RefillChanges` (164), the consistency predicate/absence lemma (3),
   synchronous `Change` (295), deferred core/wrappers (289), and
   `SequentialInsertLifecycle` (178), each with zero errors.
   The runtime engine smoke exposed a separate synchronous-wrapper handoff
   bug: external-mode core retrievals carried placeholder zero scores.
   `LoadRetrievalScores` now materializes them after table synchronization;
   its 27 obligations verify, and the engine smoke passes with `--no-verify`
   compilation followed by execution. This runtime check is not a full
   included-files proof or top-k/event refinement.

8. **Service and I/O integration - Not started.** Specify the adapter contract
   for LMDB transactions, missing data, errors, persistence and recovery;
   implement and test the intended asynchronous scheduler, protocol and
   lifecycle. Establish how the host maintains engine preconditions and how
   persisted data relates to rebuilt indexes. Gate: prove the Dafny side
   against explicit I/O assumptions and test the adapter, failures, restart and
   concurrency; identify any host logic that remains outside Dafny verification.

9. **Whole-system refinement and release gate - Not started.** Compose the
   proved pieces into an end-to-end theorem for the agreed service semantics.
   Verify all included production Dafny code without `{:verify false}`,
   unproved axioms or undocumented assumptions. Audit preconditions, frame
   conditions, termination and reachable code; keep external assumptions in a
   reviewed trust-boundary ledger. Gate: reproducible verification, executable
   regression/parity/fault tests and documented residual trusted components.

10. **Performance guard - In progress.** Re-run the same shared traces and
    resource limits after each substantial proof or implementation change;
    report timing distributions, allocations, output counts and differences
    between hosts. Fix regressions without weakening contracts or proofs. Gate:
    the fully verified implementation meets an agreed performance target on a
    genuinely comparable production-shaped workload.

## Evidence and current progress

- Query-treap `Pull` and `Push` are enabled and prove local cache and lazy
  propagation contracts; `CacheBounds` and `CachePrunes` connect cached bounds
  to local entries and immediate child bounds. `Push` requires the parent,
  children and grandchildren involved in its frame to be suitably distinct;
  a future tree ownership invariant must establish these preconditions.
  Full-subtree score preservation and full search correctness remain unproved.
  A composed verified caller exercises positive
  and negative updates, both prune conditions, and a grandchild. The combined
  smoke and included-file verification passed (485 obligations, 0 errors);
  runtime smoke passed with `--no-verify`. This step changes only ghost
  definitions and contracts, not executable statements.
- `ShapePrunes` proves recursive cached-bound pruning for a `ShapeValid`
  witness, and `ShapeSkipRight` proves the key-based pruning branch for a
  `ShapeValid` and `ShapeOrdered` witness. The match predicate includes query
  key, cap, and accumulated score; it describes existence, not result IDs or
  ordering. `ShapePushPreconditions` derives `Push`'s structural non-aliasing
  assumptions from the witness. A concrete three-node construction verifies
  a nonempty match and both pruning bounds. These ghost witnesses are not yet
  maintained by `Add`, `Remove`, `Push`, or other tree operations at that
  stage, and `CollectInto` was still unverified. Combined verification of the query-treap
  smoke and included file passed (840 obligations, 0 errors); runtime smoke
  passed with `--no-verify`. Production changes are ghost-only.
- `QueriesTreap.dfy` verifies its enabled declarations (212 obligations, 0
  errors), including bucket construction, `Insert`, and `Delete`. Insert
  requires a nonempty valid bucket; Delete permits the empty bucket. Focused
  callers verify growth, first-of-duplicate deletion, missing deletion and
  removal of the final item (108 obligations combined), assuming their stated
  initial bucket conditions. `InsertAtExistingKey` verifies in isolation (2
  obligations); its focused concrete caller verifies with 81 obligations and
  confirms the bucket/cache results while checking child links remain unchanged.
  `InsertNewLeftWithoutRotation` verifies as an isolated leaf-attachment step;
  its focused caller verifies with 69 obligations, covering deterministic
  heap-priority order, inherited offset scoring, and exact parent cache values.
  `InsertNewRightWithoutRotation` also verifies in isolation (2 obligations);
  its focused caller verifies with 69 obligations. Runtime query-treap smoke
  passes with `--no-verify`. The concrete two-level no-rotation caller verifies
  with 102 obligations and checks effective score offsets and recomputed caches
  at the inserted node, its parent and the root. A verified recursive
  no-rotation insertion helper and three-level caller additionally prove shape,
  link, cache, node-set, freshness, and lazy-offset results (focused helper:
  314 verified, 0 errors; caller: 139 verified, 0 errors). Public `Add` verifies
  its stated restricted contract (2 verified, 0 errors). `AddAt` now verifies
  its restricted null/same-key/singleton-leaf cases; a focused caller verifies
  the inserted score, shape, and cache assertions (134 verified, 0 errors).
  Full `QueriesTreap.dfy` verification passes with 1,308 verified, 0 errors.
  The runtime smoke passes, including recursive insertion through the retained
  unchecked fallback. The recursive fallback leaves eight suppressions in
  `QueriesTreap.dfy` and one on smoke `Main`, one more than the immediately
  preceding revision. General rotated recursive
  insertion, general query-tree mutation, establishing bucket preconditions at tree callers,
  and search pruning remain
  unproved. Three paired full deferred
  replays against the prior build had medians 5725 ms before and 5690 ms after,
  approximately 1.697 GB allocated in both, and identical aggregate counts.
  The workload does not exercise query removals and timing variation prevents
  a conclusion about deletion performance.
- The public `QueriesTreap.Add` verifies its explicit contracts for an empty
  tree, same-key insertion at the root, distinct-key insertion at a leaf root
  with or without rotation, and no-rotation insertion into an empty child of
  a non-leaf root. Rotations no longer require valid input caches: both are
  recomputed after rewiring, avoiding a redundant pre-rotation `Pull`.
  The public verification precondition now excludes recursive fallback, since
  unverified `AddAt` has an incorrect empty modifies frame. A scratch check
  proved that fallback unreachable under this precondition. This does not
  prove general insertion or its callers. Runtime smoke exercises recursive
  insertion, but is not a proof of it.
- `RangeQueries.dfy` verifies all enabled declarations (10 verified, 0
  errors), excluding methods marked `{:verify false}` and included dependency
  implementations. `RangeIdsCount` bridges rank and count calculations to
  filtered sequence length, including reversed bounds. Verified smoke callers
  compose construction and repeated seeding (42 obligations), and show
  `InitialSelection`'s count agrees with `GetDocs` for any present query (32
  obligations). Runtime range-query smoke passes with `--no-verify`. Query
  registration, index maintenance, and the engine's establishment of
  preconditions remain unproved. The extracted runtime method has not yet
  received a paired performance comparison.
- Registry helpers and constructor verify in a current enabled
  `RangeQueries.dfy` run (17 verified, 0 errors). All enabled
  `RangeQueriesSmoke.dfy` declarations verify (205 assertions), including
  growth from zero capacity, preserving and clearing entries, repeated
  clearing, and a further reservation. These checks do not verify `AddQuery`,
  `RemoveQuery`, query-index consistency, or caller preconditions. Runtime
  smoke passes with `--no-verify`. On the same query-focused trace, three paired
  runs against the prior revision had median times 1359.689 ms before and
  1357.035 ms after; allocations were approximately 649.5 MB for both.
  One full deferred replay of each produced identical aggregate counts
  (360,098 items, 319,092 matches, 437,463 evictions, 256,377 retrieval
  batches, 886,567 retrieval documents); this is not event-by-event parity or
  conclusive performance evidence.
- `RetrievalWorker.dfy` previously verified with **0 errors** using a larger
  solver budget. The resource-limited commands below can time out before all
  obligations are checked; a timeout is not a successful verification.
  The checked methods include `BatchEntry.Add` and `Remove`, `Batch.Find`,
  `Register`, `Cancel`, `RemoveAt`, `Resolve`, `LoadFailed`, `RetryFailed`,
  `Stop` and constructors. After the latest changes, worker-level `Register`,
  `Cancel`, `Resolve`, `Begin` and `Finish` separately verified under a 1 CPU / 1 GiB
  container limit with one solver core and a 10-second solver limit. These
  filtered checks rely on called-method contracts; they are not a complete
  verification of the included implementations.
  Verifier obligation counts vary with proof splitting and do not measure
  feature coverage. Other methods marked `{:verify false}` remain unchecked;
  callers must establish preconditions.
- The retrieval smoke executable passes duplicate, growth, middle/first/last
  removal and missing-ID cases, batch growth and lookup, and existing worker
  scenarios. The four-failure helper is proved separately; the other examples
  do not prove worker correctness.
- The latest runtime smoke test passed when built with `--no-verify`, including
  both processing-first stale-hint and pending-hint priority cases when both
  batches contain the same doc ID. Their focused priority lemmas verify. A full
  resource-limited proof build stopped before producing an executable, even
  with a 110-second overall cap. Isolated worker `Resolve` result, validity and
  priority contracts verify, but the complete worker `Resolve` method has not
  produced a verifier summary. Included-file verification remains open.
- `DocsTreap.dfy` now proves the active bucket is nonempty-capacity, bounded and
  strictly ordered; the constructor, `LowerBound`, `InsertId`, `RemoveId`,
  `Pull`, and both rotations passed focused checks under one CPU / 1 GiB with
  one solver core and a 10-second solver cap. Insertion preserves every prior
  ID; removal preserves every nonremoved ID. `Pull` preserves count and child
  links and recomputes size, under its no-self-child precondition. Rotations
  preserve local links and recompute both affected sizes under explicit
  aliasing preconditions. A verified bucket lifecycle caller covers duplicate
  insertion, growth beyond the initial capacity, present removal and absent
  removal. `DocsTreapSmoke.dfy` built with included verification (18 verified,
  0 errors) and passed at runtime. These checks cover enabled obligations only;
  they do not prove global treap invariants or operations still marked
  `{:verify false}`.
- 2026-12-01: The pre-redesign focused `InsertAt` structural check passed
  (578 verified, 0 errors), but it is not evidence for the current TreeView
  prototype. The redesign adds an immutable ghost view per node and synchronizes
  it in `Pull` (2 verified, 0 errors). `OwnedSetMonotone` and `TreeShapeChildren`
  verify independently (2 verified, 0 errors each). The uncapped current-source
  focused `InsertAt` run completes with 908 verified, 0 errors, including the
  `TreeShape` and `TreeHeap` postconditions. Runtime smoke passes.
  A runtime
  counterexample shows that `TreeShape` alone is not a
  sufficient precondition for heap preservation: a root at score 10 / priority
  0 with a left child at score 5 / priority 1 has valid score order and cached
  size, but inserting score 11 / priority 0 leaves the higher-priority child
  below the root. The smoke harness also checks score bounds, sorted buckets,
  cached sizes, and heap order after an ascending/descending insertion sequence
  and removals; that valid-input stress sequence passed. This does not refute
  insertion from a heap-valid input. The read-frame redesign is still in
  progress. A pure `ViewJoin` prototype now has verified size preservation and
  bound-relaxation lemmas. Global pure BST and heap join lemmas also verify:
  `ViewBSTChildren`, `ViewJoinPreservesBST`, `ViewHeapImpliesPriorityBound`,
  and `ViewJoinPreservesHeap`. The remaining boundary is mutable `Merge`
  refinement: relate pointer rewiring and `Pull` to the pure `ViewJoin` result
  without reintroducing recursive heap-frame quantifiers. `Merge` now also
  recomputes the parent ghost `owned` set after rewiring; its verification
  contract was deferred until the mutable-to-pure correspondence was ready.
- 2026-12-02: `Merge` now verifies correspondence to `ViewJoin`, global
  ownership and exact footprint union, cached size, BST and heap invariants,
  sortedness for sorted inputs, and preservation of common outer bounds.
  `RemoveAt` verifies global ownership and sortedness, footprint containment,
  BST and heap invariants, cached size, root-priority bound, and preservation
  of existing outer score bounds. A verified caller composes two removals.
  These are invariant-preservation contracts, not yet a proof that exactly the
  requested score/ID pair is removed or all other pairs are preserved.
- The recursive structure, size, heap, and sortedness predicates now verify
  their read frames and termination using owned-object descent. Rotation heap
  contracts include the necessary priority preconditions, and `InsertAt`
  proves the additional promoted-root priority property needed by rotations.
  Whole-file verification reports 2,615 verified, 0 errors for enabled
  obligations; methods marked `{:verify false}` remain outside the proof.
- Exact membership uses `ViewPairs`, a ghost set of score/ID pairs.
  `InsertAt` proves union with the inserted pair, `RemoveAt` proves set
  difference, and rotations and merge preserve pair membership.
  The complete `DocsTreap.dfy` check reports 2,670 verified and 0 errors
  with one CPU, 1 GiB and a 30-second per-obligation limit. Separate verified
  callers exercise insertion and repeated removal; runtime smoke passes with
  `--no-verify`. Generated treap runtime is unchanged. The proof does not yet
  cover ranking and range retrieval.
- Root-level `Add` and `Remove` now verify exact pair-set effects and preserve
  `Valid` and footprint ownership; conversion lemmas connect insertion's
  bounded shape invariant to removal's global invariant. The constructor
  establishes the empty valid tree. A verified public lifecycle covers
  duplicate insertion, absent removal, reinsertion and distinct score buckets;
  all enabled declarations
  in `DocsTreap.dfy` verify (2,732 verified, 0 errors). The included-file smoke
  build verifies its enabled obligations and passes at runtime. Generated treap
  runtime is unchanged. Callers marked `{:verify false}` do not yet establish
  or preserve the root invariant.
- `Rank`, `CountAtMost` and `GetAtRank` are enabled and prove their loops
  against recursive ghost models (95, 57 and 83 focused obligations,
  respectively, with 0 errors; the earlier whole-file proof reported 2,977
  verified, 0 errors). `GetAtRank` additionally proves membership in
  `ViewPairs`, valid/out-of-range behavior, and exact selection at the
  requested index of a ghost in-order `ViewEntries` sequence. That sequence is
  now proved strictly sorted by `(score, id)` from the BST and sorted-bucket
  invariants; the tree-to-sequence bridge verifies with 2 obligations and the
  sortedness lemma with 1. `CountAtMost` now proves its result equals the
  recursive count of sequence entries whose score is at most the query (74
  focused obligations, 0 errors); the view-to-sequence count lemma verifies
  with 1 obligation. `Rank` now proves its result equals the prefix count of
  in-order entries ordered before the requested score/optional ID (177 focused
  obligations, 0 errors); its view-to-sequence refinement verifies with 1
  obligation. Runtime smoke assertions cover ID tie ordering, score
  boundaries, count-at-score and the final rank, and pass with `--no-verify`.
  A separate composed proof of concrete expected rank outputs timed out and is
  not claimed.
- `CollectRangeAt` and public `CollectRange` are enabled. The recursive worker
  proves exact results against `ViewRangePrefix`, which models inclusive score
  bounds, in-order traversal, and early stopping at the limit; the public
  method also proves the result length does not exceed the limit. Separately,
  `ViewRangeIdsSemantics` proves the unbounded BST-pruned traversal equals
  filtering the in-order entries by the inclusive score bounds (1 focused
  obligation, 0 errors); focused checks of the worker and public wrapper pass.
  `ViewRangePrefixIsTake` proves the bounded prefix equals the first `limit`
  IDs of that unbounded traversal. The public contract composes both results
  and specifies the truncated, inclusive-score-filtered in-order sequence.
  Focused verified callers cover empty trees, zero and truncated limits, score
  ties and boundaries, no matches, and reversed bounds. The caller with
  concrete results assumes its input tree's in-order entries; it does not prove
  construction of that particular tree. Runtime smoke passes with `--no-verify`.
  The full-file check after this change exceeded the runner's 120-second cap;
  focused checks and the first two position-filtered partitions passed, but
  the later partitions did not complete under that cap.
  The traversal builds sequences recursively rather than filling the former
  preallocated array. Six paired query-focused runs showed a 1.1% higher median
  elapsed time with substantial spread, and approximately 5.3% more allocation;
  timings do not establish a clear runtime regression.
- 2026-12-02: `Engine.ChangeCore` and synchronous `Engine.Change` now verify
  propagation of the source ID and before/after scores into the result
  and empty matched-query sequences for absent old/new states (53 verified,
  0 errors for the public entry-point check). Smoke cases cover insert, update,
  unchanged score, delete, deferred and external-store paths; they run with
  `--no-verify`. `Find` verifies in a focused check (104 verified, 0 errors),
  `Lookup` verifies with 18 obligations and 0 errors, `Delete` with 55
  obligations and 0 errors, `StoreAt` with 65 obligations and 0 errors,
  `UpdateValueAt` with 29 obligations and 0 errors, and the engine-class check
  with 340 verified, 0 errors. Smoke coverage forces a resize with negative IDs,
  exercising normalized rehash indexing; preservation of every key/value pair
  by `GrowStore` remains unproved. Trace replay serializes
  value fields from the result; the latest 360,098-step comparison reports zero
  match/query-content and retrieval-association mismatches. That single run took
  6.262s and allocated 1.664 GB; paired performance evidence is still needed.
  At this checkpoint, `ChangeDeferredCore` and its worker `Register`/`Resolve`
  calls were still unproved. Later focused checks reported in the current
  deferred/event-routing status above verify the core and its public wrappers;
  a live caller establishing all deferred preconditions and client wire
  delivery remain unproved/unimplemented.
- Probe-reachability, unique-key and valid-slot-state predicates and the
  conditional table-helper contracts above pass an enabled engine-class
  verification (516 verified, 0 errors). This does not verify methods marked
  `{:verify false}` or establish the invariants at every public entry point.
  Runtime smoke cases cover a wraparound collision chain with tombstone reuse
  and an artificially full table followed by growth. The generated engine
  namespace is unchanged by the ghost-only proof changes.
- Initialization now explicitly sets every slot to zero, allowing the table
  invariant and empty contents to be proved without assuming Dafny's
  unspecified array initialization. The generated C# includes an initialization
  loop; the replay timer begins after construction and therefore does not measure
  that cost. Three paired startup measurements of 20 constructions with
  capacity 400,000 took 204.794, 226.123 and 224.015 ms before, versus
  208.413, 379.164 and 371.830 ms after. These noisy measurements indicate
  possible startup overhead and are not an end-to-end benchmark.
- `Engine.dfy` verifies all enabled declarations with 1,181 obligations and
  zero errors under 1 CPU / 1 GiB and a 10-second per-obligation limit.
  `GrowStore` and `Put` are enabled; methods still marked `{:verify false}` are
  not proved. The independent `GrowPutLifecycle` example verifies against their
  contracts, and the engine smoke executable passes with `--no-verify`. Full
  360,098-step deferred replay has zero normalized match/query or retrieval
  association mismatches against TS; it does not check async ordering.
  Three current replay runs took 5.526, 6.032 and 5.532 seconds. A separate
  200,000-entry growth microbenchmark (six samples per version) had median
  growth times 52.817 ms before and 53.649 ms after, with all entries checked
  after each growth. The growth implementation now explicitly initializes slots
  and calls a verified probe helper; these limited samples do not establish a
  general performance bound. The replay excludes initial engine construction.
- An isolated removal benchmark (200,000 inserts and four full
  delete/reinsert rounds, one CPU, three paired runs) measured median elapsed
  times of 2.493 s before and 2.496 s after the proof changes. This small
  sample does not establish a performance regression threshold.
- Earlier full LMDB shared-trace comparison covered 360,098 steps with zero
  normalized match/query or retrieval-association mismatches; it does not prove
  delivery ordering or asynchronous behavior. The million-document candidate
  matched aggregate counts but was not the original historical workload.
- After the ghost-map proof, a 451-step LMDB comparison had zero normalized
  match/query and retrieval-association mismatches; it does not check async
  delivery order or prove whole-system correctness.
- After the entry proofs, the same million-document LMDB replay took 20.971 s
  once, after the batch proofs 20.672 s once, and after the ghost-map proof
  20.966 s once, versus the earlier 20.757 s median, with matching counts.
  The benchmark build uses `--no-verify`; the separate verifier command below
  checks the proof. A single timing cannot establish a regression threshold.
- The LMDB host stores JSON in a temporary database and deletes it on exit; the
  TCP worker has no LMDB integration. Neither currently proves durable recovery.

The targeted worker-registration proof can be checked with a shorter deadline:

```sh
docker run --rm --cpus=1 --memory=1g --memory-swap=1g --pids-limit=128 \
  -v "$PWD:/work" -w /work xtrm0/dafny:4.11.0 \
  timeout -k 5s 45s dafny verify specs/dafny-fast/RetrievalWorker.dfy --allow-warnings --cores 1 --verification-time-limit 10 --filter-symbol FastRetrievalWorker.RetrievalWorker.Register
```

The following larger checks remain capped, but may be incomplete on timeout:

```sh
docker run --rm --cpus=1 --memory=1g --memory-swap=1g --pids-limit=128 \
  -v "$PWD:/work" -w /work xtrm0/dafny:4.11.0 \
  timeout -k 5s 120s dafny verify specs/dafny-fast/RetrievalWorker.dfy --allow-warnings --cores 1 --verification-time-limit 30
docker run --rm --cpus=1 --memory=1g --memory-swap=1g --pids-limit=128 \
  -v "$PWD:/work" -v /tmp:/output -w /work xtrm0/dafny:4.11.0 \
  timeout -k 5s 120s dafny build specs/dafny-fast/RetrievalWorkerSmoke.dfy --verify-included-files --allow-warnings --cores 1 --verification-time-limit 30 -o /output/FastRetrievalProofSmoke
docker run --rm --cpus=1 --memory=1g --memory-swap=1g --pids-limit=128 \
  -v /tmp:/output xtrm0/dafny:4.11.0 timeout -k 5s 30s dotnet /output/FastRetrievalProofSmoke.dll
```

`--allow-warnings` is currently required because unverified methods remain. It
must not be interpreted as verifying them. LMDB, its C# binding, the host,
generated code, compiler, runtime, operating system and hardware are outside
the present Dafny proof; any claim about them requires separately justified
contracts or evidence. The benchmark flags trade crash durability for speed.

## Query shape witness integration

The verified public `Remove` and `RangeAddKeysGreaterThan` take a ghost input
shape and expose an existential result shape. Their contracts preserve the
heap, ownership, ordering, cache and bucket invariants; removal specifies the
affected bucket and range update specifies per-node lazy offsets. The verified
`VerifyPublicRangeThenRemove` caller chooses the result witness and passes it
to the next mutation. Ghost arguments are erased at runtime. The default empty
shape preserves existing source calls, but it does not establish a nonempty
tree's preconditions: `RangeQueries` and `Engine` callers are still unchecked.

`OwnedQueriesTreap` is a verified witness-owning adapter. Its ghost shape starts
empty, is tied to the underlying root, and is maintained across insertion,
removal and range update by the corresponding owned methods. Its contracts
also require and preserve allocation of every witnessed node, and its mutation
frames include the affected nodes and bucket arrays. The adapter exposes the
underlying tree, so verified clients must not mutate it except through
operations whose contracts re-establish the invariant.
The adapter and a caller composing insertion, range update and removal verify
independently; a runtime smoke exercises score changes and deletion.

The adapter is not yet used by `RangeQueries` or `Engine`. Integrating it
requires ownership and framing proofs separating the treap and its bucket
arrays from the engine's other mutable state. The adapter's verified collection
preserves its witness and returns the precise filtered in-order sequence.
Its insertion uses the general owned algorithm rather than the
existing public `Add` optimizations, so performance must be measured before
switching production callers. Existing unchecked callers do not yet establish
the collection witness preconditions.
