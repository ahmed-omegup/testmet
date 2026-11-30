# Fast Dafny Verification Plan

Last updated: 2026-11-30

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
  proved equivalent to array membership in the previous complete verification.
  After the latest frame changes, all cancellation postconditions and the
  main body assertions passed in separate filtered checks, including the
  previously timed-out same-document preservation and its new bridge. A check
  including the method declaration reached its deadline; the complete batch
  proof has not yet finished under the cap.
  Gate: all methods preserve the invariant and refine a finite-map/set model;
  verified callers establish all preconditions.

3. **Retrieval state machine - In progress.** Focused checks pass for worker
  `Register`, `Cancel`, `Begin` and `Finish`, conditional on their stated
  preconditions and called-method contracts. Cancellation checks the batch
  number, leaves processing and unrelated pending associations unchanged, and
  preserves the ownership invariant. `LoadFailed`, `RetryFailed` and `Stop`
  have checked transition contracts; a verified smoke helper establishes
  exhaustion after four failures when processing is nonempty and the initial
  failure count is zero. Next recheck all dependencies together and prove
  resolution with stale hints and the remaining lifecycle. Model interleavings, absence
  versus failure, and liveness only under explicit environmental assumptions.
  Gate: implementation refines the agreed transition model, including
  concurrent or asynchronous host interactions.

4. **Document index - Not started.** Prove bucket ordering and uniqueness,
   treap ordering/priority/acyclic ownership, cached subtree counts and
   preservation across insert, remove and rotations. Prove rank, selection,
   range and boundary behavior against a sorted abstract collection. Gate:
   all exported index operations refine their contracts, including ties,
   duplicates, empty trees and absent removals.

5. **Query index - Not started.** Prove query-node buckets and ownership,
   ordering, cached maxima/caps, lazy range updates, split/merge and scratch
   growth. Prove coverage and pruning cannot miss or invent matching queries.
   Gate: operations refine an unoptimized query model for every valid state.

6. **Range queries and top-k - Not started.** Connect both indexes to the
   query registry. Prove ID allocation/removal, visible selection, limits,
   gap filling and eviction, with score/ID ties, zero limits and boundaries.
   Gate: results equal the specified selected set after every valid transition.

7. **Document table and engine - Not started.** Prove hash-table lookup,
   tombstones, growth and update/delete preservation; then prove seeding,
   query changes and document changes refine the abstract event semantics.
   Cover synchronous and deferred retrieval and external-store behavior.
   Gate: a composed invariant proves all exported engine operations, including
   event payloads and store/index consistency under their stated preconditions.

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

- `RetrievalWorker.dfy` previously verified with **0 errors** using a larger
  solver budget. The resource-limited commands below can time out before all
  obligations are checked; a timeout is not a successful verification.
  The checked methods include `BatchEntry.Add` and `Remove`, `Batch.Find`,
  `Register`, `Cancel`, `RemoveAt`, `Resolve`, `LoadFailed`, `RetryFailed`,
  `Stop` and constructors. After the latest changes, worker-level `Register`,
  `Cancel`, `Begin` and `Finish` separately verified under a 1 CPU / 1 GiB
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
- The latest runtime smoke test passed when built with `--no-verify`. A full
  resource-limited proof build stopped at its 45-second overall timeout. The
  batch cancellation postconditions, same-document bridge, and two body slices
  passed separately with one CPU and 1 GiB RAM. A further check including the
  method declaration hit its deadline; filtered checks may rely on other
  assertions and method contracts. Complete included-file verification after
  the latest changes remains open.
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