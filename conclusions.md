## Rethink DB

it was able to handle under 3GB memory and 2 vCores :
* a throughput of 35k change / minute
* 10k active customer 
* 550 read per customer / minute 

## Meteor

it was able to handle under 3GB memory and 2 vCores :
* a throughput of 35k change / 50s
* 700 active customer 
* 350 read per customer / 50s 

## Electric

it was able to handle under 3GB memory and 2 vCores :
* a throughput of 35k change / 50s
* 100 active customer 
* 90 read per customer / 50s 



400000
[perf] 350000 events processing took 31407.59 ms

[perf] summary
  duration: 47139.70 ms (~9551.29 events/s)
  match events: 298,061 (evictions: 795,636)
  retrieval batches: 152,393 (docs: 5,473,897)

## Dafny Clean Limit Engine

it was able to handle under 3GB memory and 2 vCores:
* a throughput of 213k change / minute
* 10k active customer
* 3 read per customer / minute

Benchmark details:
* 400,000 seeded documents
* 10,000 active customers
* 350,000 change events across five ticks
* query limit 50
* document density 10
* wall duration: 98.655 seconds
* throughput: 350,000 / 98.655 seconds, approximately 212,872 changes/minute
* raw output: 349,972 match events, 30,136,300 evictions, 360,000 retrieval batches, 500,000 retrieved documents

Measured with `./specs/clean-dafny/run-clean-limit-400k.sh` using `specs/dafny-ts/CleanLimitMutablePerf400k.dfy`, a verification-independent mutable array/bucket runtime. `specs/dafny-ts/MutableDocumentIndexProof.dfy` separately verifies a small native mutable-index contract, but it does not prove this benchmark runtime. This benchmark avoided the immutable clean-engine store/treap copying that stalled in the proof-oriented 400k run. The eviction and retrieval summaries are not yet equivalent to the TypeScript implementation and must not be interpreted as end-to-end networked parity.

The existing 1,651-event clean-engine benchmark remains a separate proof-oriented smoke/performance sample; it does not scale to this workload.


## Dafny Mutable Engine Comparison

Matched nominal workload: 400,000 seeded documents, 10,000 queries, five ticks of 70,000 updates, limit 50, density 10, seed 42, retrieval enabled, 3 GB RAM, 2 CPUs.

| Implementation | Wall time | Matches | Evictions | Retrieval batches | Retrieval docs |
| --- | ---: | ---: | ---: | ---: | ---: |
| TypeScript | 21.405 s total (19.133 s processing) | 319,092 | 437,463 | 246,112 | 866,982 |
| Dafny, persistent query index (current) | 59.267 s | 318,708 | 438,288 | 255,803 | 938,030 |
| Dafny, mutable query-index treap (reverted) | 101.944 s | 318,708 | 438,288 | 255,803 | 938,030 |

The current Dafny run is about 2.77x slower than TypeScript; earlier persistent-index runs measured 55.696 s and 58.037 s. The mutable query-index experiment preserved Dafny's event totals but regressed runtime and was removed. These totals differ from TypeScript, so this is a nominal workload comparison, not full event parity. The bounded functional/mutable parity scenario passes with 311 events (258 matches, 353 evictions, 219 retrieval batches, 716 retrieval docs). Dafny verification reports 302 verified, 0 errors, but runtime hot-path methods annotated `{:verify false}` are not covered by those proofs.


## Shared-Trace Replay

The TS generator wrote one JSONL input (`185` batch records, `360,098` expanded stream items; SHA-256 `fdac125cbed178e5cb8b166a495252124fc6d4674081eaef0157b28a9289ed13`). Both engines loaded that file before timing under 3 GB / 2 CPU limits. TS used Node 24.22.3; Dafny used the Release C# build from Dafny 4.11.

| Implementation | Timed replay | Matches | Evictions | Retrieval batches | Retrieval docs |
| --- | ---: | ---: | ---: | ---: | ---: |
| TypeScript | 17.877 s | 319,092 | 437,463 | 245,904 | 868,314 |
| Dafny, map-backed runtime store | 36.940 s | 319,092 | 437,463 | 256,377 | 937,380 |
| Dafny, MutableDocStore | 30.078 s | 319,092 | 437,463 | 256,377 | 937,380 |
| Dafny, MutableDocStore + MutableDocsIndex | 49.619 s | 319,092 | 437,463 | 256,377 | 937,380 |

The same trace SHA-256 was used for these runs. The mutable document store improved the median paired map-backed result from 39.131 s to 32.385 s across earlier cold runs, then a current final store-only replay measured 30.078 s. Adding `MutableDocsIndex` regressed to 49.619 s and was reverted. Full event-level comparison found zero match/query content mismatches and zero retrieval-association mismatches across all 360,098 steps. Raw retrieval counters differ because TS coalesces query IDs per document and batches asynchronously, while Dafny emits per-query retrieval entries and drains synchronously. Parsing and item construction are outside both timers. Reproduce timing with [`run-mutable-trace-benchmark.sh`](specs/dafny/run-mutable-trace-benchmark.sh) and full event parity with `PARITY_PROFILE=full` using [`run-mutable-event-parity.sh`](specs/dafny/run-mutable-event-parity.sh).


## Fixed-width Score Experiment (Reverted)

Dafny 4.11 generates `bv64` as C# `ulong`. The experiment biased each signed score by $2^{63}+1$ so ordering was preserved and zero remained the empty-cap sentinel; the shared trace stayed unchanged.

| Paired run | Dafny `int` | Dafny `bv64` |
| --- | ---: | ---: |
| 1 | 63.257 s | 46.584 s |
| 2 | 37.847 s | 35.799 s |
| 3 | 37.479 s | 36.582 s |
| Median | 37.847 s | 36.582 s |

Every pair produced identical summary counters: 319,092 matches, 437,463 evictions, 256,377 retrieval batches, and 937,380 retrieval docs. The bounded functional/mutable parity harness also passed. However, the full verifier timed out on `EntriesSortedFromTree` at 30 s and `CountAtMostMonotone` at 60 s; restoring `Score = int` returned verification to 302 verified, 0 errors. The ~3.3% median gain was not worth regressing proof completion, so `bv64` was reverted. This verifies primitive `ulong` code generation, not elimination of BigInteger costs elsewhere (IDs, ranks, maps, and priority calculations still use Dafny `int`). Raw retrieval counters differ from TypeScript due to output grouping, while the full trace's normalized retrieval associations match.


## Event-Level Parity

[`run-mutable-event-parity.sh`](specs/dafny/run-mutable-event-parity.sh) supports both a small and full profile. The 271-step small trace and the 360,098-step performance trace each report zero match/query content mismatches and zero retrieval-association mismatches. Match payloads are checked per input step; retrieval is compared globally as a multiset of `(docId, score, queryId)` associations. The comparator intentionally ignores asynchronous retrieval timing and batch boundaries, so this proves semantic association parity on these traces, not identical delivery timing.