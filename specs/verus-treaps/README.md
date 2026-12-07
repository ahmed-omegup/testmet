# Rust/Verus treap port (in progress)

This is an independent start on porting the fast Dafny treaps. **It does not
yet implement either treap.** It is not a replacement for them or for the
engine, and their Dafny proofs have not been transferred.

The executable code currently covers document-bucket lower-bound, insertion
and removal; query-bucket insertion, first-match deletion, maxima and
filtering and a cache-pruning condition; and both priority formulas. Verus
checks their contracts on the actual Rust functions, including bucket order
and duplicate behavior, exact filtered ID order, maximum bounds, the pruning
condition's soundness given valid bounds, and priority modulo arithmetic.
Verification uses the standard Verus/Rust library specifications and trusts
the toolchain. The document functions require a sorted input bucket; Rust
callers outside Verus must uphold that precondition themselves.

The representation deliberately restricts inputs to `i64`, unlike Dafny's
unbounded integers. Priority arithmetic and the query-bucket score comparison
use `i128`, so these operations do not overflow for any `i64` input.
Subtree sizes, lazy updates, accumulated scores, and their overflow policy
still need a design and proof before the treaps can be implemented.
The pruning proof assumes its cached bounds are valid; no tree currently
establishes or maintains those bounds. The score bound must include lazy
offsets within the subtree; `accumulated` represents offsets inherited from
outside it.

## Verify and test

Install Verus release `0.2026.11.29.f823b28` and its required Rust toolchain.
From the repository root, with `VERUS` set to the absolute path of the Verus
executable and `BUILD_DIR` set to an existing scratch directory:

```sh
"$VERUS" specs/verus-treaps/src/lib.rs --crate-name verus_treaps --crate-type lib \
  --no-cheating --triggers-mode silent --rlimit 20 --compile \
  -o "$BUILD_DIR/libverus_treaps.rlib"
rustc +1.100.0 --test specs/verus-treaps/tests/buckets.rs \
  --edition 2021 --extern "verus_treaps=$BUILD_DIR/libverus_treaps.rlib" \
  -L "$(dirname "$VERUS")" -o "$BUILD_DIR/buckets-test"
"$BUILD_DIR/buckets-test"
```

The tests are complementary checks, not proofs of the absent treaps. No
benchmark comparison or engine-level behavior is established here.
