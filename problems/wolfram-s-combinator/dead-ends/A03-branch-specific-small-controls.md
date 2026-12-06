# A03 bounded result: small branch-specific selector controls

## Hypothesis and target

The A01 zero/nonzero selector may dispatch to a predecessor state when its
zero and positive continuations are chosen independently. Search for a first
subsequent top-level state with exact counter `T_0` at input zero and
`T_(n-1)` at positive input `n`, together with a stable and distinct pair of
branch continuations.

## Search and verification

`search/examples/a03_branch_continuations.rs` tested all 64 triples of closed
S controls `(zero, positive, next)` through three leaves, on inputs 0..3, with
strict leftmost-outermost reduction. At 4,096 steps and 131,072 unfolded
leaves it found 0 hits, 12 resolved nonhits, and 52 leaf-cap cases.

`search/examples/a03_branch_continuations_dag.rs` repeats this exact grammar
with immutable hash-consed nodes and a cached deterministic strict-LO
successor. A separate tree evaluator serves as the differential oracle. The
targeted test checks all candidate triples and inputs 0..3 for up to eight
steps and passed. The local pinned Nix commands were:

```sh
nix develop .#search -c cargo test --locked --release --manifest-path problems/wolfram-s-combinator/search/Cargo.toml --example a03_branch_continuations_dag
nix develop .#search -c cargo run --locked --release --manifest-path problems/wolfram-s-combinator/search/Cargo.toml --example a03_branch_continuations_dag
```

At 8,192 steps, 4,194,304 unfolded leaves, and 2,000,000 DAG nodes per
candidate, the final run found 0 hits, 12 resolved nonhits, 4 leaf-cap cases,
and 48 node-cap cases. No case hit the step cap. An initial DAG run used one
global node cap across candidates and was superseded; only the per-candidate
run is evidence. Two pre-existing library warnings were unrelated to this
search: one unused local and one dead-code helper.

## Classification and limits

Bounded-inconclusive with substantial node-budget exhaustion. The 12 resolved
cases fail the exact decoder predicate; 52 cases remain unresolved. This is
not an impossibility result and does not reject larger controls, open controls,
different state decoders, extra arguments, or other counter representations.
Do not repeat these bounds or simply raise the same cap without a mathematical
filter or candidate-directed reason.

## Revisit condition and next direction

Reopen with a new active-frame application/reconstruction shape, an improved
finite-state summary that resolves the cap cases, or a concrete candidate
control that merits a directed trace. Continue A03 by testing how an extra
argument can open the partial frame and produce a fresh decoded state.
