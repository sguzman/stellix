# B06 — bounded direct duplicator search

Status: **bounded inconclusive** for the direct closed-term `W` route.

## Hypothesis tested

There is a closed pure-S term `G` whose ordinary leftmost-outermost reduction
from `G f x` reaches exactly `f x x`, without erasing either input. Such a
term would provide a compact reusable duplicating primitive for an intrinsic
compiler.

## Search and evidence

`search/examples/b06_relevant_duplicator.rs` enumerated every closed pure-S
tree with 1 through 10 leaves (6,918 terms total). Each was reduced by full
leftmost-outermost traversal for at most 96 contractions, with a 100,000-leaf
term cap. Result: 0 exact witnesses, 4,566 normal forms, 2,352 step-cap
traces, and 0 leaf-cap hits. The exact root-contraction size increase is
`|z|-1`; the implementation stops at the first LO redex if that contraction
would exceed the cap.

The result is bounded and does not show that `W` is undefinable in pure S or
that universality fails. In particular, it tests one exact normal-form target
under LO; a universal encoding may use another duplicating macro, a selected
path, or a non-normalizing readout. Do not merely raise the caps. Reopen this
route only with a structural constraint from a concrete compiler interface,
or a proof-derived reduction of the target family.

## External context and next step

The literature watch records current claims by Forage409 and cstrawberry.
Their reported native-S construction uses data-bearing duplication in a
controller-selected cyclic-tag simulation; it does not assert that a closed
`G` normalizes `G f x` to the bare `f x x`. Thus this finite search neither
reproduces nor contradicts those claims. Next work should analyze the exact
data-copying redex interface in the pinned external theorem/source audit and
compare it with native S contractions, without treating the controller's
read/write work as an intrinsic S computation.
