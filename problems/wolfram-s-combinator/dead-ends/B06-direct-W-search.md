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

## Native copying interface formalized

The pinned cstrawberry source describes a live-cell term `S X (v_i X)` applied
to a tail. The standalone module `B06NativeCopy.lean` kernel-checks the exact
instance

```text
S X (V X) tail  ->  X tail ((V X) tail)
```

and proves both tail-bearing components can follow independent reduction
paths. It also proves the exact leaf balance
`leaves(output) + 1 = leaves(input) + leaves(tail)`. The two path lemmas have
empty axiom sets; the arithmetic leaf lemma audits `[propext, Quot.sound]`.
This is a local proof of the elementary S interface, not a replay of the
external compiler or a claim that its controller work is intrinsic.

The direct `W` search therefore remains bounded inconclusive and is narrower
than this copying interface. Next choose small `X,V` encodings and test whether
the pair `X tail`, `(V X) tail` can represent a valid one-instruction update
with an explicit retained-history invariant under unrestricted S reduction.
The result must rule out spurious observations from evolving either copy;
do not assume the external controller's redex selection.
