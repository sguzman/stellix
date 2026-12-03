# B05 — the published Rule 110 polynomial is not a reduction gate

Status: **verified-restricted**. This closes the published polynomial's exact
dynamic-gate route; it does not disprove other encodings or pure-S universality.

## Exact result

The Forage409 source defines the 11-leaf polynomial

```text
rule110Term x y z = S (S (y x) (S (y z) (S (z y) S)))
```

and interprets terms in the four-state algebra `D_NAND`. Its theorem
`dnand_rule110_correct` establishes the Rule 110 truth table at the algebra
level. Its theorem `rule110Term_preserves_spine1NF` establishes that the
polynomial maps spine-one normal-form inputs to spine-one normal forms. Thus
the claimed row update is performed by the finite algebra's fold, not by
contracting the resulting S term.

The source also proves `no_combinator_reduces_to_rule110Term`: no term
`G x y z` reduces to that exact polynomial output. Lemora's independent
formalization in [`B05SpineObstruction.lean`](B05SpineObstruction.lean)
isolates the structural reason. Define `spine(t)` as the number of
applications on the left spine. Every pure-S step preserves
`spine(t) >= 2`: a root redex has spine at least 3 and contracts to a term
with spine at least 2; reductions in a left context preserve the bound, and
right-context reductions leave the spine unchanged. Therefore

```text
spine(G x y z) >= 3,
spine(S w) = 1,
```

so no finite reduction sequence can take the former to the latter. Since the
published polynomial has outer form `S w`, it cannot be the dynamic result of
a three-input gate. The Lean theorem `spine_ge_two_eval_ne_d2` further proves
that this particular `D_NAND` algebra has no term of spine at least 2
representing its `d2` state. Extending the same Boolean encoding to a thicker
active spine therefore does not repair the route.

## Local traces

`search/examples/b05_rule110_gate_probe.rs` independently builds the exact
polynomial and the source Boolean terms for all eight neighborhoods. Each
output has `evalDNAND` state d1/d2 matching the Rule 110 table, while a
leftmost-outermost scan finds zero contractions. Output leaf counts, ordered
by inputs 000 through 111, are `17, 21, 23, 27, 19, 23, 25, 29`.

The Lean audit of the standalone Lemora module passed under the pinned local
Lean 4.33.1/Mathlib environment. The four obstruction declarations depend on
`[propext, Classical.choice, Quot.sound]`; the finite-algebra spine lemma
depends on `[propext, Quot.sound]`. No `sorryAx` appeared. The independent
Rust probe passed under `nix develop .#search`.

The pinned external source was `Forage409/pure-s-combinator-universality-lean4`
at `fd31dfb0f018e41fef08f6d5ddef6344a10d29b1`. Its cellular module and imports
were locally compiled earlier; the focused audit in this milestone rechecked
the four relevant theorem axiom lists. The external result is prior art, not a
Lemora novelty claim. A full `Foundation.lean` rebuild was not completed in
this milestone; the standalone Lean file is the verified artifact.

## Limits and next step

This rules out only the exact output shape and the `D_NAND` encoding above.
It does not rule out Boolean states represented at larger spine arity in a
different encoding, or a simulation whose state update is not a single
three-argument gate. A future Rule 110 route needs a structure-based
multi-component state decoder that can distinguish active configurations at
spine arity at least two. Then test exact native contractions for all eight
local neighborhoods and prove a uniform repeated row update. Finite S-algebra
values are reduction invariants, so they can classify terms but cannot serve
as a state value that changes at each simulated step. Do not infer
operational computability from an algebra fold.

## Reproduction

From the worktree, using the existing shared Formal Conjectures/Mathlib
checkout and pinned elan toolchain:

```sh
nix develop .#default -c bash -c 'export ELAN_HOME=/home/sguzman/Code/Math/lemora/.workspace/elan; cd /home/sguzman/Code/Math/lemora/.workspace/formal-conjectures; lake env lean /home/sguzman/Code/Math/lemora/.workspace/frontier14-proof-resume/problems/wolfram-s-combinator/B05SpineObstruction.lean'
nix develop .#search -c cargo run --release --example b05_rule110_gate_probe --manifest-path problems/wolfram-s-combinator/search/Cargo.toml
```
