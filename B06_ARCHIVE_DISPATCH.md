# B06 — archived tower increment and shared-continuation dispatch

Status: **verified restricted macro; machine closure open**.

## Construction

Let `B = S S`, `T_0 = S B B`, and `T_(n+1) = B T_n`. The exact root redex

```text
S S B T_n  ->  (S T_n) (B T_n)  =  S T_n T_(n+1)
```

creates a normal, under-applied S frame containing both adjacent tower
levels. `B06NativeCopy.lean` proves this one-step contraction, normality for
every level, the tower leaf formula `|T_n| = 5 + 2n`, and distinctness of the
two stored levels. `b06_archive_increment` independently checks the exact
tree and full leftmost-outermost normality for levels 0 through 32.

Apply the archived frame to `S x`:

```text
I_n(x) = (S T_n T_(n+1)) (S x)
       -> T_n (S x) (T_(n+1) (S x)).
```

This composes directly with the existing A02 zero/nonzero tower dispatcher.
Write `Y_j = T_j (S x)`.

- At zero, six leftmost-outermost contractions reach
  `Y_1 q ((S x) Y_1 q)`, where `q = (S x) (B (S x)) Y_1`.
- At positive level `k+1`, four contractions reach `x p (Y_(k+2) p)`,
  where `p = T_k (S x) Y_(k+2)`.
- The zero residual itself re-enters the positive selector with the retained
  suffix. Three more contractions reach `x p0 (q p0) w`, where
  `p0 = T_0 (S x) q` and `w = (S x) Y_1 q`.

Thus both branches reach the same continuation marker `x`; the zero case
retains an extra explicit suffix. Lean proves all three leftmost-outermost
paths for arbitrary `x` and every positive level. The path theorems audit to
`[propext]`; the zero-to-callback theorem also uses `[Classical.choice,
Quot.sound]` through the existing suffix-lifting result. No `sorryAx` occurs.
The Rust replay matched exact residual trees for zero through level eight; at
the zero callback, the marker occurs 17 times, and at positive checkpoints it
occurs six times.

## Boundary and next test

This supplies an archived increment macro and a zero/nonzero selected-path
signal. It is not yet an instruction set: the callback payloads are not shown
to belong to one closed configuration grammar, and the extra zero suffix may
activate on later reductions. Next define a structural decoder for
`x p (q p) w` versus `x p (Y p)` and test whether a second register can remain
frozen through the next dispatch. No universality claim follows yet.

## Reproduction

From the Lemora worktree, with the pinned Nix shells and shared Mathlib
environment:

```sh
nix develop .#default -c bash -lc 'cd /home/sguzman/Code/Math/lemora/.workspace/formal-conjectures && lake env bash -c '\''export LEAN_PATH="/home/sguzman/Code/Math/lemora/.workspace/frontier14-proof-resume/problems/wolfram-s-combinator:$LEAN_PATH"; cd /home/sguzman/Code/Math/lemora/.workspace/frontier14-proof-resume/problems/wolfram-s-combinator; lean -o A01Selector.olean A01Selector.lean && lean -o B06ArchiveDispatch.olean B06ArchiveDispatch.lean'\'''
nix develop .#search -c cargo run --release --example b06_archive_increment --manifest-path problems/wolfram-s-combinator/search/Cargo.toml
nix develop .#search -c cargo run --release --example b06_archive_dispatch --manifest-path problems/wolfram-s-combinator/search/Cargo.toml
```

The local Lean build emitted no `sorryAx`; both Rust examples passed. Existing
unrelated warnings in `search/src/symbolic.rs` remain.
