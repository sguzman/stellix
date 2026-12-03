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

## Residual decoder and passive suffix

The two post-dispatch forms admit a structural discriminator when they share
the same continuation `x`. `spineArgs` records arguments along the left
spine. The positive residual has
`spineArgs(x) ++ [p, Y p]`; the zero callback has
`spineArgs(x) ++ [p0, q p0, w]`. Thus their relative spine arities are two
and three, even when `x` is itself an applied term. Lean proves the exact
lists and syntactic inequality. This separates these two families only; it
is not a decoder for arbitrary reachable terms.

Lean also carries an arbitrary finite argument suffix unchanged through the
positive dispatch and the full zero callback. This includes a passive second
register outside the active counter prefix. The theorems audit to
`[propext, Classical.choice, Quot.sound]`, inherited from generic strict-LO
suffix lemmas. Rust independently checks a distinct register marker: it
remains present exactly once through levels zero through eight, and the
relative spine arities match. This is selected leftmost-outermost preservation
along the specified finite path; it does not prove protection under arbitrary
reductions or through repeated machine transitions.

## Boundary and next test

This supplies an archived increment macro, a zero/nonzero selected-path
signal, a decoder for the two exact callback families, and selected-path
preservation of a passive suffix. It is not yet an instruction set: the
callback payloads are not shown to belong to one closed configuration
grammar, and the extra zero suffix may activate on later reductions. Next
compose a second dispatch and test whether the decoder and register invariant
survive; separately probe arbitrary-reduction divergences and spurious
observations. No universality claim follows yet.

## Reproduction

From the Lemora worktree, with the pinned Nix shells and shared Mathlib
environment:

```sh
nix develop .#default -c bash -lc 'cd /home/sguzman/Code/Math/lemora/.workspace/formal-conjectures && lake env bash -c '\''export LEAN_PATH="/home/sguzman/Code/Math/lemora/.workspace/frontier14-proof-resume/problems/wolfram-s-combinator:$LEAN_PATH"; cd /home/sguzman/Code/Math/lemora/.workspace/frontier14-proof-resume/problems/wolfram-s-combinator; lean -o A01Selector.olean A01Selector.lean && lean -o B06ArchiveDispatch.olean B06ArchiveDispatch.lean'\'''
nix develop .#search -c cargo run --release --example b06_archive_increment --manifest-path problems/wolfram-s-combinator/search/Cargo.toml
nix develop .#search -c cargo run --release --example b06_archive_dispatch --manifest-path problems/wolfram-s-combinator/search/Cargo.toml
```

The local Lean build emitted no `sorryAx`; both Rust examples passed, and
targeted `rustfmt --check` passes for the modified dispatch example. A
package-wide `cargo fmt --check` reports formatting differences in unrelated
legacy examples, so it is not used as the B06 formatting gate. Existing
unrelated compiler warnings in `search/src/symbolic.rs` remain.
