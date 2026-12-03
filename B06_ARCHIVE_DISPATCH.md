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

## One continuation relay

Take the common continuation itself to be another archive frame
`F_m = S T_m T_(m+1)`. One more native contraction consumes the positive
callback's two active arguments and opens `T_m p (T_(m+1) p)`, retaining the
recursive argument and passive suffix. On the zero callback it opens the
same-shaped pair with payload `p0`, while retaining both `q p0` and the
zero-case suffix `w` as trailing arguments. Lean proves both one-step relay
theorems for every tower level. Rust matches 32 positive relays (outer level
1–8, next-frame level 0–3) and four zero relays (next-frame level 0–3); the
separate register marker remains exactly once in every case.

This establishes that the callback can open a second archived tower pair in
one selected step. It does not show that the resulting payload is a valid
continuation for another zero/nonzero dispatcher, that the configuration
grammar closes, or that arbitrary reductions preserve the intended readings.

## Payload countdown with retained history

Define `P_(k,q) = T_k (S F_q) seed`, where `F_q` is a fixed archive frame.
For any positive payload index `k+1`, the active positive dispatcher rebuilds
the same active pair with payload `P_(k,q)` and appends three history terms.
The exact selected trace takes six LO contractions: two for the outer tower
iterator, three for the payload's positive S dispatch, and one to reactivate
the archive frame. At the zero outer boundary, the payload index still
decreases and the pair is rebuilt, but the iterator retains an extra term;
the exact trace takes eleven contractions and appends four history terms.

Lean proves both arbitrary-suffix path theorems. They audit to
`[propext, Classical.choice, Quot.sound]`, with no `sorryAx` or
`trustCompiler`. Rust independently matches 12 positive cases (frame level
1--4, payload index 1--3) and four zero cases (payload index 1--4); in every
case a separate passive-register marker remains exactly once. These finite
checks corroborate the exact formulas, not universal machine closure.

The counterexample boundary is now sharper: this is a selected-path countdown
for positive payload indices. The payload-zero case, a state update that
changes the fixed frame level, and a closed grammar/readout across repeated
steps remain unresolved. The zero branch's accumulated history may also
activate under other reductions. The decrement lemma does not establish
arbitrary-reduction safety or universality.

## Boundary and next test

This supplies an archived increment macro, a zero/nonzero selected-path
signal, a decoder for the two exact callback families, passive-suffix
preservation, one continuation relay, and a positive-index countdown that
rebuilds the active pair while appending history. It is not yet an instruction
set: the payload-zero case and any state update that changes the fixed frame
level are unresolved, the new payloads are not shown to form a closed
configuration grammar, and the zero suffix may activate on later reductions.
Next analyze the payload after the relay, test another dispatch including the
payload-zero boundary, and determine whether a dispatch can update the frame
level while preserving the decoder and register invariant. Separately probe
arbitrary-reduction divergences and spurious observations. No universality
claim follows yet.

## Reproduction

From the Lemora worktree, with the pinned Nix shells and shared Mathlib
environment:

```sh
nix develop .#default -c bash -lc 'cd /home/sguzman/Code/Math/lemora/.workspace/formal-conjectures && lake env bash -c '\''export LEAN_PATH="/home/sguzman/Code/Math/lemora/.workspace/frontier14-proof-resume/problems/wolfram-s-combinator:$LEAN_PATH"; cd /home/sguzman/Code/Math/lemora/.workspace/frontier14-proof-resume/problems/wolfram-s-combinator; lean -o A01Selector.olean A01Selector.lean && lean -o B06ArchiveDispatch.olean B06ArchiveDispatch.lean'\'''
nix develop .#search -c cargo run --release --example b06_archive_increment --manifest-path problems/wolfram-s-combinator/search/Cargo.toml
nix develop .#search -c cargo run --release --example b06_archive_dispatch --manifest-path problems/wolfram-s-combinator/search/Cargo.toml
```

The local Lean build emitted no `sorryAx`; the dispatch example matches 12
positive payload decrements in six contractions and four zero-boundary
decrements in eleven contractions, preserving the passive marker exactly
once. Both Rust examples passed, and targeted `rustfmt --check` passes for
the modified dispatch example. The updated LaTeX note builds as one page and
was visually inspected. A
package-wide `cargo fmt --check` reports formatting differences in unrelated
legacy examples, so it is not used as the B06 formatting gate. Existing
unrelated compiler warnings in `search/src/symbolic.rs` remain.
