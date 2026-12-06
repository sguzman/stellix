# B06 bounded spine-signature state abstraction

## Hypothesis and target

For the fixed wrapped-payload B06 call orbits, the next two-contraction
transition might be predicted by a finite descriptor of the current decoded
tag and continuation. This would give a tractable orbit invariant to lift into
Lean. The scope was the three fixed payload seeds S, B, and T₀, with the
existing retained caller history; it was not a search over arbitrary pure-S
terms or a universality claim.

## Probe and evidence

The Rust example `search/examples/b06_archive_dispatch.rs`, under pinned
Nix shell `.#search`, replayed 1,024 two-contraction windows per seed. The
first descriptor recorded the tag and continuation's S-headed first-argument
spine signatures (depth cap 10). It found 14/13/12 distinct state pairs.
Exact transition maps are preserved in
`search/results/b06-tag-shape-2026-12-05.txt`. The same run reported
3,072 successful decodes, S-headed tags throughout, and continuation spine
arity at least two throughout.

A refinement recorded each stored tag and continuation spine operand's
first-argument signature (depth 4). It yielded 24/22/16 distinct state
signatures and 37/34/21 distinct transitions. Since the edge count exceeds
the state count for each finite graph, at least one observed descriptor has
multiple successors. A payload-aware refinement added bounded spine-role
signatures for payload and argument (first eight operands, per-operand depth
4) but still yielded 52/44/27 states and 56/58/29 distinct transitions.
Both refinements remain bounded to the recorded 1,024 windows and do not
prove an invariant for any infinite orbit.

Artifacts:

- `search/results/b06-tag-shape-2026-12-05.txt`
- `search/results/b06-tag-operands-2026-12-05.txt`
- `search/results/b06-payload-shape-2026-12-05.txt`

The exact reproduction command is:

```sh
nix develop .#search -c cargo run --locked \
  --manifest-path problems/wolfram-s-combinator/search/Cargo.toml \
  --example b06_archive_dispatch -- \
  --archive-wrapped-payload-reentry-only \
  --archive-wrapped-payload-tag-shape-only
```

## Classification and limits

Classification: **bounded inconclusive** for an orbit invariant. These
descriptors are not deterministic transition states on the observed data,
but that does not rule out a richer symbolic invariant or a different
encoding. The exact general S-spine two-step formula remains valid, as do the
Lean-proved fixed-seed relay lemmas. The closed counterexample
`S B S S S ->LO^2 S B (S B) S` refutes only uniform closure of the widened
four-field grammar; it is outside these three traces.

Reopen this finite abstraction only if a symbolic payload/phase invariant
predicts which additional data must be recorded. Do not keep adding bounded
term-shape features merely to force deterministic fit. Next pursue the exact
data-bearing relay: the six-step theorem has now been extended to an
eight-step, fourth decoded state, then inspect its continuation and observer
behavior under retained suffixes.
