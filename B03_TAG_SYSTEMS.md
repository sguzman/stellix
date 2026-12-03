# B03 — intrinsic cyclic-tag route

## First discriminator screen — 2026-12-03

The first proposed tag representation was the smallest pair of distinct pure-S
terms, `tag0 = S` and `tag1 = SS`. A candidate selector was any closed pure-S
tree `D` of at most 10 leaves. For each candidate, the Rust screen formed
`D tag tail k0 k1`, where `tail`, `k0`, and `k1` are distinct inert variables,
and followed head/normal-order contractions for at most 64 steps, with a
20,000-leaf cap.

A screen hit required the two traces to reach different heads `k0` and `k1`
and retain at least one occurrence of `tail` in each residual. This is only a
first discriminator condition: it does not prove stable full leftmost-outermost
behavior, symbol consumption, append/no-append, phase rotation, or a CTS step.

Pinned local command:

```sh
nix develop .#search -c cargo run \
  --manifest-path problems/wolfram-s-combinator/search/Cargo.toml \
  --example b03_tag_discriminator
```

Results by selector leaf bound were 1, 2, 4, 9, 23, 65, 197, 626, 2,056,
and 6,918 cumulative distinct selectors through 10 leaves. There were zero
hits. At least one of the two traces for 3,837 candidates reached the step or
leaf cap; these are inconclusive. The other 3,081 candidates completed both
head traces without satisfying the hit condition. No broader selector theorem
or impossibility follows.

The next discriminator candidate should reuse the verified A02 tower tags
`T0 = A` and `T1 = B A` rather than enlarge the `S`/`SS` grammar blindly.
Lean already proves their distinct selected heads under the A02 selector, but
the two branches carry different continuation payloads and both continuations
occur. Test one fixed cyclic phase with those actual residuals: encode a queue
tail, append word, and phase marker explicitly; match every native S step; and
check whether the prior queue prefix remains inert. If the A02 continuation
outputs cannot be given one decoded queue state, park only that adapter and
choose a genuinely distinct tag representation.
