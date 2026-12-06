# A03 — small-control zero-boundary identity probe

Date: 2026-12-01. Classification: bounded-inconclusive for normalized
identity; exact bounded nonhit for literal identity.

## Hypothesis and target

The tower S-dispatch has positive output `x p_k (y p_k)` and zero output
`y q (S x y q)`, where `p_0 = T_0 (S x) y` and
`q = (S x) (B (S x)) y`. If `p_0` and `q` were the same counter term, then
the positive decrement-to-zero result and zero branch would share a canonical
counter representation without an additional decoder. This is a useful
boundary condition for a simple chained instruction encoding, not a necessary
condition for other encodings.

## Experiment

`search/examples/a03_zero_boundary.rs` enumerates the four closed S trees with
at most three leaves independently for `x` and `y` (16 ordered pairs). For
each it checks literal equality of `p_0` and `q`, then compares their strict
leftmost-outermost normal forms when both normalize within 256 contractions
and a 65,536-leaf cap. The pinned command was:

```sh
nix develop .#search -c bash -c 'cargo test --locked --release --manifest-path problems/wolfram-s-combinator/search/Cargo.toml --example a03_zero_boundary && cargo run --locked --release --manifest-path problems/wolfram-s-combinator/search/Cargo.toml --example a03_zero_boundary'
```

The local Rust test passes and checks complete accounting. Diagnostic:

```text
a03_zero_boundary cases=16 raw_equal=0 normal_equal=0 normal_different=1 step_caps=15 leaf_caps=0 controls_per_side=4
```

Thus the exact small grammar has no literal identity. Only one pair had both
terms fully normalize under the cap, and those normal forms differ; the other
15 pairs reached the step cap. The normalized-identity result is therefore
inconclusive for most of the grammar, not evidence that no decoder exists.

## Scope and revisit

This does not rule out a non-identity decoder, a finite multi-term zero code,
larger controls, or a different counter base. Do not simply increase the
uniform step cap: the immediate A03 work is to specify a decoder that can
handle the distinct `p_0` and `q` residuals and keep the duplicated positive
continuation from executing as live computation. Revisit this boundary test
if a candidate decoder implies a precise normalization or equivalence bound.
