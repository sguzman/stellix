# A02 adapter grammar: one-marker continuation pairs

Status: bounded inconclusive for the specified grammar; recorded 2026-12-01.

## Hypothesis and decoder

The exact `D = S` tower selector might be made into a fixed calling convention
by placing one passive register marker `r` in each branch continuation. A
decoder should read a stable finite frame from the returned head-S term. Tested
decoders were (i) fixed spine arity per branch, (ii) `S payload r`, (iii) a
left-register frame `S r payload`, and (iv) a two-rail frame
`S (p r) (q r)`, with `r` absent from `p` and `q` and the ordered pair `(p,q)`
decoded structurally. The stricter equal-rail form `S (p r) (p r)` was tested
as well.

## Experiment and evidence

`search/examples/tower_dispatch.rs` enumerates continuations over `{S,r}`
containing exactly one `r`, with at most six leaves each. There are 351 such
continuations and 123,201 ordered pairs. Each pair was applied to counter
inputs 0, 1, and 2 and reduced by head steps, capped at 64 steps and 1024
leaves. The local pinned Rust run completed with zero hits for branchwise
fixed arity, equal or asymmetric two-rail frames, and the left-register frame.
The right-register form `S payload r` was also checked at the earlier four
leaf bound (841 pairs), with zero hits. Lean proves the exact equal-rail frame
`S (p r) (p r)` admits no head step before a third outer argument is supplied;
the theorem uses no axioms. It does not prove adapter nonexistence.

## Classification and limits

This is bounded inconclusive, not an obstruction to all A02 conventions. It
exhausts only the one-marker, two-continuation grammar and the listed decoders
under the exact budgets above. It leaves open multiple marker occurrences,
other dispatchers, larger or differently typed state frames, and other
evaluation/observation models. Reopen this subgrammar only with a decoder or
grammatical extension justified by a new state representation; do not simply
repeat the same search at larger limits.

The A01 selector and its Lean traces remain valid. A02's single-marker
adapter route is parked; B01 is the next active package for targeted symbolic
selector/adapter synthesis with counterexample-guided refinement.
