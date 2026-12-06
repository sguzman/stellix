# B01 bounded marker-continuation synthesis

Status: bounded inconclusive for the tested grammars; recorded 2026-12-01.

The A02 one-marker grammar was broadened to continuation terms over `{S,r}`
with any positive number of `r` occurrences and at most five total leaves.
There are 527 candidate continuations and 277,729 ordered pairs. Each pair was
tested on the A01 tower selector with counters 0, 1, and 2; head reduction was
capped at 64 steps and 1024 leaves per term. The pinned Rust run completed
with no outputs satisfying any of these structural predicates: head `S` with
fixed spine arity within each branch; the asymmetric two-rail frame
`S (p r) (q r)` with `r` absent from both payloads; or the reversed frame
`S r payload` with `r` absent from the payload.

The narrower one-marker-per-continuation grammar was also exhausted through
six leaves: 351 terms, 123,201 ordered pairs, with the same inputs and caps.
It produced no branchwise-fixed-arity, asymmetric/equal two-rail, or reversed
register frames. The right-field frame `S payload r` was separately tested
through four leaves, with 841 pairs and no hit. Lean proves the equal-rail
frame has no head step before another argument is supplied, axiom-free; this
establishes frame stability, not synthesis or universality.

Classification: these exact finite grammars are screened, but the synthesis
route is not globally refuted. The search does not cover arbitrary marker
alphabets, decoded frames of greater semantic structure, other dispatcher
terms, or strategies beyond the tested head path. Reopen only with a new
decoder/state representation or a counterexample-guided grammar change, not
by repeating the same search at a larger raw bound.

The general A01 selector evidence remains valid. B02 is selected next to test
alternative counter representations and preservation operations; B01 may be
reopened if B02 supplies a concrete frame decoder.
