# B02 subroute obstruction: fixed-body `A A` head dispatcher

## Claim tested

The fixed active body `A A`, with `A=S(SS)(SS)` and `B=SS`, was intended to
dispatch a zero/nonzero counter and later activate its saved argument suffix.
The exact strict-LO residual family was proved through step 14 under an
arbitrary retained suffix.

## Evidence

- Lean proves the exact 14-step residual and the endpoint active core
  `(u2 w)((B u)w)` is QQQ. An isolated file containing an exact copy of the
  new syntax certificate and its term definitions checks in Lean 4.33.1 with
  an empty axiom list. The large source prefix did not reach this declaration
  before a ten-minute local run was stopped; do not claim that the declaration
  has been compiled in the full `Foundation.lean` context yet.
- Waldmann's QQQ head-reduction theorem gives an infinite head-reduction
  sequence from this core. Under strict leftmost-outermost reduction, the
  active core therefore keeps taking the next head step and does not expose
  the saved suffix.
- The pinned Rust example compared all active-core syntax at levels 0–8 for
  observations 12–64: 53 observations per level, all QQQ, all rejected by the
  pinned normalization automaton, and exactly equal across levels. These
  traces corroborate the theorem application; the theorem, not the finite
  horizon, yields the infinite head phase.

## Disposition and boundary

Park this exact fixed-body `A A` dispatcher/calling convention. The suffix
cannot serve as a later instruction stream under the proposed strict-LO
execution. This does not obstruct other body terms, other counter encodings,
or pure-S universality. Reopen only with a distinct active body or a new
decoder that does not rely on consuming this suffix. The evidence and exact
term decomposition are in `B02_COUNTER_ENCODINGS.md` and the current
`Foundation.lean` source.
