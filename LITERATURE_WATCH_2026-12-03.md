# Literature watch — 2026-12-03

## New public version and claim

On 2026-11-26, Guanquan Wen announced a pure-S research package and Lean
formalization in the Wolfram Community. The 2026-11-28 update reports v2 with
202 Lean 4.33.1 modules, an 82-page monograph, and a program-free cyclic-tag
system simulator. The stated construction uses a fixed root-restarted finite
tree-walking selector / two-pass tree transducer; the post describes native S
contractions implementing queue consumption, dispatch, and append operations.
The post also reports a 10-leaf seed and a polynomial-size Turing-machine
construction. These are author-reported results; Lemora has not replayed the
v2 proof or independently checked the current repository head.

The report is materially relevant to B03/B04: its live-cell operation is
described as `L_i(X) -> S X (v_i X)`, with further contractions for dispatcher
forking and appendant construction. This gives a concrete architecture to
audit against the current active-cursor model. It also sharpens the central
boundary: the term carries queue/dispatcher data, while a fixed external
controller selects contraction addresses. Wolfram's challenge announcement
explicitly discusses selected-path evaluation, so the existence of a finite
selector does not by itself settle eligibility or settle whether S alone is
universal under the intended interpretation. The cited v2 discussion itself
distinguishes selected paths from unrestricted multiway behavior and reports
shortcuts that break the intended halt detector on unrestricted paths.

Alexander/cinematicstrawberry's reply in the same thread says their distinct
fixed-controller construction was submitted to the challenge on 2026-09-14.
No public adjudication or acceptance was found in this check. The challenge
website still invites submissions; that does not establish whether a private
submission is pending.

## Effect on our work

1. Keep the result in the prior-art ledger as a serious competing construction;
   do not characterize it as accepted, rejected, or independently verified.
2. Preserve the distinction among a chosen reduction path, a fixed computable
   evaluator, an externally universal controller, and unrestricted/multiway
   S reduction. Audit exact quantifiers and detector assumptions before using
   any claim to narrow the conjecture.
3. Continue B04's exact native-step tests, but use the reported active-cell /
   append interface as the next comparison target. The current bounded
   one-argument handler screen below did not find a match; it does not test the
   published controller or its term encoding.
4. Do not copy code or prose. Any future reuse requires source-level review,
   attribution, and independent verification.

## Sources checked

- Wen, “Pure S combinator challenge: constructive Lean 4 proofs, open
  questions, and Catalan phase transitions,” original post and v2 update,
  2026-11-26/28:
  https://community.wolfram.com/t/pure-s-combinator-challenge-constructive-lean-4-proofs-package-open-questions-5-7-10-31-and-catalan-phase-transitions/28682
- Public source repository (current mutable `main`; the prior exact audit pin
  is recorded in `A00_PRIOR_ART_RECONCILIATION.md`):
  https://github.com/Forage409/pure-s-combinator-universality-lean4
- Zenodo v2 record, DOI 10.5281/zenodo.24614476:
  https://doi.org/10.5281/zenodo.24614476
- Alexander/cinematicstrawberry's reply is in the same community thread; its
  source repository and earlier exact pin are documented in
  `CONTROLLER_AUDIT.md`.
- Official challenge statement and guidelines:
  https://www.combinatorprize.org/
- Sponsor's challenge announcement, including the discussion of evaluation
  order and selected paths:
  https://writings.stephenwolfram.com/2021/06/1920-2020-and-a-20000-prize-announcing-the-s-combinator-challenge/

## Recheck trigger

Check the public thread, repository release/head, and challenge page at the next
substantive B milestone or before any novelty/eligibility assessment. Avoid
repeating broad searches between milestones unless a source or claim changes.
