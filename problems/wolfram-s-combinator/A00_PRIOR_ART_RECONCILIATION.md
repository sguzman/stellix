# A00 — prior-art and model reconciliation

Checked 2026-12-01 against the local dossiers and the current public source
reports; rechecked 2026-12-02 that both pinned source repositories still have
the exact recorded `HEAD` commits. This closes the lightweight A00 comparison
needed before A01; it is not an independent replay of the competing Lean
developments or sponsor adjudication.

## Pinned sources

The current `HEAD` of `Forage409/pure-s-combinator-universality-lean4` is
`fd31dfb0f018e41fef08f6d5ddef6344a10d29b1`. The current `HEAD` of
`cstrawberry/predictive-universe` is
`47edfaa400209dee85837e032dec0620915004e5`. Both were checked with
`git ls-remote ... HEAD`; those are the same exact commits already audited in
`CONTROLLER_AUDIT.md` and `UNIVERSALITY_PIVOT.md`. The v2 report for the
Forage409 repository adds results and revisions while retaining that repo
identity. Relevant primary pages: [Forage409 project and v2 report](https://community.wolfram.com/t/pure-s-combinator-challenge-constructive-lean-4-proofs-package-open-questions-5-7-10-31-and-catalan-phase-transitions/28682), [cstrawberry project account](https://cinematicstrawberry.com/00110000/articles/scombinator.html), [Dance of the Starlings](https://www.cs.ru.nl/~henk/BEKW.pdf), [Waldmann](https://doi.org/10.1006/inco.2000.2874), [Vatan](https://arxiv.org/abs/2210.12893), and [Wolfram's challenge statement](https://www.combinatorprize.org/).

## Exact comparison with Lemora's existing results

| Source claim (as stated by its authors) | Model proved/reported | Match to Lemora | Boundary for our next work |
|---|---|---|---|
| Forage409 `grand_pure_s_tm_universality_and_readback` and `grand_program_free_cts_universality` | Effective encodings with computable, root-restarted, finite selectors; a selected sequence of contextual S contractions; fixed regular readers and source halting/readback equivalence. The v2 report also describes a program-free cyclic-tag route. | Lemora's tree semantics includes such selected traces, but `A01Selector.lean` concerns a fixed pure head-reduction path on a specific tower family. | These are not claims about unrestricted existential reachability, every redex order, or the ordinary leftmost-outermost strategy. Their theorem declarations and Lean proofs have not been independently replayed here. |
| Forage409 `grand_controller_separation_and_spurious_halts` | A root-restarted walker is also universal for unary leaf-splitting, and particular S encodings have short unrestricted paths to halt-like states. | Matches `CONTROLLER_AUDIT.md`'s separation of controller power from rule power and its exact leaf-splitting reachability analysis. | The shortcut examples refute robustness of those particular encodings, not all possible pure-S encodings or the selected-trace theorem. |
| cstrawberry `RootResetHeadline` and companion universal-computation report | A fixed root-reset finite controller selects legal contextual contractions; a fixed detector reads halting on the selected trace. | Same broad selected-controller category as the Forage construction; Lemora's A01 selector instead specifies the head-reduction sequence directly as a relation on open S trees with inert holes. | Selected-path universality does not imply that halting is detected on all maximal or unrestricted paths. The companion's avoidance/obstruction declarations are scoped to stated architectures and assumptions; see the exact file-level notes in `CONTROLLER_AUDIT.md`. |
| Waldmann's normalization theorem | Decidability of whether a pure-S term has a normal form, and regular-tree characterization of normalizing terms. | Lemora's `Foundation.lean` formalizes local rewrite facts, protected marked origins, and regular-event methods. | Normal-form halting cannot be the arbitrary-machine halting detector for an effective encoding. This says nothing by itself about regular events along a non-normalizing path. |
| Vatan's 2026 revised paper | A non-definability result for K-like combinators in pure S, with the stated `Sigma x ->* x` criterion. | Relevant background for any translation that silently assumes K or erasure. | Non-definability of K is not an operational non-universality theorem; do not use it to dismiss retained-history or event-based encodings. |

The sponsor allows computation to continue indefinitely while an event is
detected during evolution and discusses evaluation-order/multiway choices.
The official challenge does not reduce to a single theorem schema accepted by
all parties. Keep the portfolio's U1 (ordinary fixed strategy), U2
(unrestricted existential event), U3 (specified external selector), and U4
(precisely scoped obstruction) labels separate. The existing `CONTROLLER_AUDIT.md`
contains the detailed selected-vs-unrestricted matrix and the exact current
source-file theorem boundaries. Frontier14's 183 protections concern marked
origin permanence under prescribed tree observations; they do not by
themselves supply a computation gate.

## A00 disposition

The current competitor commits are pinned and agree with the prior source
audit. No new result is imported, and no competing Lean suite was compiled.
The immediate mathematical task is therefore A01: prove the exact symbolic
zero/all-positive tower traces, while keeping branch shape separate from a
callable two-counter instruction. If a later result depends on stronger
multiway or all-path behavior, revisit the relevant pinned source statements
and their full hypotheses before claiming overlap or novelty.

## Author clarification in the public v2 discussion — checked 2026-12-03

The November 28 reply thread on the Forage409 v2 post adds a material model
comparison (public thread:
https://community.wolfram.com/t/pure-s-combinator-challenge-constructive-lean-4-proofs-package-open-questions-5-7-10-31-and-catalan-phase-transitions/28682).
Forage409 reports a fixed root-restarted selector for its selected-path
construction, a separate two-pass pocket tree transducer for its program-free
cyclic-tag construction, and an unrestricted-reduction set-valued result.
In the reply, cstrawberry's author says their Theorem 1R is selected-path
universality under a fixed root-reset finite controller, while their Theorem
5 is a distinct set-valued result over unrestricted reductions. They also
scope their negative regular-detector result to the specified outer-clock
architecture, not to every possible encoding. Forage409's author accepts
that its two-pass pocket transducer is stronger than the cited tree-walking
model and that its Section 4 construction is not a realization in that
tree-walking class; the two-pass leaf-splitting comparison is likewise
distinct from native S-reduction.

These are the authors' descriptions and corrections, not an independent
replay of their Lean developments. They reinforce the U1/U2/U3 separation:
selected-path universality, unrestricted-reduction reachability, and
external-controller universality must not be merged into one claim. This
exchange does not change the immediate B02 theorem target or the pinned
source identities recorded above.

## Periodic literature monitor — 2026-12-03

A fresh online check found no accepted solution announcement: the official
challenge page still invites a full technical-paper solution. The Forage409
v2 thread continues to report 202 Lean modules and a two-pass contextual
pocket-tree transducer for its program-free cyclic-tag route. The
cstrawberry project page now describes a companion verification record with
1,239 formal modules and again explicitly scopes its universality theorem to
a fixed root-restarted controller and selected path. These are author claims;
the cstrawberry GitHub subdirectory could not be opened through the browser
reader in this check, and neither suite was independently rebuilt. The new
page adds no U1 fixed-LO construction or intrinsic redex-selection result to
our current evidence. It reinforces the existing model boundary rather than
changing B02's next test. Recheck these source identities and theorem scopes
at later substantive milestones; do not repeatedly audit unchanged files.

## New complete-solution claims — 2026-12-03

A fresh search found two explicit pure-S universality claims that merit the
owner-review checkpoint. On November 26, Wen posted a Forage409 repository,
82-page monograph and 202-module Lean development, claiming a compiler for
arbitrary Turing machines and a program-free cyclic-tag simulator under a
fixed, root-restarted finite selector. The November 28 update reports a
two-pass contextual pocket-tree transducer. A second project page by
cstrawberry says a related fixed-controller construction was submitted to the
Wolfram challenge on September 14, 2026, and claims a 1,239-module formal
verification package. These are author reports, not independent verification
or committee acceptance. The official challenge page, checked in the same
search, still says submissions are open and does not announce a winner.

Primary sources: [Forage409 project and author update](https://community.wolfram.com/t/pure-s-combinator-challenge-constructive-lean-4-proofs-package-open-questions-5-7-10-31-and-catalan-phase-transitions/28682), [Forage409 public repository](https://github.com/Forage409/pure-s-combinator-universality-lean4), [cstrawberry project account](https://cinematicstrawberry.com/00110000/articles/scombinator.html), and [official challenge page](https://www.combinatorprize.org/).

For reproducibility, `git ls-remote` rechecked both source branches during this
continuation: Forage409 remains at `fd31dfb0f018e41fef08f6d5ddef6344a10d29b1`
and cstrawberry remains at `47edfaa400209dee85837e032dec0620915004e5`. The
Forage v2 public report is an update to the already audited Forage source
identity, not evidence of a new repository commit.

The model descriptions appear to address selected-path universality with a
fixed controller and finite readout, so they are potentially full solutions
under the challenge's computation model. Neither proof was independently
rebuilt or checked in the initial report, and the full exact theorem
statements, assumptions, compiler, and detector correctness remain audit
obligations. The user has continued the Lemora research objective; proceed with
local work while keeping the external claims explicitly unaudited. No public
solution submission or prize claim follows from this evidence. Lemora's local
B02 work remains a distinct strict-leftmost-outermost route and must not be
presented as a confirmation or refutation of these claims.

## Source and scope recheck — 2026-12-04

`git ls-remote` again returned the same two repository heads listed above.
The current Forage409 community thread still presents v2 as a fixed-controller
selected-path construction and distinguishes it from unrestricted reduction;
the cstrawberry project account still describes its selected controller and
separate multiway result. The official challenge page remains open and does
not announce an adjudication. No complete source rebuild was performed in this
recheck, so theorem correctness and challenge acceptance remain unverified.
See the dated literature-watch entry for links and exact source pins. A01
already supplies a different all-index strict-LO selector theorem in
`A01Selector.lean`; the external claims neither establish nor refute that
local result.

## Initial portfolio gate refresh — 2026-12-05

Direct `git ls-remote ... HEAD` checks again returned Forage409
`fd31dfb0f018e41fef08f6d5ddef6344a10d29b1` and cstrawberry
`47edfaa400209dee85837e032dec0620915004e5`, exactly matching the pinned
source identities above. A fresh open of the official challenge page still
states that submissions are accepted until a satisfactory solution is
achieved; it does not announce a winner. The current Forage409 thread view
continues to show the November 28 v2 update and the author's distinction
between controller-driven paths and unrestricted reduction. These checks
revalidate scope and identity only; neither competing formalization was
rebuilt, and no sponsor adjudication was found. A00 remains verified-restricted.

## Resume gate recheck — 2026-12-05

Repeated direct `git ls-remote ... HEAD` checks returned the same pinned
Forage409 and cstrawberry commits. The official challenge page was reopened:
it still frames the problem as proving or disproving pure-S universality and
says submissions remain open until a satisfactory solution is achieved. The
Forage409 post and cstrawberry article continue to state selected-path,
controller-qualified universality claims; these are author reports and were
not independently rebuilt or adjudicated here. No distinct new primary-source
claim changed the U1/U2/U3 comparison. A00 remains a scoped literature gate,
not independent verification of either competing proof.

## Owner-requested opening gate recheck — 2026-12-06

Direct `git ls-remote ... HEAD` checks again returned Forage409
`fd31dfb0f018e41fef08f6d5ddef6344a10d29b1` and cstrawberry
`47edfaa400209dee85837e032dec0620915004e5`, matching the audited pins. The
official challenge page still states that submissions remain open until a
satisfactory solution is achieved. The Forage409 thread still reports its
fixed-controller selected-path construction and the Nov. 28 two-pass pocket
tree transducer update; the cstrawberry author still identifies Theorem 1R as
selected-path and Theorem 5 as unrestricted-reduction work. These remain
author reports, not committee adjudication or an independent Lean replay.
No change to the U1/U2/U3 distinction or A00's verified-restricted status.
