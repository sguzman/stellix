# Combinator duality research — isolated exploratory branch

Owner authorized this separate coordinator research branch on 2026-12-11 UTC. Base: main 92ab642777311c392f1d574e59b9ec6126c3446b. Branch: research/combinator-duality. No edits to main, agent/constructive, agent/negative, their mailboxes or shared proof modules. No third local agent, new cache, heavy search or remote CI. Do not notify the two agents until the owner decides the exploratory dossier is ready.

Question: can systematic dualities of combinators help encoded SK simulation or establish useful obstructions for the pure-S challenge? Start from the owner's two complementary projections K_L x y -> x and K_R x y -> y. Distinguish literal definability, mirror isomorphism to another rewrite system, and a faithful encoded computation under fixed strict leftmost-outermost (LO) reduction.

## Campaigns and acceptance

| ID | Target | Status |
|---|---|---|
| D01 | Taxonomy and mirror transport; compare prior art | Initial informal derivation, literature metadata only |
| D02 | Native invariants and exact dual-definability limits | Paper proofs plus exact ordered-copy abstraction; bounded check passed; not Lean checked |
| D03 | Encoded complementary selectors with conserved history | Finite composition and shared bit dispatcher; general re-entry parked as B06 overlap |
| D04 | Classify candidate duality transformations by native realizability or encoded transport | Ordered copying, suffix boundary, semantic cost duality, and exact-cycle obstruction |
| D05 | Verify useful results independently, formalize targeted lemmas when feasible, compare against existing Stellix proofs and literature | Additional 4,232 traces passed; current mailbox overlap reviewed; Lean and novelty review outstanding |
| D06 | Concise handoff with exact hypotheses, source, evidence, actionable questions to each agent | Dossier ready; owner approval for delivery required |

Scope: study until a useful, verified-as-far-as-available dossier with constructive and negative leads or explicit dead ends is ready. No claim of challenge solution or mathematical novelty. Continue means next unfinished research step on this branch, not a lane reassignment. Stop before integrating or contacting the agents; ask owner to approve handoff.

## State at initial checkpoint

Read [RESULTS.md](RESULTS.md) for exact claims and proofs, [REFERENCES.md](REFERENCES.md) for scoped prior-art notes. D01/D02 provide hand-checkable mathematical arguments and D03 identifies a constraint on a naive archive layout. No Lean or Rust replay has been run; no evidence of full universality/non-universality. Next: independent proof audit of the last-occurrence and one-duplication lemmas, then develop a protected-tail selector encoding with a fixed observation contract and explicit operational obligations. Check inherited separator/origin results for overlap; do not duplicate them as novelty.

Maintain exact evidence status in this file or a dated checkpoint here. Preserve branch-only ownership; no local machine access assumed.

## Latest checkpoint — 02

[CHECKPOINT-02.md](CHECKPOINT-02.md) records the proof audit, exact abstract word-copy reachability via last-occurrence segments, and two pure closed S-only selector macros with a common first-hit observer. Actual bounded checks: 15,748 word pairs and 1,058 selector cases, zero mismatches. The selectors are an illustrative baseline alongside the inherited A01/A02 work, not a reusable computer. No local machine use or Lean verification. Next: review prior art and try a compositional selector grammar or prove a precise obstruction. Keep the handoff deferred.

## Latest checkpoint — 03

[CHECKPOINT-03.md](CHECKPOINT-03.md) proves that the one-shot selector output forces archive activation after three LO steps, so park that layout as a passive-history interface. It gives an exact necessary-and-sufficient finite suffix-lifting criterion and explains why an indefinitely untouched suffix cannot serve as an active register. Actual checks: 585 one-slot cases, 1,755 exact follow-on steps, zero mismatches. Head-boundary reasoning substantially overlaps established head-reduction theory and inherited suffix lemmas; no novelty claim. Next: try active-history/re-entry grammar for two successive native selector invocations, or document a scoped obstruction and park it; prepare handoff only after useful results are reviewed. No agent notification or local machine use.

## Latest checkpoint — 04

[CHECKPOINT-04.md](CHECKPOINT-04.md) gives a different grammar implementing arbitrary finite consecutive selections by native strict LO, retaining all prior history until a fixed first-hit observer. It proves a decision-tree duality involution (swap branches and flip flag) preserving output and giving complementary exact costs summing to 3d. Actual bounded checks: 11,552 traces, 44,688 contractions, 5,776 dual pairs, zero failures. All flags are pre-encoded and the active tree strictly shrinks; loops and dynamic control remain open. Next: one targeted runtime-controlled re-entry problem; if it duplicates B06 or no nonduplicative route is found, prepare D06 handoff rather than expand scope. No notification until owner approval.

## Latest checkpoint — 05 / exploratory stop

[CHECKPOINT-05.md](CHECKPOINT-05.md) derives a common bit-dependent head dispatcher with exact 3/9-step strict LO paths, a corrected fixed observer, and an anti-cycle measure (leaf count, negative summed leaf depth). Actual check: 4,232 runs and 25,392 contractions, zero failures. The input bit is pre-supplied; reusable state re-entry remains open and overlaps the constructive lane's current B06 research and C-Q001 exchange. Both current remote mailboxes were reviewed read-only. [HANDOFF.md](HANDOFF.md) is ready for owner approval, including distinct optional questions to each lane and explicit nonclaims. Stop the exploratory sequence here; do not notify agents, merge main or run further synthesis before owner approval. No Lean verification, no exhaustive novelty review, and no local PC use.
