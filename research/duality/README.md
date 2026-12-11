# Combinator duality research — isolated exploratory branch

Owner authorized this separate coordinator research branch on 2026-12-11 UTC. Base: main 92ab642777311c392f1d574e59b9ec6126c3446b. Branch: research/combinator-duality. No edits to main, agent/constructive, agent/negative, their mailboxes or shared proof modules. No third local agent, new cache, heavy search or remote CI. Do not notify the two agents until the owner decides the exploratory dossier is ready.

Question: can systematic dualities of combinators help encoded SK simulation or establish useful obstructions for the pure-S challenge? Start from the owner's two complementary projections K_L x y -> x and K_R x y -> y. Distinguish literal definability, mirror isomorphism to another rewrite system, and a faithful encoded computation under fixed strict leftmost-outermost (LO) reduction.

## Campaigns and acceptance

| ID | Target | Status |
|---|---|---|
| D01 | Taxonomy and mirror transport; compare prior art | Initial informal derivation, literature metadata only |
| D02 | Native invariants and exact dual-definability limits | Paper proofs plus exact ordered-copy abstraction; bounded check passed; not Lean checked |
| D03 | Encoded complementary selectors with conserved history | Exact one-shot complementary first-hit selectors; reusable control open |
| D04 | Classify candidate duality transformations by native realizability or encoded transport | Directional copy characterization; general classification open |
| D05 | Verify useful results independently, formalize targeted lemmas when feasible, compare against existing Stellix proofs and literature | Bounded checks passed; overlap review started; Lean unavailable |
| D06 | Concise handoff with exact hypotheses, source, evidence, actionable questions to each agent | Pending; no agent notification yet |

Scope: study until a useful, verified-as-far-as-available dossier with constructive and negative leads or explicit dead ends is ready. No claim of challenge solution or mathematical novelty. Continue means next unfinished research step on this branch, not a lane reassignment. Stop before integrating or contacting the agents; ask owner to approve handoff.

## State at initial checkpoint

Read [RESULTS.md](RESULTS.md) for exact claims and proofs, [REFERENCES.md](REFERENCES.md) for scoped prior-art notes. D01/D02 provide hand-checkable mathematical arguments and D03 identifies a constraint on a naive archive layout. No Lean or Rust replay has been run; no evidence of full universality/non-universality. Next: independent proof audit of the last-occurrence and one-duplication lemmas, then develop a protected-tail selector encoding with a fixed observation contract and explicit operational obligations. Check inherited separator/origin results for overlap; do not duplicate them as novelty.

Maintain exact evidence status in this file or a dated checkpoint here. Preserve branch-only ownership; no local machine access assumed.

## Latest checkpoint — 02

[CHECKPOINT-02.md](CHECKPOINT-02.md) records the proof audit, exact abstract word-copy reachability via last-occurrence segments, and two pure closed S-only selector macros with a common first-hit observer. Actual bounded checks: 15,748 word pairs and 1,058 selector cases, zero mismatches. The selectors are an illustrative baseline alongside the inherited A01/A02 work, not a reusable computer. No local machine use or Lean verification. Next: review prior art and try a compositional selector grammar or prove a precise obstruction. Keep the handoff deferred.
