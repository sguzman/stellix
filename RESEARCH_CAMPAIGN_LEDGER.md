# Research campaign ledger — initialized 2026-12-01

Authoritative portfolio: RESEARCH_PORTFOLIO.md. Baseline: 3a84ef5e55dccbe9afa980042cb5196c04db71d8. Owner authorized the replacement universality goal after Frontier14. Execution status: ACTIVE, A03 (tower two-continuation architecture). A00–A02 are verified-restricted at the evidence levels stated below; A03's earlier bounded grammars remain non-results but a new decoder has reopened that package. The earlier Frontier14 pause is superseded; no fresh owner stop is recorded. One active mathematical campaign at a time; P14 is independent. There are 21 mathematical packages (5 A, 11 B, 5 C), plus four P14 stages. Update this table rather than reporting progress only in chat.

| ID | State | Evidence / dependency | Next concrete action / reopen trigger |
|---|---|---|---|
| A00 | verified-restricted | `A00_PRIOR_ART_RECONCILIATION.md`; Forage409 HEAD `fd31dfb0f018e41fef08f6d5ddef6344a10d29b1` and cstrawberry HEAD `47edfaa400209dee85837e032dec0620915004e5` match exact prior-audit pins; no independent replay | Reopen only for a changed source or a theorem-level overlap question |
| A01 | verified-restricted | `A01Selector.lean`; Lean proves zero (6 head steps) and every positive tower (3 head steps), substitution-preserving paths, continuation counts, and selected inert head; Rust trace for n=0..8 | Reopen only for a new selector or decoder question; A02 resolved the initial continuation/interface limitation |
| A02 | verified-restricted | Existing adapter has strict-LO branches and an injective payload decoder. New tower dispatcher: with `s_x=S x`, `p_k=T_k s_x y`, and `q=s_x(Bs_x)y`, Lean proves `T_(k+1)s_x y ->LO^3 x p_k (y p_k)` and `T_0s_x y ->LO^5 y q (s_x y q)`. Both continuations have two arguments and distinct heads; marker multiplicities are positive `(3,3)`, zero `(5,4)`. Both traces preserve a passive normal register frame. Lean reports only `propext` for selector results; no `sorryAx`. For `step=seed=S`, an all-level Lean induction proves the output is a no-redex term; Rust checks levels 0–8 and exact `2n+5` counts. Rust also passes 16/80 iterator cases and 80 positive-dispatch control cases. LaTeX source: `paper/b02-tower-iterator.tex`. | Closed at the restricted macro/calling-convention criterion; reopen if A03 reveals a concrete decoding or storage gap. |
| A03 | active (tower two-continuation architecture) | Earlier common-continuation grammar (65 candidates; 0 hits, resolved at 4,096 steps / 65,536 leaves) and branch-specific grammar (64 triples; 0 hits, 12 resolved nonhits, 4 leaf caps, 48 node caps) remain bounded-inconclusive. The 16-control zero-boundary test remains bounded-inconclusive as recorded in `dead-ends/A03-zero-boundary-small-controls.md`. Lean proves the arbitrary-continuation active-frontier push: positive `T_(k+1) step zero ->LO^4 a p_k (b p_k) (zero p_k)` and zero `T_0 step zero ->LO^6 c q (d q) (step zero q)`, with normal passive-register frame lifts. New generic suffix theorem `s_continuation_push_suffix_lo` lifts that exact push across any finite left-associated argument suffix; audit dependencies are `propext`, `Quot.sound`, no `sorryAx`. Pinned Rust `a03_garbage_frontier` passes 1,024 positive, 256 zero, and 576 suffix cases. This establishes that suffix arguments do not preempt the push step; it still does not certify the trailing branch as inert or establish a machine instruction. Evidence: `A01Selector.lean`, `A03_INSTRUCTION_SYNTHESIS.md`, `paper/b02-tower-iterator.tex`. | Synthesize continuation controls whose pushed positive and zero residuals re-enter one explicit decoded configuration with the trailing term represented as garbage. Prove the one-transition interface or write a bounded/structural obstruction; do not inflate the earlier uniform search caps without a new decoder. |
| A04 | queued | A03 | Uniform Minsky simulation, no false halts; owner checkpoint for credible full solution |
| B01 | parked (bounded grammars) | `dead-ends/B01-small-marker-adapters.md`; 527 multi-marker continuations / 277,729 ordered pairs through 5 leaves; narrower one-marker grammar through 6 leaves. Local Rust reports no common decoded frame under the listed predicates. | Reopen with a new decoder/state representation or CEGIS refinement; do not enlarge the same grammar blindly. |
| B02 | queued | A01 selector and Zachos tower/configuration evidence; `ZACHOS_CONFIGURATIONS.md`; `ZACHOS_EVENTS.md` | Alternative counters: compare towers, nested frames, two-rail encodings, and Church-like iterators with explicit garbage if A02 stalls. |
| B03 | queued | none | One intrinsic cyclic-tag cycle |
| B04 | queued | B03 or independent gate | Queue consumption by active-cursor advancement |
| B05 | queued | none | Eight native reduction gate cases; contrast quotient-only gate |
| B06 | queued | none | Non-erasing compiler with explicit garbage |
| B07 | queued | A00 | Audit controller power and unary-splitting comparison |
| B08 | queued | none | Finite S-algebra table plus realizability requirement |
| B09 | queued | none | Exact regular-event decidability on expanded grammar |
| B10 | queued | none | Separator completeness or obstruction family |
| B11 | queued | none | Generalize origin-protection certificates, no larger census |
| C01 | queued | A00 | Reconcile productivity claims and find genuinely open observation subproblem |
| C02 | queued | none | Structural encoding obstructions and decidability models |
| C03 | queued | B09/B10 | Wider exact interacting-tower dynamics |
| C04 | queued | B01/B06 | Choose genuinely new universal formalism after primitive audit |
| C05 | queued | A00 | Select relevant unresolved Starlings question |
| P14-1 | verified-restricted | Draft a8381e40; 183 exact identities reconciled; manuscript CI 46695999818 passed; PDF committed at 433b9076 | Initial draft delivery complete; P14-2/P14-3/P14-4 remain auxiliary independent verification/review |
| P14-2 | queued | P14-1 | Durable clean-checkout proof replay and per-theorem audit, no dependence solely on mutable local cache |
| P14-3 | queued | P14-2 | Final citation/overlap review, typeset, inspect PDF, preserve reproducible artifact |
| P14-4 | queued | P14-3 | Independent review and owner publication/attribution decision |

## Starting instructions for Codex

Owner clarification 2026-12-01: replace the previous paused goal with the full universality portfolio. Local Nix/Rust/Lean verification is the primary iteration gate; use existing content-keyed local caches and memory-bounded compilation. Commit durable local test and axiom evidence, push checkpoints, and verify SHA. GitHub Actions is optional supplementary verification, not a routine waiting/polling gate. See AGENTS.md for the scoped policy. Initial Frontier14 PDF delivery is complete and independent review is nonblocking.

Read AGENTS.md, STATE.md, research/RESEARCH_POLICY.md, RESEARCH_PORTFOLIO.md, this ledger and the existing dossier. Follow the current Rust branch, use pinned Nix and Lean, do not overwrite concurrent work. The next session may autonomously execute the approved work packages, resuming A02 calling-convention work, and independently completing P14 review as appropriate. When a package is refuted, obstructed, resource-blocked or genuinely exhausted, write a concise dead-ends/<ID>-<topic>.md note following the portfolio's evidence format, update this ledger and select the highest-value actionable package. Keep exact bounds and distinguish inconclusive search from proof. Continue within the Wolfram-S scope until a credible full solution, owner decision, genuine exhaustion or explicit stop. No new leaf frontier, no external submission, no paid compute. Commit/push and verify remote SHA at each verified milestone. Escalate conceptual problems with a precise question, not a request to approve routine package transitions.

## Existing method-obstruction references (not new results)

- regular-separators.tex documents a protected recurrence outside the earlier unbounded predecessor-language candidate: incompleteness of that recognizer, not of permanent-protection decision procedures generally.
- FRONTIER14.md documents 24 rejected fixed-macro grammars subsequently repaired by generic pure prefixes, and six construction-cap skips. Keep these as a caution against conflating failed abstractions with negative mathematical results.
- The paper and proof dossier document historical CI runner interruptions and Lean elaboration limits; these are resource/engineering blockers, not counterexamples.
- Waldmann's decidable normalization and non-erasure of variable subtrees restrict ordinary halting and SK-definability routes; not a general disproof of ongoing computational universality.
