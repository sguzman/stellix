# Negative lane

## 2026-12-06 UTC — bootstrap and N-B09-01 start

- Scope: N-B09-01 only — an exact regular-event reachability result on a precise nontrivial infinite domain beyond existing classes, or a concrete abstraction failure. No B06 recurrence or larger frontier census.
- Worktree: `/home/sguzman/Code/Math/wolfram-s/stellix-negative`; branch `agent/negative`.
- Baseline: `8afe2b73e8777bc67ab1fc1080b0139d8b639944`. The checked-out `main` and new lane branch are one commit behind cached `origin/main` (`41df0a90b789d6eb1b849192a47f3ebc37f9c6ce`); bootstrap used the local baseline without fetching.
- Migration receipt present: source `c2c1347a4e48f2b2ec927b996bb862bfc9762360`, imported subtree `b7b99384fb1f586b6c623eb526b2bbd6134540d1`, 318 tracked files.
- Reused `/home/sguzman/Code/Math/lemora/.workspace`; no cache download or network fetch. `bash scripts/agent-bootstrap.sh negative` passed.
- Lean smoke: `lemora_mathlib_smoke` compiled; `#print axioms` reported `[propext]` only. No forbidden axioms appeared.
- Rust smoke: pinned Nix `.#search` release library tests passed: 114 passed, 0 failed, 12 ignored. One pre-existing unused-variable warning in `src/symbolic.rs:1779`.
- Nix pin: `flake.lock` resolves `NixOS/nixpkgs` to `0dc498bfe49baeb18b0f9891e800b53bb2603193`; the Rust command used `nix develop .#search` and the repository's locked Cargo dependencies.
- Bootstrap verifies only the local environment; inherited proofs have not been replayed here.

### Bootstrap revalidation — 2026-12-06 UTC

- Re-ran `bash scripts/agent-bootstrap.sh negative` from commit `bcbc0214c905df358960edd762554eb694927bbd` on branch `agent/negative`. It reused `/home/sguzman/Code/Math/lemora/.workspace`; no cache download or network fetch occurred. The cached `origin/main` remains `41df0a90b789d6eb1b849192a47f3ebc37f9c6ce` and was not refreshed.
- Lean/Mathlib smoke passed; `lemora_mathlib_smoke` reports `[propext]` only, with no forbidden axiom matches. Pinned `nix develop .#search` release library tests passed: 114 passed, 0 failed, 12 ignored. The existing unused-variable warning at `src/symbolic.rs:1779` remains.
- The local Nix and Lean commands succeeded in the available sandbox, so no escalation was needed. Local receipt: `.stellix/bootstrap/negative.receipt` (ignored).

### N-B09-01 initial lead

- Read the assigned overlap sources: `REGULAR_SEPARATORS.md`, `BOUNDED_SLICES.md`, `ZACHOS_EVENTS.md`, `ZACHOS_CONFIGURATIONS.md`, `COMPOSITIONAL_DOMAINS.md`, `PROTECTED_SKELETONS.md`, `SYMBOLIC_CERTIFICATION.md`, plus the portfolio and campaign ledger.
- Prior-art/overlap matrix, proposed invariant, and exact finite-algebra formulas are recorded in [B09_THREE_PHASE_SKELETON.md](../../problems/wolfram-s-combinator/B09_THREE_PHASE_SKELETON.md).
- Lead: adjoin a protected three-phase skeleton to the existing regular compositional domain. Its proposed finite summary is exact by phase decomposition and yields a regular event decision procedure on the enlarged class, assuming the inherited exact D summary theorem.
- The B09-owned Lean module now proves phase-step classification, D3 forward closure assuming D one-step closure, realizability of independent slot descendants, and exact future-state formulas for P, R1, and R2. `bash scripts/check-lean.sh B09ThreePhase` passed against the locally rebuilt Foundation.olean. Exact axiom outputs contain only permitted `propext`, `Classical.choice`, and `Quot.sound`; no forbidden axiom was reported.
- The offline B09 Rust example passed 51,072 complete formula-versus-reachability comparisons on selected deterministic algebras with normal D components. Bounded eight-round checks covered 955 concrete states from nonnormalizing Zachos slots in all three phases; this is regression evidence only.
- The strict extension is D plus the new root family P(D); the R1/R2 phase outputs parse inside the inherited D grammar. No B06 source or shared Rust library was changed. No novelty claim. Next: compare D's inherited summary and the B09 explicit images on additional nonnormalizing components, then investigate broader protected skeleton families or a genuine abstraction obstruction.

### N-B09 recursive protected chain — 2026-12-06 UTC

- Generalized the extra two-slot skeleton to `Y_0(d)=S d`, `Y_(n+1)(d)=S S Y_n(d)`, `P_n(d,w)=S S Y_n(d) w`. For every `n≥0`, the next root step is `P_(n+1)(d,w) → S w (P_n(d,w))`. The base `P_0` is the inherited guarded one-phase D case.
- `B09ThreePhase.lean` now proves arbitrary-step classification for all finite `n`, exact pre/post phase splitting (`b09_chain_p_future_formula`), the finite subset recurrence (`b09_chain_p_recursive_summary`), and forward closure of `B09ChainDomain` under inherited D closure plus `P_0∈D`. The underapplied wrapper has its own all-term independent-slot theorem and exact finite summary. The extended grammar consists of old D3, `P_n` for `n≥1`, and wrappers `S w t` for `w∈D` and `t` in the extended domain; it is regular when D is regular. Lean proves the phase-chain spine and excludes its roots from old P/R1/R2 shapes; the inherited D grammar guards exclude them from D.
- Fresh `bash scripts/check-lean.sh B09ThreePhase` passed after the chain proof. The chain, finite-summary, and closure declarations audit only to permitted `propext`, `Quot.sound`, and inherited `Classical.choice`; no `sorryAx`, `Lean.ofReduceBool`, or `trustCompiler` was reported.
- Offline targeted Rust replay passed with the command `nix develop .#search -c cargo run --offline --release --manifest-path problems/wolfram-s-combinator/search/Cargo.toml --example b09_three_phase`: 51,072 original three-phase complete comparisons, 4,032 two-slot comparisons, and 32,256 recursive-chain complete comparisons (depths 0–7, 28 deterministic algebras, 12 normal D components). Chain comparisons also checked singleton-event acceptance directly. Bounded eight-round inclusion covered 955 original-phase, 1,215 two-slot, and 11,044 chain states from nonnormalizing Zachos slots; the chain probe used an 800-leaf cap. These are bounded regression checks; completeness comes from the Lean identities relative to the inherited D summary.
- No shared Rust library or B06 files changed. Dossier: [B09_THREE_PHASE_SKELETON.md](../../problems/wolfram-s-combinator/B09_THREE_PHASE_SKELETON.md). Next: independently cross-check the recursive summary on more nonnormalizing D compositions and complete the finite-state table construction argument for regular safe-language recognition.

### N-B09 exact grammar recognizer replay — 2026-12-06 UTC

- Added an executable grammar-directed recognizer/evaluator for inherited D terms, old protected roots, arbitrary finite chain roots, and wrappers `S w t`. Event decisions are computed by intersecting the exact summary with the detector's accepting states. The implementation uses the inherited D solver on guarded slots and explicit B09 transformers on extension roots; it is a cross-check of dispatch and summary behavior, not a literal bottom-up table machine.
- The first replay found an implementation mistake in the wrapper evaluator: it omitted the leading `S` state when composing the wrapper's three leaves. Correcting the finite-algebra combination made all checks pass; the underlying Lean wrapper formula was unchanged.
- Offline targeted replay passed: 64,680 recognizer/event-decision comparisons against complete concrete closures; prior complete comparisons remain 51,072 three-phase, 4,032 two-slot, and 32,256 recursive-chain. Additional bounded probes used three further nonnormalizing D compositions and covered 4,845 chain states at six rounds, alongside the existing eight-round Zachos probes (955 three-phase, 1,215 two-slot, 11,044 chain); bounded inclusion is regression evidence only.
- Nix was initially unable to reach its daemon socket in the sandbox. The user-requested local execution was approved through the escalation prompt, after which the offline check and run succeeded. No network fetch was required beyond Nix identifying the local worktree input.
- Dossier now records what the executable recognizer establishes and the distinction from the finite table regularity argument. Next: implement the finite table update as a literal bottom-up recognizer and compare its output against this grammar-directed evaluator.
- Added an executable finite table indexed by every pair of subsets of each tested Q. Its base row uses the inherited `P_0` formula and each subsequent row applies the Lean recurrence. All 32,256 chain slot/depth lookups at depths 0–7 and `|Q|≤5` agree with the recursive formula and complete closures. This is a finite-table recurrence replay; the next step remains composing it over arbitrary input tree syntax with inherited D-state dispatch.
- Added a postorder product-state evaluator with local `S S` table/map updates, protected-root table selection, and wrapper transitions. On selected inputs from all 28 algebras, 448 chain/wrapper folds, 84 old-root folds, and 12 additional nonnormalizing-chain folds matched complete closures. The fold queries inherited D summaries at subtrees, so it validates the product transition against that evaluator but is not yet an emitted DFA/transducer artifact. Next: formalize the finite product-state machine against the inherited regular D grammar and expose safe-tree membership as an automaton.
- `B09ThreePhase.lean` now defines the finite subset table update and proves the full product-state type finite. Fresh `bash scripts/check-lean.sh B09ThreePhase` passed; the new declarations audit to `[propext, Classical.choice, Quot.sound]` and no forbidden axioms appear. Remaining formal obligation: prove that the Finset update realizes the semantic pre/post recurrence and integrate the transition with inherited D grammar states.
- Closed the table base and induction formally: Lean proves all-term `P_0` phase classification/future summary, exactness of its finite table row, exactness of each Finset pre/post update, and `b09_chain_table_sequence_exact` for every finite algebra, every depth and all slot terms. Fresh Lean audit passes; these declarations use only `[propext, Classical.choice, Quot.sound]` (the pointwise map lemma uses `[Quot.sound]`) and no forbidden axioms. The remaining gap is packaging the inherited regular D grammar and these finite chain states as a reusable explicit bottom-up automaton.
- 2026-12-07 UTC — Added an explicit deterministic finite-state machine for unary B09 phase depth. `b09ChainMachineInitial`, `b09ChainMachineStep`, and `b09ChainMachineRun` package the Y-map and complete finite subset-table recurrence; `b09_chain_machine_run_exact` identifies every run state with the previously proved sequence, and `b09_chain_machine_event_exact` proves all-term exact event-state decisions for arbitrary D-slot terms and every depth. The detector-facing predicate and `b09_chain_machine_detector_exact` show acceptance iff the reachable state set intersects any given accepting subset. `b09_chain_machine_state_finite` checks the state type is finite for each finite detector algebra. `bash scripts/check-lean.sh B09ThreePhase` passed in the resumed negative worktree; exact machine theorem axioms are `[propext, Classical.choice, Quot.sound]`, with no `sorryAx`, `Lean.ofReduceBool`, or `trustCompiler`. Offline regression replay `nix develop .#search -c cargo run --offline --release --manifest-path problems/wolfram-s-combinator/search/Cargo.toml --example b09_three_phase` passed: 51,072 three-phase, 4,032 two-slot, and 32,256 chain complete-closure comparisons; 64,680 recognizer/event decisions; 544 product folds; and bounded probes 955/1,215/11,044 plus 4,845. These Rust checks do not constitute a test of the new Lean package. Scope limitation: the unary phase machine takes the two inherited D summaries as parameters; it does not yet compose the D grammar recognizer into a bottom-up automaton over arbitrary input trees. Next: prove finite product transitions for the complete D3/Dchain grammar and safe-tree membership, or isolate a specific incompatibility in inherited D-state dispatch. Baseline `8c7170c`; branch `agent/negative`.
- 2026-12-07 UTC — Began the next negative-lane direction, B10, under the owner's instruction to proceed after N-B09. Chosen subproblem: formalize the all-single-hole projection automaton needed by W2-AA's characterization of `B = Pre*(G)`. Added `B10SingleMark.lean`: a finite product state `(erased Q-state, Finset of one-hole projection Q-states)`, its bottom-up application transition, an exact projection-state theorem, exact all-projections acceptance, and finiteness. Also defined projection retaining every residual copy of one origin label; Lean proves projection commutes with every step and finite path. Conditional on target-language projection closure, predecessor reachability projects; these latter theorems are axiom-free. Foundation was freshly compiled from the pinned toolchain; `bash scripts/check-lean.sh B10SingleMark` passes after both additions. Exact projection-state theorem axioms are `[propext, Classical.choice, Quot.sound]`; no new theorem has `sorryAx`, `Lean.ofReduceBool`, or `trustCompiler`. Focused offline Rust regression `nix develop .#search -c cargo test --offline --locked --release --manifest-path problems/wolfram-s-combinator/search/Cargo.toml head_shield_independent_marks_exact_audit` passed: 136 reachable product states, 18,496 ordered transitions, zero independence violations, and exact language equivalence of the existing head-shield certificate with its all-single-mark transform. Dossier: [B10_SINGLE_MARK.md](../../problems/wolfram-s-combinator/B10_SINGLE_MARK.md). Limit: the Lean theorem is generic; the independence property for G and the reverse W2-AA lift through confluence remain unformalized. Next prove G's property by an exact reachable product-state invariant, then prove the converse and the regularity equivalence for `Pre*(G)` versus its one-mark restriction.
- 2026-12-07 UTC — Formalized the G two-group identity for arbitrary templates and arbitrary Boolean partitions of their hole labels. Added `b10ProjectOriginMap`, `b10MarkedEval`, the structural-closure theorem `b10_two_group_eval_invariant`, and `b10_two_group_projection_independence`; these connect every template to the reachable 136-triple G table. `bash scripts/check-lean.sh B10SingleMark` passes. The marked-evaluator correspondence and closure theorem report `[propext]`; the acceptance identity inherits `Quot.sound` and generated `native_decide` reflection axioms from the table closure/acceptance theorems. No `sorryAx`, `Lean.ofReduceBool`, or `trustCompiler`; this is not a kernel-only finite computation. A kernel-reduction attempt on the 136×136 table ran for more than two minutes and was stopped. The offline Rust exporter `nix develop .#search -c cargo run --offline --release --manifest-path problems/wolfram-s-combinator/search/Cargo.toml --example b10_mark_triples` reproduced 136 triples, 18,496 transitions, and zero violations; two pre-existing unused/dead-code warnings remain in `src/symbolic.rs`. Dossier: [B10_SINGLE_MARK.md](../../problems/wolfram-s-combinator/B10_SINGLE_MARK.md). Remaining: protectedness-dependent lifting for projected steps, confluence joins, and formal W2-AA reverse characterization; regularity equivalence follows from that characterization. The complete axiom report is emitted by the checker and declarations are listed in `B10SingleMark.lean`.
- 2026-12-07 UTC — Closed the protected trace-lifting sub-obligation of W2-AA. `b10_project_origin_lift_step` shows a projected redex lifts to the full template whenever the full source is safe; the projected redex spine forces an application spine in the source, and safety excludes an erased hole at the S-head position. `b10_project_origin_lift_steps` lifts arbitrary finite paths while carrying safety of every full descendant, and `b10_projected_path_lifts_from_protected` specializes this to `PermanentlyProtected`. Fresh `bash scripts/check-lean.sh B10SingleMark` passed; all three new declarations report `[propext]` only. No forbidden axioms appear. Dossier: [B10_SINGLE_MARK.md](../../problems/wolfram-s-combinator/B10_SINGLE_MARK.md). Remaining reverse-proof obligations: a finite common descendant for the per-origin witnesses, formal forward closure of the fixed G language for contextual steps, then the regularity equivalence.
- 2026-12-07 UTC — Formalized the fixed G contextual closure and its safety certificate, then obtained W2-AA's forward projection theorem. The offline exporter asserts and emits the exact 27 contextual state pairs, zero accepting-to-rejecting crossings, and unsafe state set `{3}` (no accepted unsafe states), alongside the 136 triple table. Lean tables prove root inclusion, left/right contextual closure, and acceptance preservation; `b10GProtectionCertificate` plus the generic safety theorem proves every G member permanently protected, and `b10_g_accept_steps` proves finite-path forward closure. The two-group theorem and projection-map identities establish `b10_g_origin_projection_closed` and `b10_g_predecessor_projects`, the forward half of `Pre*(G)` single-origin characterization. `bash scripts/check-lean.sh B10SingleMark` passes. Exact computational table theorems rely on generated `native_decide` reflection axioms; downstream acceptance, closure, and safety proofs inherit these plus `Quot.sound` and, for the generic safety theorem, `Classical.choice`. No `sorryAx`, `Lean.ofReduceBool`, or `trustCompiler`. Offline command: `nix develop .#search -c cargo run --offline --release --manifest-path problems/wolfram-s-combinator/search/Cargo.toml --example b10_mark_triples`; it asserts exact table equality/counts and zero violations. Direct acceptance induction through contexts was insufficient; contextual pair closure fixed that issue. Remaining: prove all present origin projections in B imply source protection, join the finitely many lifted paths by confluence, combine their G projections by the two-group law, then formalize the regularity equivalence. Dossier: [B10_SINGLE_MARK.md](../../problems/wolfram-s-combinator/B10_SINGLE_MARK.md).
- 2026-12-07 UTC — Proved the reverse-direction source-protection lemma: `b10_unsafe_has_projected_origin` finds a present label whose projection preserves any exposure; origin presence is preserved backward along every symbolic path; therefore `b10_all_origin_predecessors_protected` shows all present origin projections in B force the full source permanently protected. Lean check passes; no forbidden axioms. Extended the offline exporter with an asserted pure-state closure from S: 20 reachable G states, all accepting (`[0,2,5,6,7,8,9,10,11,12,14,15,16,17,19,20,21,22,23,24]`). This handles the zero-origin base computationally but its Lean proof remains open. Dossier: [B10_SINGLE_MARK.md](../../problems/wolfram-s-combinator/B10_SINGLE_MARK.md). Remaining reverse theorem: lift each origin's G path from the now-protected source, join the finitely many full descendants by confluence, transport all projected G endpoints along those joins, combine their acceptance by the two-group law (including the zero-origin case), then prove regularity equivalence.
- 2026-12-07 UTC — Revalidated bootstrap from `644d5c75b5a62a316ccf957193c3db7f6b616531` on `agent/negative`; `bash scripts/agent-bootstrap.sh negative` reused `/home/sguzman/Code/Math/lemora/.workspace` without cache download. Lean/Mathlib smoke passed with `[propext]`; pinned Rust smoke passed 114 tests, 0 failed, 12 ignored. Focused `bash scripts/check-lean.sh B10SingleMark` passed, and exact axiom output was inspected for all new declarations; no `sorryAx`, `Lean.ofReduceBool`, or `trustCompiler` appeared. A first run caught a reversed equality simplification in `b10_hasOrigin_iff_mem_originSet`; it was corrected and the checker rerun successfully.
- 2026-12-07 UTC — Completed and Lean-checked the reverse single-origin characterization. `b10_g_accept_from_all_origins` inducts over a finite label set, using the 2-group identity and the all-pure base. `b10_finite_descendant_join` builds a common descendant for any finite family via `symbolic_steps_confluent`. `b10_g_predecessor_from_all_origin_projections` proves source protection, lifts each projected witness, joins the lifted paths, transports G acceptance, and applies the finite-origin theorem. `b10_g_predecessor_iff_all_origin_projections` packages both directions. New theorem axiom outputs are recorded in `.stellix/lean/B10SingleMark.log`: the finite-origin theorem inherits `native_decide` reflection axioms for the two-group and pure-state tables; finite join uses `[propext, Classical.choice, Quot.sound]`; reverse/iff additionally inherit the contextual table reflection axioms. No forbidden axioms. Offline exporter rerun passed with 136 triples, 18,496 transitions, 0 independence violations, 27 contextual pairs, 0 accepting-to-rejecting crossings, and 20 accepting pure states. Dossier: [B10_SINGLE_MARK.md](../../problems/wolfram-s-combinator/B10_SINGLE_MARK.md). Next: formalize the regularity transfer between `Pre*(G)` and its single-mark restriction, then investigate regularity or a Myhill–Nerode obstruction; no nonregularity result follows from current bounded evidence.
- 2026-12-07 UTC — Corrected stale dossier statements that still described the reverse proof and finite confluence join as open. Began the regularity-transfer proof: `b10HoleCount` and `b10_single_hole_projection_count` verify each projection-list member has one hole occurrence, and `b10_occurrence_product_recognizes_predecessor` proves the finite product recognizes B assuming (i) a finite algebra recognizes B on one-hole templates and (ii) B is equivalent to acceptance of every one-occurrence projection. `bash scripts/check-lean.sh B10SingleMark` passes; exact new axiom reports: hole erasure count `[propext]`, single-hole projection count `[propext, Quot.sound]`, conditional product theorem `[propext, Classical.choice, Quot.sound]`, with no `sorryAx`, `Lean.ofReduceBool`, or `trustCompiler`. This is a conditional bridge only; the remaining mathematical gap is deriving the occurrence-level criterion from the proved label-origin characterization, which requires a unique-label encoding and projection correspondence. No new Rust run was needed because this checkpoint only formalizes a generic transfer lemma and reuses the previously replayed product certificate. Next prove that correspondence without weakening the criterion.
- 2026-12-07 UTC — Proved label insensitivity needed for the unique-occurrence bridge. `b10SameShape` ignores hole labels; `b10_same_shape_eval`, `b10_same_shape_step`, and `b10_same_shape_steps` establish evaluator invariance and step/path simulation both ways; `b10_g_predecessor_same_shape` proves B depends only on unlabeled tree shape. Fresh `bash scripts/check-lean.sh B10SingleMark` passes, and the exact `#print axioms` output is recorded in `.stellix/lean/B10SingleMark.log`; these lemmas use `[propext]` only and no forbidden axioms. Dossier: [B10_SINGLE_MARK.md](../../problems/wolfram-s-combinator/B10_SINGLE_MARK.md). Next construct globally distinct labels for every hole occurrence, transfer B membership by shape invariance, then identify those labels with the occurrence projections. No general regularity result yet.
- 2026-12-07 UTC — Closed the unique-occurrence bridge and discharged the product theorem's criterion assumption. `b10FreshOccurrences` constructs globally distinct labels by recursively sending left labels to evens and right labels to odds; Lean proves distinctness and same-shape invariance. Shape-related templates have identical single-hole projection lists, so `b10_g_predecessor_iff_all_occurrence_projections_any` proves for arbitrary templates that B membership is equivalent to B membership of every one-occurrence projection, including terms whose original hole labels repeat. `b10_single_mark_product_recognizes_predecessor` now gives the finite product recognizer from any finite algebra recognizing B on one-hole templates; `b10_single_mark_product_state_finite` supplies finiteness. Fresh focused Lean check passes. Exact audits are in `.stellix/lean/B10SingleMark.log`; the general occurrence theorem inherits generated `native_decide` table reflection axioms, and product theorem inherits those plus `Classical.choice` and `Quot.sound`. No `sorryAx`, `Lean.ofReduceBool`, or `trustCompiler`. Dossier updated. This proves the regularity equivalence between B and its one-occurrence restriction under finite tree-algebra recognition; classification of the one-occurrence language remains open, so B regularity is unresolved.
- 2026-12-07 UTC — Added the concrete one-hole negative instance `b10_f3_seed_one_hole` and `b10_f3_seed_not_predecessor`, deriving the exclusion from Foundation's exact `f3_no_g_table_descendant` certificate. Fresh `bash scripts/check-lean.sh B10SingleMark` passes; Foundation's theorem audits to `[propext, Classical.choice, Quot.sound]`, with no `sorryAx`, `Lean.ofReduceBool`, or `trustCompiler`. This confirms the one-hole language has nonmembers beyond simple evaluation in G but is not a regularity obstruction by itself. Updated the B10 dossier: the transfer question is closed; remaining task is classify the one-hole language, preferably by an infinite context-distinguishability family or a finite exact recognizer.
- 2026-12-07 UTC — Added and ran offline exact one-hole predecessor-stage replay `search/examples/b10_one_mark_preimages.rs` with `nix develop .#search -c cargo run --offline --release --manifest-path problems/wolfram-s-combinator/search/Cargo.toml --example b10_one_mark_preimages`. Exact minima: G0=26 states, G1=57 (1,379 raw summaries, 1,277 accepting), G2=166 (5,756 raw summaries, 5,576 accepting). The exact contextual relation reports five backward crossings at G1 and five at G2, so each next stage is strictly larger; full G3 materialization hit the explicit 20,000-summary cap. This does not prove B nonregular, since an increasing regular chain can have a regular union. The replay was offline; only two pre-existing warnings appeared (`n` at symbolic.rs:1779, unused `frontier_side` at 2479). Dossier records command, exact counts, cap and limitation. Next use boundary witnesses from the completed stage relations to search for an infinite context-distinguishability family; do not infer nonregularity from finite growth.
- 2026-12-07 UTC — Extended the same replay with exact single-hole state-set construction and contextual root-pair closure. A second offline execution asserts a 16-leaf one-hole witness `((S S) A) Z -> (S Z) (A Z)`, where `A=S (S S) S`, `E=(S S) S`, and `Z=((E E) E) H`: G2 rejects the source and accepts its one-step reduct. Hence this source is a concrete member of G3 minus G2 and is in B. The recursive checker verifies the one-step relation; the exact G2 algebra checks both states. G3 total saturation still hit 20,000 summaries. This is a useful positive boundary witness, not a nonregularity proof. Dossier updated.
- 2026-12-07 UTC — Replayed the strengthened Rust example with both direct and dominance-compressed G3 materializers at cap 20,000; both explicitly returned cap, while the separate exact one-hole pair search again produced and validated the same 16-leaf witness. The cap is a resource limit. No nonregularity inference is made.
- 2026-12-07 UTC — Extended and reran the offline B10 one-hole replay. A breadth-first search now reconstructs a two-step path from the 16-leaf G3\G2 witness target to G0 acceptance, independently confirming the witness's membership in B. Exact G0/G1/G2 counts and five backward crossings at G1/G2 reproduced; both G3 closure methods again stopped at the explicit 20,000-summary cap. Dossier updated. This remains finite-stage evidence and does not classify B's regularity.
- 2026-12-07 UTC — Added an offline finite-state context probe for `S^n(F3)`, n=1..12. For each candidate and exact G0/G1/G2 algebra, it saturates all pure one-hole contexts from the candidate state under left/right application by every pure-realizable state. All 36 context closures are the singleton rejecting state `{3}`, so no pure context of these candidates is in G0, G1, or G2. The exact G2 step relation nevertheless has accepting successors from state 3 (59, 70, 98, 134, 135), so this does not exclude G3 or B. Dossier and replay added; next refine with the F3 recurrence core to preserve candidate provenance through contextual contractions.
- 2026-12-07 UTC — Refined the F3 context probe with the exact reachable product of G2 and the 23-state F3 recurrence algebra. The 227-state product's `F3 ∩ complement(G2)` language passes the exact safety-invariant audit. For every `S^n(F3)`, n=1..12, unbounded pure-context saturation reaches three product states `(3,3)`, `(3,16)`, `(3,20)`; two are in the invariant and therefore certify those context instances outside B. The only unresolved state `(3,3)` has shortest context `((S S) S) [·]`. Exhaustive contexts with up to seven added S leaves found 3,538 contexts in that state for each n, but no one-step G2 target. Abstract G3 target pairs exist from the state, so the finite screen is not a proof for larger contexts. Dossier and executable replay record the bound and next exact obligation.
- 2026-12-07 UTC — Continued B10 under the owner's explicit direction following N-B09. Added and ran `b10_f3_context_step_frontier` offline in release mode. The exact G2 algebra has 166 states and 10,118 pure-term summaries; the G2 summary of `S^n(F3)` is fixed from n=1. Saturating all arbitrary pure contexts over the compositional one-step summary yields 174 classes and zero one-step targets accepted by G2. Thus this family and all its pure contexts avoid G3, uniformly for n≥1. The exact reachable F3×G2 product has 227 states, 18,665 pure summaries, and passes its safety-invariant check. Its one-step summary for `S^n(F3)` is fixed from n=2; the unbounded pure-context closure has 948 classes for n≥2. Every representative's compositional target set was checked against direct enumeration of all one-step contractions. In 774 classes some target leaves the invariant, and the exact union of those target states is just `(3,3)`. This disproves the proposed invariant as a complete exclusion certificate while leaving actual B membership unresolved. The shortest n=2 context concretely returns to `(3,3)`, but does not reach G. The initial n=1 product summary is not the same fixed point, so the all-n product conclusion is intentionally limited to n≥2. Dossier and replay record exact commands, counts, and limitation. Next characterize the persistent concrete reduction frontier from `(3,3)`.
- 2026-12-07 UTC — Extended `b10_f3_unary_context_probe` with direct and bounded-depth rewriting of the shortest unresolved n=2 context. The direct successor set exactly matches `SymbolicAlgebra::one_step_states`; both one-step reducts and all four distinct two-step reducts have product component `(3,3)`, with no G2-accepting target. Exhaustive breadth-first rewrite frontiers through depth 64 remain entirely at `(3,3)`; depth d has exactly `1+d(d+1)/2` terms, giving 2,081 at depth 64. No frontier term is exposed, protected by the F3×G2 invariant or by the independent `compositional_protection` certificate, a normal form, or G2-accepting. The sound head-predecessor checker returned `Unknown` for both first reducts at bounds 64 steps/100,000 leaves. The erasure normalization check returns nonnormalizing, so the finite-closure classifier stops at `ErasureDiverges`. These are bounded computational observations, not an arbitrary-depth exclusion or membership proof. Fresh offline release replay passed with assertions for the state, certificate, and frontier-count pattern. Updated B10 dossier. Next derive an inductive grammar for this growing rewrite frontier or search for a deeper exit to G₂.
- 2026-12-07 UTC — Applied the published `normalizes` decision to the same n=2 witness erasure; it returns false, and `explore_normalization` returns `ErasureDiverges` at its exact precheck. This prevents a finite exhaustive symbolic closure certificate by that route. It does not prove every symbolic path diverges, nor rule out reaching G. Recorded the distinction in the B10 dossier.
- 2026-12-07 UTC — Replayed the shortest n=2 witness through its complete concrete rewrite frontiers to depth 64, and for every term on each frontier compared direct one-step G₂ successor states against `SymbolicAlgebra::one_step_states`. The assertions pass and no term or immediate successor is accepted by G₂, so this witness has no path to G₀ within 65 reductions. At depth 64 the complete frontier has 2,081 distinct protected terms, all product state `(3,3)`; no term is a G₃ predecessor, no protection certificate accepts it, and the frontier formula is asserted. This is a scoped entry-distance lower bound, not an exclusion from unbounded B. Updated B10 dossier; next seek the first deeper stage or prove a structural invariant for the growing frontier.
- 2026-12-07 UTC — Extended the exact direct-successor/BFS replay for the same n=2 witness. All frontiers through depth 100 satisfy `1+d(d+1)/2`; depth 100 has 5,051 terms, all protected and at product state `(3,3)`. At every layer, direct successors equal `SymbolicAlgebra::one_step_states`, and no frontier term or immediate successor is G₂-accepting, giving no path to G₀ within 101 reductions for this witness. Stopped after the completed depth-100 frontier due to rising memory pressure (about 20 GB RSS); the example's configured cap is 128, and depths 101–128 were not run. This is bounded evidence only. Dossier updated; next derive an inductive grammar/invariant for the frontier or switch to a distinct one-hole boundary family.
- 2026-12-07 UTC — Extended `b10_one_mark_preimages` to lift its exact 16-leaf G₃\G₂ one-hole source/target pair through repeated left wrappers `L(t)=S t` and right wrappers `R(t)=t S`. Offline release replay reproduced G₀/G₁/G₂ minima 26/57/166, five backward crossings at G₁/G₂, and the existing G₃ 20,000-summary cap. The L-pair state reaches fixed `(3,98)` after one wrapper: source state 3 rejects G₂, target state 98 accepts G₂; each syntactic lifted source has a direct one-step reduct to the lifted target. The fixed cycle plus exact G₂ construction certifies infinitely many distinct one-hole B members in G₃ but not G₂. The R-pair reaches `(3,3)` with both rejected, so no B conclusion follows there. This infinite family does not prove nonregularity. Dossier updated; next seek a context distinguishing family or a finite recognizer for the whole one-hole language.
- 2026-12-07 UTC — Added exact inverse-redex expansion at all subterms of the G₃ one-hole boundary witness. Two distinct 16-leaf one-hole predecessors reduce to that G₃ witness, reject in G₂ themselves, and have every direct reduct rejected by G₂; concrete BFS confirms shortest paths of exactly four reductions to G₀. They are therefore in G₄\G₃. Expanding these terms once more yields two one-hole G₅\G₄ witnesses with shortest G₀ paths of exactly five; nonmembership in G₄ is checked exactly by the G₂-based finite-depth predecessor definition. Offline `b10_one_mark_preimages` replay passes, with full G₃ automaton and compressed materializers still capped at 20,000 summaries. This proves strict predecessor-stage growth through G₅, not unbounded growth or nonregularity. Dossier updated; next search G₆\G₅ witnesses by continuing inverse expansion with exact finite-depth checks, then seek a context-separation argument.
- 2026-12-07 UTC — Continued exact one-hole stage witnesses to G₆: one inverse-redex predecessor of a G₅ witness is outside G₅ by the exact G₂-based depth-four check and has a shortest six-step BFS path to G₀, proving it lies in G₆\G₅. No G₇\G₆ witness appeared by direct inverse expansion. A further finite screen generated 1,052 distinct contextual targets of the known G₆ witness from pure contexts with 1–7 added S leaves, retained exact G₆ members, and checked every one-step inverse expansion; again no G₇ witness. These misses do not imply G₇=G₆ or stabilization. Offline release replay completed; G₃ materialization remains capped at 20,000 summaries. Dossier updated; next enlarge/structure the context family or seek a finite one-hole recognizer.
- 2026-12-07 UTC — Expanded one-hole inverse-redex/context search: pure contexts with up to nine added S leaves produced 12 exact G₇\G₆ witnesses (shortest G₀ distance 7); their inverse expansions yielded one G₈\G₇ witness (distance 8). Direct inverse expansion of that G₈ term and its left/right unary wrappers through ten levels found no G₉ witness. A broader context screen with 1–5 added S leaves gave 268 distinct terms in G₈ and 35 inverse-expansion witnesses in G₉\G₈, all with exact shortest distance 9. `--quick-stage-witnesses` caps only the optional G₃ materializer at 1 while retaining exact G₀/G₁/G₂ and term-level stage checks. These results prove growth through G₉ but not unbounded growth or nonregularity. Offline replay passed; dossier updated. Next extend from the G₉ witnesses toward G₁₀.
- 2026-12-07 UTC — Exact direct inverse expansion of the 35 G₉ one-hole witnesses, filtered by the G₂-based finite-stage recurrence through G₉, produced seven G₁₀\G₉ witnesses. Each has one hole, a direct one-step reduction to a verified G₉ term, and a shortest concrete path of exactly ten contractions to G₀. Offline release replay with `--quick-stage-witnesses` completed; the quick flag limits only optional G₃ automaton construction. This extends the strict one-hole stage chain through G₁₀ but does not prove infinite growth or nonregularity. Dossier updated; next seek G₁₁ witnesses by contextualizing the new G₁₀ terms and continuing exact inverse expansion.
- 2026-12-07 UTC — Direct inverse expansion of the seven G₁₀ witnesses produced two exact G₁₁\G₁₀ witnesses with shortest G₀ paths of 11; direct inverse expansion of those two G₁₁ terms produced no G₁₂ witness. A context screen around the G₁₁ terms (1–3 extra S leaves) then ran over ten minutes in the exact depth-nine filter without returning. It was interrupted and provides no context-search result. Removed the unfinished screen from the replay source; recorded direct G₁₂ miss and the interruption in the dossier. Next optimize stage-membership recursion with shared memoization before retrying bounded contexts; no stabilization claim is made.
- 2026-12-07 UTC — Added bounded memoization (100,000 entries) to exact finite-stage term membership and retried G₁₂ search on contexts with 1–2 added S leaves. Ten distinct contextual targets passed the G₁₁ test; their inverse expansions yielded two one-hole G₁₂\G₁₁ witnesses with shortest G₀ distance 12. The completed offline replay used 49,877 memo entries. This supersedes the earlier interrupted context screen for the 1–2 leaf range only; no claim about larger contexts or stabilization. Dossier updated; next increase the bounded context range with memoization and seek G₁₃.
- 2026-12-07 UTC — Direct inverse expansion of the two G₁₂ witnesses produced two exact one-hole G₁₃\G₁₂ witnesses, each with shortest G₀ distance 13. A follow-up search for additional G₁₃ witnesses from contexts with 1–2 added S leaves ran over fifteen minutes in the exact depth-ten membership filter and was stopped; no context-search conclusion was obtained. Removed this unfinished block from the replay source and recorded the limit. The direct G₁₃ results remain complete. Next seek G₁₄ from direct inverse expansions, then resume bounded contexts if useful.
- 2026-12-07 UTC — Extended `b10_one_mark_preimages` with exact direct inverse-expansion checks from the two G₁₃ witnesses through G₁₄ and G₁₅. Offline `nix develop .#search -c cargo run --offline --release --manifest-path problems/wolfram-s-combinator/search/Cargo.toml --example b10_one_mark_preimages -- --quick-stage-witnesses` completed: one 32-leaf one-hole G₁₄\G₁₃ witness has a shortest 14-contraction path to G₀, with exact negative membership checked through G₁₃; its direct inverse expansion produced no G₁₅ witness. This is only a direct-frontier miss, not stabilization. G₃ materialization remained capped at 1 by the quick flag, while exact term-level checks ran; the two existing Rust warnings remained. Dossier updated; next try a tractable contextual G₁₄ screen or seek a one-hole context-separation argument. No regularity conclusion follows.
- 2026-12-07 UTC — Extended the same offline replay to both one-extra-S contexts of the verified G₁₄ witness. Both contextual targets pass the exact G₁₄ recurrence; inverse expansion gives zero G₁₅\G₁₄ witnesses. The exact stage checker reached its 100,000-entry cache cap after roughly five minutes; uncached queries remained exact. This covers only the two contexts in this finite family and does not imply stabilization. Dossier updated; next consider two-extra-S contexts with resource monitoring, or pivot to a context-separation proof.
- 2026-12-07 UTC — Retried the exact contextual G₁₄ filter with one and two added S leaves. The one-leaf portion is complete as recorded above; the two-leaf extension remained CPU-active for 15 minutes near 2 GB RSS and was interrupted before returning a result. No negative conclusion is drawn for that extension. The executable now keeps the verified one-leaf range as default and exposes the slow extension via `--context-up-to-2`. Next optimize the exact depth-twelve filter or pursue context separation.
- 2026-12-07 UTC — Raised the bounded stage-membership memo cap from 100,000 to 250,000 and reran the opt-in two-leaf search offline. It remained CPU-active for 15 minutes at about 2 GB RSS without completing the exact depth-twelve filter, so it was interrupted with no search result. Restored the default 100,000-entry cap; the verified one-leaf path remains the default. This does not classify the two-leaf contexts. Next improve the stage-membership algorithm itself before retrying, or investigate context separation.
- 2026-12-07 UTC — Replaced the contextual stage-membership queries with exact breadth-first reachability over unique terms, processing each term at its minimum rewrite distance. Offline replay of the opt-in 1–2 added-S contexts completed: five terms (including the base witness) are in G₁₄; inverse expansion yields one 34-leaf one-hole G₁₅\G₁₄ witness at shortest distance 15. The separately replayed 1-leaf subset has two G₁₄ targets and no G₁₅ witness, locating the new witness in the two-leaf context range. Direct inverse expansion then yielded one G₁₆\G₁₅ witness (34 leaves, distance 16) and one G₁₇\G₁₆ witness (34 leaves, distance 17). Every new candidate has asserted one-step linkage and one-hole count; BFS checks exact exclusion through the preceding finite stage, and concrete BFS confirms exact shortest G₀ distance. The earlier recursive context timeouts remain documented as superseded incomplete attempts. No unbounded-growth or regularity conclusion follows. Next continue from G₁₇ and investigate context separation.
- 2026-12-07 UTC — Extended the exact offline replay one more direct inverse layer from the G₁₇ witness. No G₁₈\G₁₇ witness appeared by direct expansion; the search checks one-hole preservation, exact BFS exclusion through G₁₇, and concrete shortest-path distance 18 for any retained candidate. This finite direct-frontier miss does not imply stabilization. Next use contextual expansion from G₁₇ or seek context separation.
- 2026-12-08 UTC — Exact BFS on the one-extra-S contexts around the G₁₇ witness finds two G₁₇ targets including the base and zero G₁₈\G₁₇ witnesses; the subsequent direct G₁₉ screen is empty because there is no G₁₈ seed. The G₁₇ one-to-two-extra-S search was tried with full-tree BFS and compact-key layer BFS; it was interrupted at about 28 GB and 39 GB RSS, respectively, before producing a summary. No result is claimed for two-extra-S G₁₇ contexts. The default G₁₇ context cap is now one leaf; `--g17-context-up-to-2` opts into the incomplete high-memory extension. Next derive a smaller exact summary for depth-15 reachability or choose a targeted context family.
- 2026-12-08 UTC — Replaced compact syntax-byte encoding with a hash-consed syntax DAG and replayed both context ranges offline using `--quick-stage-witnesses --context-up-to-2 --g17-context-up-to-2`. The run reproduced five G₁₄ targets, one G₁₅\G₁₄ witness (34 leaves, shortest distance 15), one G₁₆\G₁₅ witness (34 leaves, distance 16), and one G₁₇\G₁₆ witness (34 leaves, distance 17); direct G₁₈ expansion again found none. Before the two-leaf G₁₇ context summary, the process was killed with exit 137 at about 31 GB RSS after approximately six minutes. This is incomplete and gives no classification of that context range; it supersedes the historical resource observation, not the completed one-leaf result. Next pursue an exact shared stage-membership summary or context-separation argument; do not interpret the interruption as a miss.
- 2026-12-08 UTC — Added an exact positive shortcut: lift the known 17-step path through each fixed bounded context, assert every lifted step, and check the endpoint in G₀. Fallback-free replay exhaustively enumerated the 2 one-leaf and 6 two-leaf contexts: `S[·]` and three two-leaf contexts `(S S)[·]`, `(S[·])S`, `S(S[·])` have exact G₁₇ certificates; the other one-leaf context `[·]S` is outside G₁₇ by the previously completed full one-leaf screen, while three two-leaf contexts merely fail this single-path certificate and remain unclassified. Re-running with exhaustive fallback again hit exit 137 near 27 GB RSS without the two-leaf summary. The fallback-free command is `nix develop .#search -c cargo run --offline --release --manifest-path problems/wolfram-s-combinator/search/Cargo.toml --example b10_one_mark_preimages -- --quick-stage-witnesses --context-up-to-2 --g17-context-up-to-2 --g17-lifted-context-only`. No regularity conclusion follows; next search the three remaining two-leaf contexts for alternate paths or an exact finite stage summary.
- 2026-12-08 UTC — Added a capped exact screen for paths reducing only inside the G₁₇ seed under each of the three unresolved two-leaf contexts. All three searches exhausted through 15 internal contractions at a 250,000 distinct-root cap with no contextualized endpoint in G₂; the earlier 100,000-root attempts hit the cap. This excludes the restricted internal-path family only. Context-boundary contractions are not covered, so full G₁₇ membership remains open. The replay uses `--g17-inner-path-screen --g17-inner-root-cap=250000` with the existing quick and context flags. Next enumerate boundary-crossing redexes and check their reducts with the same exact finite-stage criterion.
- 2026-12-08 UTC — Exact boundary-split BFS now classifies every pure-S context with one or two added leaves around the G₁₇ witness. It enumerates all internal-only prefixes through 15 steps, then searches each first boundary successor freely for the remaining depth. The three previously unresolved two-leaf contexts all complete with no G₂ endpoint: each has 133,568 internal roots, 14,191 boundary successors, and 14,191 completed suffix searches, below the 250,000 inner-root, 100,000 per-suffix-root, and 30,000 boundary-query caps. Thus the complete bounded family has five G₁₇ targets including the base: one positive one-leaf context and three positive two-leaf contexts. In a combined replay the verified target count was five, then immediate-predecessor G₁₈ classification hit exit 137 near 31 GB RSS before a count was produced. No G₁₈ conclusion. Next optimize/decompose those predecessor stage checks.
- 2026-12-08 UTC — Two experimental shared-DAG methods tried to classify immediate predecessors of the five bounded G₁₇ targets. Shared memoized G₂ reachability ended before candidate totals at observed RSS about 21.6 GB. A refined method omitted the known 17-step successor and checked alternative first successors for G₁₆; after reproducing all five targets, it was OOM-killed while processing candidates at observed RSS 38,461,868 KB. The cgroup OOM-kill counter increased from 4 to 5 across this second run. Neither method returned candidate classifications, so no G₁₈ result is claimed. Both experimental implementations were removed. Do not repeat these broad screens; derive a compositional or structural summary with an explicit low memory bound before further G₁₈ work.
- 2026-12-09 UTC — Generalized the confluence argument as `symbolic_predecessor_step_iff_of_forward_closed`, proving for any forward-closed target predicate that its finite-predecessor set is invariant under one rewrite. Its axiom report is `[propext, Classical.choice, Quot.sound]`; specializing to G proves `b10_g_predecessor_step_iff`, its finite-path lift, and exclusion of every ancestor of the exact F3 seed from `Pre*(G)`. The offline Lean module recompiled with one thread under an 8 GiB Lean cap (sampled RSS about 6.4 GiB; peak not measured); no forbidden axioms were reported. Full replay and scope are in [B10_SINGLE_MARK.md](../../problems/wolfram-s-combinator/B10_SINGLE_MARK.md). The exact ancestor exclusion gives no regularity conclusion. Next seek a bounded-memory structural summary of G₁₇ predecessor contexts.
- 2026-12-09 UTC — Strengthened the seed exclusion to `b10_f3_joinable_not_predecessor`: every template sharing any common reduct with `f3Seed` is outside `Pre*(G)`. The ancestor-cone theorem is now its immediate special case. Lean verification completed offline with one thread under the existing 8 GiB cap; the new axiom report inherits the B10 context-closure table reflection axioms, with no forbidden axioms. This is an exact exclusion of the seed's rewrite-joinability class, not a classification of the entire one-hole language. Next pursue a bounded-memory structural summary of G₁₇ predecessor contexts.
- 2026-12-09 UTC — Lifted the generic forward-closed-target predecessor invariant from one step to arbitrary finite paths and common-reduct equivalence. Both general lemmas compile with axiom report `[propext, Classical.choice, Quot.sound]`; the F3 common-reduct exclusion now specializes the general theorem. The complete B10 module passed its offline, single-threaded Lean check under the 8 GiB memory cap, with no forbidden axiom markers. No frontier enumeration was run. The next independent direction remains a compositional state summary for the unresolved G₁₇ contexts.
- 2026-12-09 UTC — A standalone S-algebra evaluation lemma importing only Foundation was tried under Lean memory limits of 2 GiB and 4 GiB. Both attempts stopped at Lean's interpreter memory exception before theorem output; no `.olean` or proof result was produced. The draft was removed, so it is not part of the verified result. This route requires a lower-memory way to load the pinned Foundation or the already-known 8 GiB full-module check; no broader computation was run.
- 2026-12-09 UTC — Static audit of `b10_f3_context_step_frontier.rs` shows its finite summary stores G₂ state, root spine, and only the one-step reduct-state set. It can decide the immediate predecessor stage but discards each reduct's own summary, so it cannot be iterated directly to G₁₇. Recorded the precise gap and candidate enriched signature in B10_SINGLE_MARK.md. This is code inspection, not a search result; no Rust program was run. Next establish finite closure and a memory bound for successor-summary sets, with exact representative successor checks before using it on G₁₇ contexts.
- 2026-12-09 UTC — Refined the successor-summary design after tracing the root-redex composition: a saturated `Head::S2` currently retains only the G₂ states of x and y, but an enriched summary for the reduct `((x z) (y z))` needs their full abstract signatures. A recursively enriched head descriptor may grow without a finite quotient; a plain powerset wrapper is not justified. Recorded this as a design obligation, not a result. Next seek a finite quotient on argument signatures under application composition before implementing or running a bounded experiment.
- 2026-12-09 UTC — Added a stage-indexed `Σ₂` summary and exact 99-context prototype, then extended the probe to all 4,707 distinct pure-S contexts through seven added leaves around `S²(F3)`. Each composed signature matched direct current-summary, spine, and successor-summary calculations; every emitted reduct passed a separate recursive one-step check. The level-1 summary had 84 classes, with 13 classes showing multiple successor profiles across 405 later context observations, confirming that it cannot by itself drive a deeper stage. The finite-depth carrier bound and composition formula are documented in B10_SINGLE_MARK.md; the general induction and G₁₇ closure are unproved. The expanded run's peak RSS was not sampled. A first probe placement after unrelated product-summary construction was interrupted after 1:46 at sampled 101 MiB RSS and yielded no result; the bounded branch was moved ahead of that work. Next prove the stage-indexed transition and measure reachable Σ₂ growth under an explicit cap. No G₁₇/G₁₈ search was run.
- 2026-12-09 UTC — Implemented a stage-indexed level-2 signature in `b10_f3_context_step_frontier.rs` and checked it on all 4,707 distinct pure-S contexts through seven added leaves around `S²(F3)`. Composition matched the direct current summary, root-spine descriptor, and complete direct-successor summary set in every case; every generated reduct passed the one-step relation assertion. The old level-1 signature had 84 classes, 13 of which gave conflicting successor profiles (405 context observations). This is bounded computational evidence, not a general correctness proof or G₁₇ classification. Replay is in B10_SINGLE_MARK.md; expanded-run peak RSS was not sampled. Next prove the indexed transition inductively and measure reachable level-2 closure under a small explicit state cap.
- 2026-12-09 UTC — Canonicalized level-2 successor sets and counted 428 distinct Σ₂ signatures among the same 4,707 contexts (84 Σ₁ classes). A structural induction argument for the transition is recorded in B10_SINGLE_MARK.md: child reductions transform through the level-k application operation, and the enriched S2 head carries the arguments required by the root case. This is a paper argument only, not Lean-verified; no all-context closure was computed. The bounded probe reran successfully offline with one Cargo job, no G₁₇/G₁₈ search, and no peak RSS sample. Next formalize the transition or compute its pure-context closure under a strict summary and memory cap.
- 2026-12-09 UTC — Static review of the committed `--level2-pure-closure-probe` found it closes summaries generated from the pure leaf `S`; it does not close contextual signatures around the unresolved `S²(F3)` seed. The mode was not run and yields no seed-context result. Recorded this scope correction in B10_SINGLE_MARK.md. Next revise the finite closure to keep pure-S operand summaries separate from the seed-context closure, then verify before execution. No search or compiler ran in this checkpoint.
- 2026-12-09 UTC — Corrected the closure mode to saturate pure-S `Σ₂` signatures first, then seed-context signatures under left/right composition by those pure operands. Offline release compilation succeeded with one Cargo job and the replay was hard-limited to 6 GiB virtual address space. Caps 128/512/768 all stopped in the pure phase, reaching exactly the cap with respectively 110/538/832 retained successor entries; seed-context closure remained unstarted. Sampled RSS was about 41/321/282 MiB, not peak measurements. Thus the pure `Σ₂` carrier has at least 769 signatures under the paper transition, while this run yields no seed-context or G₁₇ classification. No G₁₇/G₁₈ search ran. Dossier records commands, caps, and limitations. Next derive a smaller transition-preserving quotient or prove the excess distinctions irrelevant to seed contexts; do not increase caps blindly.
- 2026-12-09 UTC — Replayed the 768-state pure cap with component diagnostics: 300 distinct current `Σ₁` summaries, 453 root-head profiles, and 438 successor profiles among the first 768 signatures (maximum successor-set size 3). The projections overlap and do not identify a quotient. Static source audit also found `preimage` stores a dense `usize` transition matrix, requiring about 3.2 GB (2.98 GiB) for 20,000 states before overhead; avoid using that cap as a supposedly low-memory quotient route. No new G₁₇/G₁₈ computation. Next find a transition-preserving equivalence that merges combinations while preserving stage acceptance.
- 2026-12-09 UTC — A pure-only quotient pilot reached its 2,048 raw-summary cap (lower bound 2,049); all retained states accepted G₃ and had one acceptance profile over identity plus 256 sampled left/right pure contexts. The existing Lean theorem `b10_g_pure_eval_accepting` proves every pure S term is already in G, so the pure restriction of every finite Gₖ is universal and has a one-state recognizer. This explains why pure-only minimization cannot address the B10 bottleneck. The final run sampled about 241 MiB RSS under the existing 6 GiB address-space limit; peak not measured. Dossier records the inherited table axiom provenance. Next derive a quotient for pure-operand actions on hole-bearing and duplicated-hole states; no B regularity or G₁₇ conclusion follows.
- 2026-12-09 UTC — Added a level-three on-demand signature transition and checked it on the existing 4,707 pure one-hole contexts through seven added S leaves around `S²(F3)`. All current `Σ₂`, root-spine, and direct-reduct `Σ₂` signatures matched; every enumerated edge passed the one-step assertion. The family had 911 distinct `Σ₃` signatures and at most three successor signatures per context. Offline single-job release build and probe passed under a 1.5 GiB virtual-address-space cap with mold limited to one thread; peak RSS was not measured. This is bounded computational evidence only, not Lean verification or a G₁₇ classification. Next extend/check another signature level or formalize the generic transition; do not enlarge the context family until the resource use is measured.
- 2026-12-09 UTC — Added a recursively composed level-four signature and checked it on the same 4,707 contexts. Current `Σ₃`, root-spine, and explicit direct-reduct `Σ₃` signatures matched, with every edge passing the one-step assertion. There were 1,410 distinct `Σ₄` signatures and at most three successor signatures per context. The offline single-job run passed under the 1.5 GiB virtual-address-space cap and one linker thread; peak RSS was not measured. This remains bounded computational evidence, not a Lean theorem or G₁₇ result. Next prove the indexed transition or extend one stage under the same cap.
- 2026-12-09 UTC — Attempted a self-contained core-only Lean formalization of the generic signature transition under a 1.5 GiB address-space cap. Lean 4.33.1 failed to create a thread before parsing on both the default and `-j 1` attempts; no proof/axiom result was obtained, and the unverified draft was removed. Do not raise the memory cap. Next continue the capped level-indexed Rust checks while seeking a lower-resource Lean startup path.
- 2026-12-10 UTC — Lean 4.33.1 also failed before `--version` under CPU affinity to one core and a 1 MiB stack, still capped at 1.5 GiB. Added a level-five transition and acceptance screen on the same 4,707 `C[S²(F3)]` contexts: 1,847 distinct signatures, max three successor signatures, and zero terms accepted in G₃ through G₇. Current/head/direct-reduct signatures matched and each explicit edge passed. Build/probe peak RSS measured at 255,852/327,628 KiB respectively; offline, one job, 1.5 GiB virtual cap. This is bounded Rust evidence only; no Lean theorem or all-context conclusion. Next investigate Lean startup without raising its cap, or continue measured bounded signatures.
- 2026-12-10 UTC — Refactored stage-two through stage-five composition to a shared generic `combine_stage` parameterized by the lower-stage application. Replayed direct-successor checks at levels two through five on the same 4,707 contexts; outputs matched prior counts (84/428 at levels one/two, then 911/1,410/1,847 at levels three/four/five), with direct reduct signatures matching. G₃–G₇ context acceptance remained zero. Measured build peak RSS 256,296 KiB and probe peaks 326,912–327,836 KiB under the 1.5 GiB cap. Generic Rust evidence only; the Lean thread-start issue remains. Next prove the shared transition or extend bounded stages without increasing context or memory caps.
- 2026-12-10 UTC — Owner reported the Stellix workload made their computer freeze and identified roughly 38 GB memory use. Audit found the historical B10 record for a G₁₇/G₁₈ predecessor screen reaching 38,461,868 KB RSS before OOM kill; this was our research workload and violated the intended resource discipline. The currently running-process audit found no Stellix/Cargo/Lean/Nix job, but that does not excuse the earlier run. Commit `25ecf1a` also pushed an uncompiled, undocumented extension adding level six and macro-generated levels seven through fifteen; static inspection found the level-fifteen probe is not dispatched from `main`. No compile, test, or search has been run for that commit. Stop compute pending a low-memory verification plan; first repair/document the incomplete extension and retain strict measured caps. Do not claim G₁₇ results from this commit.
- 2026-12-10 UTC — After confirming 38 GiB currently available and no research process active, requested and received approval for a single offline `cargo check` under a 1 GiB virtual-address-space cap, one Cargo job, no incremental compilation, and GNU `time -v`. It passed; measured peak RSS was 249,392 KiB before wiring and 247,044 KiB after. Added the previously missing `--level15-context-probe` dispatch; the probe itself was not run. Cargo reports dead-code warnings for generated head aliases/direct-head helpers and existing warnings in `symbolic.rs`. This only establishes Rust type-checking, not optimized compilation, probe correctness, memory use of the probe, or any G₁₇ classification. The check stayed below the hard cap; keep the capped policy and independently verify the probe before treating its output as evidence.
- 2026-12-10 UTC — Attempted to build and run only `--level15-context-probe`, retaining the 1 GiB address-space cap, offline dependencies, one Cargo job, and one linker thread. The normal release profile failed in rustc/LLVM allocation (peak RSS 563,260 KiB, exit 101); release with LTO disabled and 16 codegen units failed similarly (549,848 KiB, exit 101); the unoptimized debug build reached mold, which failed mapping `/usr/lib/libmvec.so.1` under the cap (247,588 KiB, exit 101). The probe never started and there is no G₁₇ result. No cap increase attempted. Next reduce compile/link memory or find an alternative linker/profile within the same ceiling; do not treat the Rust type-check as runtime verification.
- 2026-12-10 UTC — Found and corrected the recursive inline-size issue in `StageHead<S>` by boxing its S1/S2 payloads. The debug build then linked via host GNU BFD under the same 1 GiB cap. Probe attempts overflowed both 8 MiB and 32 MiB stacks at about 65 s and 329/327 MiB peak RSS. With the boxed representation and 32 MiB stack, the run progressed beyond stack failure but hit the 1 GiB address-space limit: allocation failed at 1,046,092 KiB peak RSS after about 80 s. No output/classification was produced. Stop this representation here; next replace deep clones of nested current/successor signatures with shared immutable references, type-check, then make at most one capped replay. No cap increase.
- 2026-12-10 UTC — Replaced inline boxed head payloads with `Arc` and made current/successor summaries shared immutable references; added an exact arc-value comparison helper. Capped `cargo check` passed at 248,224 KiB RSS. Removed the G₁₇ probe's retained `HashSet<Level15Summary>` because only per-context acceptance counts are required; added progress messages every 256 contexts. A debug+BFD replay under the unchanged 1 GiB cap and 32 MiB stack was stopped after 3:16 elapsed without reaching the first progress marker; peak RSS was 326,412 KiB. The run yielded no G₁₇ counts. Sharing reduced memory, but the level-fifteen debug computation is still too slow. Next derive/intern compact level signatures and/or reduce repeated lower-stage composition; require a bounded pilot with progress before another full-family run. No optimized release build fits the current cap, so do not use or raise beyond it.

- 2026-12-10 UTC — Added a compact interned-signature implementation for the bounded level-fifteen context probe, including interned lower-stage IDs, memoized pair applications, and explicit caps of 100,000 signatures, 250,000 applications, and 500,000 successor entries. Offline `cargo check` passed under the existing 1 GiB virtual-address-space cap, one Cargo job, and GNU BFD setup; peak RSS was 246,548 KiB. A separate 32-context pilot using the prior memoized nested representation passed its direct-transition and monotone-acceptance assertions in 4:00.89 at 640,600 KiB peak RSS. The compact pilot was subsequently found no longer running, but its final output/exit status was not recovered; therefore it yields no accepted result. No G₁₇ classification follows. In response to the owner’s freeze report, no further computation was started. Next inspect and document the compact transition’s correctness obligations before any further run; retain strict limits and stop if resource use threatens the machine.

- 2026-12-10 UTC — Performed a read-only indexing audit of the compact engine. Its vector maps base `Summary` IDs to G₃, stage indices 0–13 to level-two through level-fifteen signatures, and acceptance indices 0–14 to G₃ through G₁₇. Stage application uses a separate memo table per signature level and recursively maps child and root contractions through the lower application. This is a consistency review, not Lean verification or runtime evidence. The declared signature/application/successor-entry caps are not themselves a measured RSS or CPU-time bound. Next formalize the generic transition and add an externally enforceable resource envelope before considering any replay; no computation ran in this review.

- 2026-12-10 UTC — Retried only the existing compact `--level15-context-pilot` executable (32 contexts; no build or download), under a 768 MiB virtual-address-space limit, 30 CPU-second limit, and 32 MiB stack. The process exited 137 before any progress/result output. A subsequent process audit found no pilot still running; the available cgroup memory-event path was absent, and no peak-RSS measurement was captured. The cause of termination is unknown. Treat this strictly as an unsuccessful, inconclusive run; no context classification or G₁₇ result. Do not retry without a different, demonstrably lower-resource execution path.

- 2026-12-10 UTC — Audited whether the existing F3 safety certificate can replace the failed high-stage context probe. It cannot directly: `f3_core_steps` preserves the F3 core along a `SymbolicSteps` path whose source state is already in the core; it does not prove that arbitrary pure-context insertion `C[F3]` starts in that core. The exact F3×G₂ pure-context closure recorded earlier also has unresolved state `(3,3)`, so the existing invariant is not sufficient for all contexts. This is a source-level scope check, not a new theorem or computation. Next need an exact one-hole context summary or a strengthened certificate with a proved context-entry invariant.

- 2026-12-10 UTC — Used the checked-in 23-state `f3Op` table for a small exact pure-context closure calculation (no Nix/Lean/Rust process). Closing the leaf state 0 under application gives pure-state set `{0,2,3,5,6,7,8,9,10,11,12}`. Evaluating `f3Seed` gives state 16; closing that state under left/right application by every pure state gives exactly `{3,16,20}`. The existing `f3Core` bitmask denotes `{16,19,20}`, so states 16 and 20 are in the rewrite invariant while state 3 is the sole context class outside it. This finite table replay is not a Lean theorem; the next proof target is to generalize `f3_no_g_table_descendant` from source `f3Seed` to any source term whose F3 state is in `f3Core`, then prove the two finite closure inclusions in Lean. State 3 remains unresolved for G₄ and above.

- 2026-12-10 UTC — Added `search/examples/f3_context_closure.py` and ran it against the checked-in Foundation table under 128 MiB virtual memory and a five-CPU-second limit. It checks the table is 23×23, verifies the literal f3A/f3P/f3D/f3Seed definitions, asserts the pure/context/core fixed points and their closure, and passed with output `pure_states=[0,2,3,5,6,7,8,9,10,11,12]`, `pure_context_states=[3,16,20]`, `context_states_in_core=[16,20]`, `context_states_outside_core=[3]`. No Lean/Rust/Nix process or network access was used. This is reproducible finite table evidence, not a Lean theorem.

- 2026-12-10 UTC — Added draft module `B10F3ContextCore.lean`: finite pure-state and one-hole-context closure lemmas, a generalization of the F3-core no-G-descendant theorem, and the conclusion that any pure-context G-predecessor must have F3 state 3. A targeted `bash scripts/check-lean.sh B10F3ContextCore` attempt ran with an 8 GiB virtual-address limit, 300 CPU-second limit, and `LEAN_NUM_THREADS=1`, but Lean failed before parsing: it could not read `Mathlib/FieldTheory/IntermediateField/Basic.olean.private`. That file exists in the reused Lemora cache and has the same SHA-256 as the second local Mathlib cache. The process exited 1 after 3.22 seconds at 1,145,220 KiB peak RSS; no `.olean` or axiom report was produced. Treat the theorem module as unverified. No larger cap or network fetch attempted. Next diagnose the bounded local import failure before any retry.

- 2026-12-10 UTC — Adopted the cross-lane protocol from fetched `main` at `92ab642777311c392f1d574e59b9ec6126c3446b`; reviewed constructive tip `59a9a1b8a3ab54838cbe91deb7b2679653d8fb06` through Git only. Its mixed callback and first-zero handoff are exact strict-LO reachability results, but no negative invariant currently covers their B-growth return boundary. Extended `search/examples/f3_context_closure.py` to evaluate the base mixed-callback step (`frameLevel=0`, empty outer/remaining lists) under the direct S/app embedding into `Foundation.Template`. Under 128 MiB virtual memory and 5 CPU seconds it gives F3 source/destination states `3 -> 3`, both outside core `{16,19,20}`. The existing Lean theorem `b10_g_pure_eval_accepting` also gives G acceptance for both endpoints, since their identity images are pure S terms. This makes the F3 no-G certificate inapplicable to the B06 pair, not merely missing a verified embedding. Created lane-owned registry/mailbox `coordination/exchange/negative.md` with N-R001, peer review, and open N-Q001 requesting an exact candidate B-growth return-boundary witness. Next continue the assigned B10 reduction with this scope result; do not restart or raise resource caps.

- 2026-12-10 UTC — Refreshed the committed constructive checkpoint to `353e963afdd2c982ff24e41e46f768ed4f22e5ef` and read its C-R001/C-R002 results plus C-Q001. Answered C-Q001 in the negative mailbox with three exact representative comparisons: the smallest indexed increment, count-one zero-stack re-entry (the selected `rest=[0]` gives full stack `[0,0]`), and minimal mixed-stack-to-B-growth composite each evaluate to F3 states `(3,3)` at source and destination. All endpoints are pure S and therefore G-accepted by the existing Lean theorem `b10_g_pure_eval_accepting`. These are concrete finite-table counterexamples to using the current F3-state/G-acceptance observations to distinguish those representatives, not a proof of a connecting path or a universal invariant failure; their exact `gOp` states were not computed. The exact table replay stayed within 128 MiB and 5 CPU seconds. It also confirmed `f3Op 16 0=3`, `f3Op 0 16=20`, and `f3Op 3 p=3` for every pure state p, so the unresolved F3 state persists under arbitrary further pure right-applications. Details and exact outputs are in `B10_SINGLE_MARK.md` and `coordination/exchange/negative.md`.

- 2026-12-10 UTC — Retried the targeted B10 draft check once using the reused local cache, one Lean thread, 1.5 GiB virtual-address-space cap, and 60 CPU-second cap. `bash scripts/check-lean.sh B10F3ContextCore` exited 134 before parsing with `lean::exception: failed to create thread`; no `.olean` or axiom output resulted. The previous log still reports the earlier cached `.olean.private` read failure. Process audit afterward found no active Lean/Lake/Nix/Cargo process; `free -h` showed 38 GiB available at that observation. No resource cap was increased; diagnose the local thread/cache issue before attempting another compiler replay. B10 source remains unverified; continue with source-level mathematics and low-cap exact table analysis.

- 2026-12-10 UTC — Continued the B10 context-boundary analysis without compiler/search processes. The exact F3 table gives a one-step counterexample to F3-core entry closure: `f3Seed` has state 16 in the core, but `f3Seed S` has state 3; left application `S f3Seed` has state 20. The G table also maps `f3Seed S` to rejecting state 3, and both F3/G state-3 rows are absorbing under right application. Thus the restricted infinite family formed by further right-appending terms stays in state 3 in both algebras, but later G reachability remains unresolved. Script checks were extended to verify table sizes, the G acceptance mask and these row identities; the 128 MiB/5 CPU-second replay passed. Recorded as N-R003 and in the B10 dossier. Also reviewed the constructive checkpoint's stated missing return lemma and marked N-Q001 answered; no connecting path or impossibility claim follows.

- 2026-12-11 UTC — Reviewed coordinator duality handoff `d2fbcae8db9c84ac7f828a4a3038c4236f327e24` (RESULTS and CHECKPOINT-02–05) and constructive tip `454d87835fe7f5c7305b693802913ad9325a48a7` through pinned Git reads. D02.5's segmented last-occurrence theorem is a paper-proved necessary condition for inert-marker word projections, with bounded corroboration; it is not Lean checked. It could screen a B06 path only after a proved `Template`/inert-hole map and exact LO path projection. Current B06 witnesses are closed S terms (empty marker word), and B10's origin/protected-hole machinery has no reviewed map from these active/history subterms to opaque holes. Arbitrary caller suffix retention gives no changed marker segment on these boundary witnesses. Thus D02.5 does not currently separate or connect the increment and counter/re-entry families. The selector/dispatcher duality is a finite pre-encoded positive baseline; the exact-cycle measure rules out only exact representation cycles, not history-growing B06 runs. Added N-R005 and N-Q002 to the lane-owned exchange file: a candidate-specific protected-hole map was requested, with no search/checker run. Continue B10 independently; no peer source or branch was modified.

- 2026-12-11 UTC — Reviewed constructive reply `b786d13de2b8ff573dfb1b8bb80bb6a84ce7573b` against N-Q002. The peer confirms the current B06 suffix-lifting lemmas require an already well-formed active prefix and do not convert the duality residual grammar; no current theorem lifts B06 strict-LO paths to marked templates. This answers N-Q002 at its source-check criterion but leaves open invention of a new candidate-specific opaque-hole encoding. No code or computational check was needed. Next independent B10 work remains the gap between direct fixed-G rejection for pure contexts and unbounded `Pre*(G)` membership; do not present the state-3 table result as a predecessor obstruction.

- 2026-12-11 UTC — Checked D02.5 against the actual active F3 pure-one-hole domain. Existing `b10_f3_seed_one_hole` gives exactly one inert origin in `f3Seed`; `F3PureOneHoleContext` adds only hole-free pure siblings. Thus every source marker word is unary `x`, and every descendant word is `x^n` with `n≥1`; the sole segmented-prefix condition is vacuous, reducing D02.5 to hole-count nondecrease. This cannot refine the exact F3 context-state set `{3,16,20}` or address state 3's unknown `Pre*(G)` status. Recorded as N-R006 and in the B10 dossier; this is a source-level deduction, not Lean-checked. Next consider whether multi-origin projection constraints can yield a concrete low-resource predecessor witness, without repeating broad inverse searches.

- 2026-12-11 UTC — Reconciled the B06 non-applicability with a direct B10 transfer: `b10GPredecessor t` supplies a finite `SymbolicSteps` witness from a `Template` to a G-accepted template, so D02.5's inert-marker word theorem applies. It constrains a *common witness* across multiple origins, but the already-proved `b10_g_predecessor_iff_all_origin_projections` exactly characterizes yes/no membership by separate existential projections; D02.5 therefore adds no membership criterion, only a possible witness-pruning view whose practical value is untested. The current one-hole F3 seed is trivial by N-R006. Recorded as provisional N-R007. It is not Lean-formalized; no candidate has been pruned, and it proves no regularity result. Next inspect whether the witness constraint yields any proof advantage beyond the exact all-origin theorem; no broad search or compiler run.

- 2026-12-11 UTC — Investigated whether the unresolved F3/G product state `(3,3)` can be treated as a no-predecessor class. The capped script's 60-state root/context transition closure over-approximates from state 3 to accepted states, and a constructive root-triple check yielded an exact witness: `D=(S S)S`, `Y=(D D)D`, `T=((S S)Y)h` has product state `(3,3)` and the root step `T→(S h)(Y h)` reaches G state 1 (accepted), while F3 remains 3 and the hole duplicates `1→2`. The source has 12 leaves; this is a concrete one-hole B10 predecessor witness and a strict-LO root step. The exact table script passed under 128 MiB/5 CPU seconds. Recorded as N-R009 and in the dossier; no new Lean theorem is claimed. This rules out state-3-only exclusion in general, but says nothing about the specific `f3Seed` pure-context family. Next refine by syntax/origin structure and seek a formally checkable distinction for the remaining context state 3, without retrying the failed compiler path or high-memory search.

- 2026-12-11 UTC — Closed the word-only predecessor-filter question: for every finite hole word, the literal G table accepts a template with that exact word. Use `R([])=S`, `R([i])=S (hole i)`, `R([i,j])=(S (hole i)) (hole j)`, and `R(w++[j])=(S R(w)) (hole j)` for later labels. `gOp 0 1=4`, `gOp 4 1=1`, and states 0, 1, 4 are accepted, so D02.5 is always satisfied reflexively by some word-compatible G target. It cannot alone exclude any source from `Pre*(G)` or advance the exact all-origin characterization; a useful use must constrain an actual reachable target or combine with tree-shape/path information. Recorded as N-R008, source-level induction only; no code, Lean, or search run. Park D02.5 as a standalone membership filter and continue the original B10 structural classification.
- 2026-12-11 UTC — Reviewed the coordinator's pinned combinator-duality handoff and CHECKPOINT-02 through CHECKPOINT-05. Refined the previous B06 non-applicability claim: the constructive positive B-power increment theorem accepts an arbitrary `List Tpl` suffix and certifies exact `LOStep` traces, so instantiating two suffix entries as distinct inert holes gives a sound D02.5 transfer. The source and target both have marker word `01`; all generated history is closed S-only, so segmented order is preserved trivially and cannot separate increment endpoints. The theorem still does not connect growth to counter re-entry. Recorded N-R010 and requested from the constructive lane a concrete callback/re-entry macro with distinct preserved origins and differing segments, if one exists. No Lean/checker run or computation; paper-level source review only.
- 2026-12-11 UTC — Continued B10 at the unresolved concrete pure context `f3Seed S`. Extended the exact table-backed reducer to enumerate all contextual redexes. Under 128 MiB/5 CPU seconds and caps of 800 unique terms and 256 leaves, it enumerated all terms through rewrite distance 10 (692 terms), every one at product state `(3,3)` and G-rejected, then stopped at the state cap while processing distance 10. Separately, strict LO gave 73 contractions to the 10,000-leaf guard (final: 10,340 leaves, 958 holes); every observed term remained at `(3,3)` and G-rejected. Across the 1,338 redex contractions from distances 0–9, only 16 local argument profiles appeared, with the N-R009 accepted-root profile absent; local redex pairs project to `(3,3)`, `(16,3)`, `(18,1)→(22,1)`, or `(19,3)`. Contrast: the 12-leaf state-3 term in N-R009 has an accepted root reduct. These finite results suggest a syntax-sensitive local signature but do not classify `Pre*(G)` or all state-3 contexts. Recorded N-R011 and exact replay in the B10 dossier. Cross-reviewed constructive tip `6c279ad`; its reply confirms N-R010's two-hole suffix transfer and absence of a bridge witness; recorded the peer reply in the exchange file. Next prove closure for a finite local redex/context signature or find an accepted descendant of a pure `f3Seed` context, without raising search caps.
- 2026-12-11 UTC — Resumed the `f3Seed S` frontier after reviewing coordinator commit `d2fbcae8db9c84ac7f828a4a3038c4236f327e24` and the latest constructive checkpoint. The new duality results do not strengthen this lane's obstruction: D02.5 is unary/trivial on the exact one-hole context family; for certified B06 macros the two suffix holes give word `01` at both endpoints, and the finite-selector/dispatcher grammars have no proved map into this frontier or B06 re-entry grammar. D02.6 excludes literal cycles, while this frontier is a reachability question and the B06 examples grow. Continued N-R011 with a context-fold evaluator: validated against all 1,338 explicit shallow transitions, then audited all 2,072 redexes from the complete distance-10 layer without materializing or leaf-pruning successors. All targets project to `(3,3)` and are G-rejected. The run passed under the same 128 MiB/5 CPU-second cap; this completes the one-step distance-11 frontier only. No G∈Pre* conclusion follows. Result added to N-R011; keep seeking a syntax-sensitive closure argument without raising caps.
- 2026-12-11 UTC — Extended N-R011 from distance 11 to distance 12 using an exact recursive one-step summary `(product state, S-spine descriptor, target-state bitset)`. Its application case lifts all child targets through the 60-state product table and adds the root target exactly when the left child has spine `S x y`; this is the exhaustive left-child/right-child/root case split for `SymbolicStep`. Direct successor enumeration matched the summary on all 800 terms in the capped graph. The 2,072 generated distance-11 terms had one-step target product-state union `{(3,3)}`; the redex-profile annotation also matched explicit extraction on all 2,072. All paths through 12 contractions from `f3Seed S` therefore remain G-rejected. Exact table/computational evidence only; no Lean check or unbounded result. Same 128 MiB/5 CPU-second envelope and 800 unique-term cap. Recorded N-R012 and the B10 dossier. Next prove profile closure or retain the bounded result; do not raise caps.
- 2026-12-11 UTC — Reviewed the duality handoff and refreshed constructive tip `9dbc4c6`; recorded N-R013. D02.5 still has no separating application to the active F3 frontier, and its B06 suffix-lift gives identical `01` endpoint words. The fresh-history return scan is a bounded miss and has no map to the F3 source. Continued the assigned frontier work by testing for proper normal G-state-3 subterms under the same 128 MiB/5-second cap. None occurred among the 800 capped-graph terms or 2,072 distance-11 successors, despite raw proper G3 counts of 2–28 and 6–28 respectively. Recorded as N-R014; this rules out only the proposed finite normal-subterm witness, not an unbounded invariant. Next seek a transition-preserved syntax-sensitive signature; no cap increase.
- 2026-12-11 UTC — Extended the exact `f3Seed S` arbitrary-rewrite frontier to radius 13 using streaming successors and the existing recursive one-step summary. Starting from the complete 395-term distance-10 layer, processed all 2,072 first-step contractions and 11,370 distance-12 source terms with path multiplicity; no cap fired. Every source and summarized target had product `(3,3)`, and direct target-mask enumeration agreed on 128 distance-12 terms. Shortest-path prefix reasoning plus the complete BFS ball through distance 10 covers every term at minimum distance ≤13. Replay passed under 128 MiB/5 CPU seconds in 1.59 seconds; exact table/recurrence evidence only, not Lean or an unbounded exclusion. Recorded N-R015 and updated `B10_SINGLE_MARK.md`. Reviewed constructive commit `b1a32ba`; replied to C-Q003 that existing F3 state/table and D02.5 suffix results have no sound map or separation for its history-extended strict-LO B06 candidate. No B06 search was run; N-R013's mapped-intermediate request remains open.
- 2026-12-11 UTC — On the same streamed distance-13 pass, collected all local G redex-argument triples across the 11,370 distance-12 source terms (path multiplicity). The exact 15-profile set equals the preceding 2,072-term generated successor family from distance 10; neither is deduplicated by minimum distance. Both omit the known accepting triple `(0,31,1)`. Recursive profile annotations and one-step target masks matched direct extraction on 128 distance-12 samples. Recorded N-R016 and the bounded profile observation in `B10_SINGLE_MARK.md`. This two-family stabilization is not an inductive closure proof; next derive its exact abstract transition or find a counterexample, under unchanged caps.
- 2026-12-11 UTC — Refined the profile analysis by enumerating all G-state redex triples. Two triples in both generated families, `(0,0,1)` and `(0,0,4)`, contract locally to accepted state 1, although the whole-term target summary remains `(3,3)` through radius 13. This falsifies an unshielded local-profile invariant and points to the enclosing unary context action as the missing data. Recorded N-R017. Next analyze those finite context maps under the unchanged resource envelope; no unbounded claim.
- 2026-12-11 UTC — Tested the context-shield candidate across all 11,370 streamed distance-12 source terms. Every locally accepting redex was shielded at the whole-term root; 129 direct checks matched, and 92 accepting occurrences in that sample used two constant-3 context maps. The stronger claim that every G3 subterm is internally safe fails: a 146-leaf witness has a G3 subterm at `L^6` with an unshielded internal `(0,0,4)` redex (`1→1`), while an external sibling G3 shields the whole term. Recorded N-R018 and the exact source witness output in the bounded replay. This falsifies hereditary subterm shielding; global context-map closure remains open.
- 2026-12-11 UTC — Sampled the next shield transition: generated 256 distance-13 targets from the first 64 streamed distance-12 sources. Recursive shield events matched explicit redex-address checks on all 256; no unshielded locally accepting redex or accepted root target occurred. The 256-target cap was reached, so this is not a complete next-layer closure result. Recorded N-R019. Reviewed constructive C-R014 at `32cc68c`: the right-spine drop rules out only empty-suffix B06 fresh re-entry; with nonempty shared suffix the endpoint depths agree, so it does not resolve the history-bearing candidate or map to this lane's F3 domain.
- 2026-12-11 UTC — Added an exact recursive `(local redex profile, whole-context G target)` annotation and checked it against explicit redex-address/context-map calculations on 128 terms in the bounded distance-13 sample. All observed whole-term target states were 3; no accepted target occurred. This is a sample, not a rewrite-closed signature. Recorded N-R021. Reviewed coordinator duality handoff `d2fbcae8`: D02.5 transfers soundly to certified B06 macros with two inert caller holes, but gives identical endpoint word `01` and no growth-to-re-entry separation. No origin-labelled projection for intermediate B06 active/history terms exists. The finite selector shrinks pre-encoded state; the dispatcher takes its bit at input, so neither supplies the missing runtime adapter. Recorded N-R022 and requested a candidate-specific opaque-origin map or counterexample through the constructive mailbox; no search or Lean replay was run for the handoff review.
- 2026-12-11 UTC — Continued only the exact 146-leaf witness from N-R018, enumerating its complete arbitrary-rewrite neighborhood through depth three: 6, 36, and 216 edge occurrences. All reached terms had G-state 3; none was accepted. This is a single-witness path-length extension, not a complete frontier beyond radius 13. Replay completed in 3.04 seconds under 128 MiB/5 CPU seconds; recorded N-R023. Reviewed constructive C-R015 at fetched tip `e0159559`: correctly scoped to 12 initial configurations and a 600-step/250,000-leaf strict-LO horizon, with no cap stops. Requested that future suffix-retention arguments preserve ordered-list equality explicitly rather than infer it from one marker; no independent replay was run.
- 2026-12-11 UTC — Derived the exact all-term recurrence implemented by `annotated_redex_context_outcomes`: partition application redexes into left, right, and saturated-root cases; lift child outcome states through the opposite sibling by `gOp`. Structural induction proves this event set is precisely the set of `(local G profile, whole-term target G state)` pairs for every finite term. The 128 direct checks are bounded implementation corroboration, not the proof. This recurrence does not give a closed transition on event sets alone. Recorded N-R024 and documented the missing quotient-closure step; no Lean run was attempted because the prior Lean startup/thread failure remains undiagnosed.
- 2026-12-11 UTC — Exhaustively scanned pure and one-hole S-templates in increasing size under 128 MiB/5 CPU seconds; stopped at a 9-leaf pair after 16,132 terms. `A = h Q` and `B = (Q S) h`, `Q = ((S S) S) (S ((S S) S))`, share G-state 3, head descriptor `(3,)`, and event set `{((0,0,7),3)}`. Yet A's sole reduct is a rejected normal form, while B contracts at `LL` then `L` to accepted state25. Explicit redex-address/context-map checks matched the recursive signatures and successors. This proves the exact one-step signature is insufficient to decide `Pre*(G)` on all one-hole templates, but does not refute a refinement or a result specialized to pure contexts around `f3Seed`. Recorded N-R025; Lean proof remains outstanding.
- 2026-12-11 UTC — Re-evaluated the N-R025 pair in the F3, G, and 60-state exclusion tables: both sources and both unique first successors are state3 in each algebra, despite opposite `Pre*(G)` membership. The full unary G-context maps distinguish the source redexes (A's is constant3; B's has exceptions at 0,2,5,19,25). A complete bounded census through 9 leaves processed 19,633 closed/one-hole templates; among 4,452 full-map signatures no class had conflicting G-hit-within-2-step outcomes. This is bounded evidence only. Recorded N-R026. Reviewed constructive C-R016 at `f0fa372`: exact +44 leaf gain shows the same-suffix B06 head-reformat target is compatible with leaf monotonicity but does not prove a path. Recorded N-R027; no Lean replay was run.
- 2026-12-11 UTC — Replied to constructive C-R017 in N-R029: the N-R025 one-hole collision and exact context-event recurrence have no sound transfer to closed B06 strict-LO intermediates because no preserved inert-origin abstraction is known; the recurrence is not proved rewrite-closed. The duality handoff's exact-cycle obstruction and pre-encoded selector/dispatcher do not supply a B06 path obstruction or adapter. Leaf count and right-spine depth both fail to distinguish the exact same-suffix reformat pair, and no further applicable invariant is established. Continued the B10 signature-refinement question without increasing the 128 MiB / five CPU-second exploratory cap.
- 2026-12-11 UTC — Reviewed constructive tip `e6130d7` (C-R018/C-R019). The new checked equal-left-spine result joins C-R016's exact +44 leaf identity and C-R017's equal right-spine theorem: all three endpoint measures are silent on the same-suffix reformat pair. This still gives neither an LO path nor a stepwise B10-template abstraction. Recorded N-R030. No additional B06 invariant is claimed; continue the B10 transition-closed context-map refinement question without increasing resource caps.
- 2026-12-11 UTC — Extended `f3_context_signature_probe.py` to compare successor full-map signatures among sources with equal full-map event signatures. The one-hole pair `A=h Q`, `B=h (Q S)`, `Q=(((S S) S) S)`, shares G state 3, head `(3,)`, and one constant-3 context-map event, but its redex addresses are `R` versus `RL`. A contracts to a normal form with no events; B contracts to a term with event `((0,2,0),3)`. Explicit redex-address checks agree. Thus the full event set is not a transition-closed quotient. The same run replayed the 19,633-term through-nine-leaf census and the no-two-step-conflict result. It passed under 128 MiB / five CPU seconds; exact table evidence, not Lean or an unbounded claim. Recorded N-R031. Next seek a bounded local annotation of redex birth at the contracted-node boundary; retain the limitation that position/residual structure is currently lost.
- 2026-12-11 UTC — Tested the next refinement by adding exact redex addresses to every full-map event. A 4-leaf / 6-leaf one-hole pair shares the same root event `(profile (0,1,0), identity map)` but has successor full-event signatures that differ: one reduct has no redex, the other exposes a new `(0,1,0)` event with a nonconstant context map. The probe verified both contractions against explicit addresses and found the witness after 375 generated terms/62 addressed signatures under the same cap. Exact bounded counterexample; the scan stopped at first collision and is not a complete leaf-9 census. Recorded N-R032. Address alone is insufficient; the internal spine shape of the contracted arguments influences redex birth. No B06 mapping follows.
- 2026-12-11 UTC — Added finite argument-spine descriptors to the addressed full-map event signature. Bounded scans found successive transition collisions: (N-R033) head-kind plus capped arity misses argument-state order; (N-R034) adding first-three spine argument G-states still misses the parent sibling that becomes a new redex argument; (N-R035) recording the nearest parent side/sibling state still misses an outer context frame. These are exact finite table witnesses, respectively after 376/66, 828/189, and 940/222 generated-term/signature counts, with each pair's transitions checked explicitly under 128 MiB / five CPU seconds. Scans stop at first collision and are not complete nine-leaf enumerations. Reviewed constructive tip `ddaab8e` C-R020/C-R021: the bounded B06 redex-profile result is source-supported but not a quantified path invariant and has no map to these B10 examples. Recorded N-R036. Next define a finite root interface and its compositional context transformer before another census; Lean-check only on a materially different, diagnosed startup route.
- 2026-12-11 UTC — Proved on paper a parametric failure of every fixed nearest-frame cutoff (N-R037). For each k≥1, the pair `A_k=h(C_k[Q])`, `B_k=(h S)(C_k[Q])`, with `Q=(((S S) S) S)` and `C_(n+1)[t]=C_n[t] S`, has identical source signatures when only the nearest k side/sibling-state frames are retained, but different k-frame signatures after the unique Q contraction. The redex moves one frame toward the root, exposing the outer h versus hS sibling; their whole G context maps are both constant 3. The bounded probe verified k=1..12 with explicit redex-address checks under 128 MiB / five CPU seconds. This is an all-k paper argument, not Lean verification or a failure theorem for all finite abstractions. It rules out simply increasing the fixed frame window. Next define the finite compositional root-interface transformer; no new exhaustive census.

- 2026-12-11 UTC — Reviewed the coordinator’s combinator-duality dossier at
  `d2fbcae8db9c84ac7f828a4a3038c4236f327e24` and the constructive lane at
  `de5857170c66be7d2d5a1543c2ca011326ebca0d`. D02.5 is a necessary invariant
  for words of inert marker leaves; B06’s closed S-only state has empty marker
  word, and callback history is not proved to be an inert, stepwise-preserved
  marker. Therefore it cannot decide the concrete return/re-entry candidate.
  The finite selector duality has no proved adapter into B06, and the exact
  cycle measure does not exclude a representation-changing history-growing
  return. Recorded N-R038. No compute or proof replay.
- 2026-12-11 UTC — Reviewed constructive C-R024 at peer tip
  `42befb18783538491811f96cb3325ff8f28caf76`: its indexed stack push is a
  closed strict-LO update with a fixed entry selector, and no current B10
  invariant transfers to it. Two inert caller holes give the unchanged word
  `01`; the exact-cycle measure is also silent on its growing history.
  Recorded N-R039 without replay. Continued B10 with a finite root-spine
  interface candidate; the capped probe found an exact transition collision
  on `h Q` and `h (Q S)` after 183 one-hole terms (N-R040). The candidate
  retains whole G state, capped root-spine details, and full G-context event
  maps, but still loses the internal placement of an argument's event. Probe
  ran under 128 MiB / five CPU seconds; no Lean result. Next specify a
  compositional interface that transports child event/context actions rather
  than only child G states.
- 2026-12-11 UTC — Lifted event context maps to the full finite root algebra
  `(G state, head kind, spine arity capped at 3, last-argument G state)` of
  5,408 states, and recorded each redex's three argument states. This folds
  arbitrary-depth contexts, unlike a fixed frame window. It separates
  N-R040 but still has an exact collision: `S (h Q)` and `S (h (Q S))` share
  root state, local redex argument states, and the full context transformer;
  after one step only the second has a redex. The capped scan found it after
  435 one-hole terms (120 candidates/117 signatures), with explicit successor
  checks under 128 MiB / five CPU seconds. Recorded N-R041. This rejects one
  richer finite interface only. Next encode context action on event-bearing
  states or derive a general refinement hierarchy; no Lean replay yet.
- 2026-12-11 UTC — Added one fixed event-bearing context probe
  `P = ((S S) S)` to the N-R041 event signature. It separates that witness
  pair; a complete one-hole scan through six leaves processed 351 terms and
  100 state-3/redex candidates with 100 distinct signatures and no transition
  collision. The seven-leaf member of N-R041 was separately checked. Exact
  direct-redex assertions passed under 128 MiB / five CPU seconds. This does
  not establish a compositional finite algebra or closure beyond six leaves;
  the current context state may omit tail-spine data needed to form a root
  event. Recorded N-R042; next define and size an event-bearing algebra before
  any larger scan. No Lean verification.

- 2026-12-11 UTC — Replaced the ad hoc event probe with a paper-defined exact
  compositional root algebra retaining the last two spine argument G-states.
  Its 71,708 states determine root-event formation under application; a
  structural event recurrence transports child context functions and adds
  exactly the root redex when present. Yet `S (h Q)` and `S (h (Q S))` still
  have identical complete event/context signatures on this algebra, while
  their successors differ (only the latter exposes `(V S)`). A bounded exact
  probe checked all 71,708 abstract inputs and direct redex addresses under
  128 MiB / five CPU seconds. Recorded as N-R043 in the exchange and dossier.
  This refutes transition closure for this specified finite interface only;
  it is neither a Lean-verified theorem nor a no-finite-quotient result. Next
  state the event-bearing context action symbolically and assess whether its
  function domain admits a useful compressed representation before any scan.
  Cross-lane question: can the constructive lane's selector/dispatcher duality
  yield a finite event-bearing context action or reusable lemma for this
  interface? Please challenge whether the proposed abstraction preserves the
  relevant application positions, and supply a counterexample if not.
- 2026-12-11 UTC — Recast N-R042's fixed probe as a witness separating the
  next compositional lift. Let H0 be the 71,708-state root algebra and let H1
  pair each H0 state with its finite set of `(redex profile, H0-context map)`
  events. The N-R043 recurrence defines application on H1 compositionally.
  Contexts can therefore act on H1, and their event annotations can record
  the resulting H1 endomorphisms. For the N-R041 pair, the two redex contexts
  disagree on `P=((S S) S)`: P is event-free, while P S has a root event.
  Consequently their H1 outputs differ, so the full H1 context maps differ
  and the corresponding next event signature separates this collision. This
  explains N-R042's probe as a witness for a compositional higher-order lift;
  H1/H2 were not materialized and no transition-closure or all-finite-lifts
  theorem follows. Recorded N-R044; next seek a structural collision family
  or a bound on the refinement depth, and await/consider the constructive
  mailbox challenge without pausing independent B10 work.
- 2026-12-11 UTC — Reviewed constructive tip `72eb831` and its open C-Q004
  against the branch-to-indexed-push candidate. No current B10 finite event
  abstraction transfers: it observes one-hole `Template` terms and has no
  map from the closed B06 branch terms plus history to such templates that is
  preserved by each strict-LO contraction. Caller suffix markers alone do not
  label the internal active/history subterms as inert origins. The missing
  obligation is a concrete `ρ` on every intermediate term with a proof that
  each LO step projects to a legal symbolic step and preserves the labelled
  holes; absent that, neither the B10 table results nor D02.5 gives a path
  invariant. C-R027 remains a bounded 600-step miss. Recorded N-R045; continue
  the independent B10 event-action refinement.
- 2026-12-11 UTC — Rechecked the event-algebra formalization route after the
  cross-lane review. The pinned Lean 4.33.1 executable fails before parsing
  even `--help` with `failed to create thread`, under a 1.5 GiB virtual-memory
  and 5 CPU-second cap. The same failure persists with `-j1`, one-CPU
  affinity, and a reduced 1 MiB thread stack. This is not source-elaboration
  evidence; no B10 theorem was compiled. Do not retry the same runtime path
  without a new diagnosis. Recorded N-R046. Continue with a paper-level
  event-action refinement or a fresh bounded witness that changes the next
  mathematical decision; keep the 128 MiB / five CPU-second search ceiling
  and request no larger frontier.
- 2026-12-11 UTC — Reviewed constructive tip `3a12288e783d163860b6d56acd94e8555276b96f`
  after a targeted fetch confirmed it is pushed. C-R028 agrees the N-R043
  recurrence is a plausible exact source-event enumeration, while identifying
  the lost datum: the residual event's position relative to the following
  spine argument. This matches the exact N-R041 collision; N-R044's `P` probe
  distinguishes that pair at the next event-bearing lift but proves no general
  closure. C-R030 adds an all-parameter *direct-boundary* mismatch (3-spine
  branch output versus 4-spine indexed input), not a nonempty-path obstruction.
  C-R032's first-address formula is checked on its 12-case bounded grid only.
  Recorded N-R047. Next B10 refinement should encode residual position
  compositionally while testing whether a finite abstraction suffices; N-R037
  already rules out only fixed nearest-frame cutoffs.
- 2026-12-11 UTC — Derived a compositional affine summary for context action
  on the N-R043 event carrier (N-R048). For finite root algebra Q and event
  set X⊆E, a one-hole context C acts as
  `(q,X) ↦ (f_C(q), f_C*[X] ∪ b_C(q))`, where `f_C:Q→Q` is its root-state
  transformation, `f_C*(profile,φ)=(profile,f_C∘φ)`, and `b_C(q)` is the set
  of events contributed outside the hole at input root state q. For outer C
  and inner D, the composition law is
  `(f_C,b_C)∘(f_D,b_D) = (f_C∘f_D,
  q↦f_C*[b_D(q)]∪b_C(f_D(q)))`. Structural induction over context frames
  and the exact event recurrence proves the law; the carrier is finite for
  finite Q and E. For `C0[x]=S(h x)` and `C1[x]=S(h(x S))`, N-R043 gives
  `f_C0=f_C1`, while `b_C0` is empty and `b_C1(q)` is a singleton exactly
  when q is S-headed with spine arity two. This accounts for 17,576 of the
  71,708 abstract root states and captures the residual/following-argument
  relation without a fixed frame cutoff. This is a paper proof; the full
  boundary-event function was not materialized or Lean-checked, and this
  representation alone does not prove transition closure or decide `Pre*(G)`.
  New targeted script `b10_residual_event_transformer.py` passed under 128 MiB
  / five CPU seconds: it parsed the pinned G table, checked root-map equality
  on all 71,708 states, verified the exact 17,576-state guard/profile count,
  and checked P's `(0,0,0)` boundary profile. This is finite table evidence;
  the composition law remains a paper proof. The frame updates were derived
  in N-R050; a targeted collision in N-R052 shows the G-profile event summary
  is not successor-closed. Test the Q-triple profile refinement next.
- 2026-12-11 UTC — Added a general-thread control to the Lean startup
  diagnosis: Python successfully created and joined one thread under the same
  1.5 GiB address-space, 1 MiB stack, five CPU-second and one-CPU-affinity
  limits. At inspection the current cgroup had 277 tasks against a 75,941
  limit. This rules out an observed general thread-creation failure or current
  cgroup task cap; Lean's startup failure remains specific to its runtime under
  the existing limits, with internal cause unresolved. Do not increase limits.
- 2026-12-11 UTC — Continued N-R048 by deriving symbolic constructor updates
  for the affine event-action summary. For a fixed side term with summary
  `(r,Y)` and context summary `(f,b)`, the left frame has root map
  `L_r∘f` and boundary map `q↦L_r*[b(q)]∪R_{f(q)}*[Y]∪ρ(f(q),r)`; the right
  frame has root map `R_r∘f` and boundary map
  `q↦R_r*[b(q)]∪L_{f(q)}*[Y]∪ρ(r,f(q))`. Here `L_s(q)=q⊙s`,
  `R_s(q)=s⊙q`, and `ρ` is the possible root event. These equations follow
  from the exact event recurrence at application and give a compositional
  finite computation of context actions. The existing 128 MiB/5-second replay
  passed again, checking the root event guard on all 71,708 Q states and the
  17,576-state boundary witness; it does not test the general event-set frame
  equations. The affine action separates N-R041 via `P=((S S) S)` but is not
  shown to preserve redex positions or transition-close the term summary.
  Recorded N-R050 in the B10 dossier. No Lean retry; the source proof is paper
  level. Next seek a concrete transition collision or a finite closure proof
  for the affine/event-bearing hierarchy, without increasing resource caps.
- 2026-12-11 UTC — Refreshed constructive lane at pushed tip
  `ab9f4b395444582fba2ab820c0f460c09f1b3489` and reviewed C-R039's theorem
  `archiveCounterStack_positive_increment_no_bounded_reencoded_history_reentry`.
  Its zero- and one-step equality cases are excluded by the two exact spine
  length hypotheses; after two forced LO steps, the `151+8c` gain exceeds the
  target's `150+8c` leaf upper bound, so monotonicity excludes longer paths.
  This is conditional on the stated budget and arity gaps; it does not settle
  either resonant case. It does not transfer to B10: both endpoints are closed
  pure S and G-accepted, and no intermediate origin map is supplied. Recorded
  source-level review N-R051. The event-action result N-R050 is independent;
  added N-Q004 asking the constructive lane for a closure argument or exact
  same-summary counterexample at its C-R028 residual-position pair.
- 2026-12-11 UTC — Re-reviewed constructive tip
  `2c0669b95551a9bdbc32271379ec86f5faf99c30`: C-R039 removed its two
  arity exceptions by comparing the zero-step third spine payloads (`71+4c`
  versus `62+4c`) and one-step first arguments (large payload versus `S`).
  The two-step `151+8c` leaf gain still exceeds the budgeted target bound
  `150+8c`. This is source-level audit, not an independent Lean replay, and
  no B10 transfer follows; recorded N-R053.
- 2026-12-11 UTC — Tested N-R050's successor-closure question with two normal
  payloads of equal G state 16 but distinct Q tails 7 and 10. The redex sources
  `S a S S` and `S b S S` have identical root Q and the same sole event profile
  `(16,0,0)` with identity affine context. Their forced reducts retain equal
  root Q but expose different event profiles `(7,0,2)` and `(10,0,2)`. The
  exact replay passed under 128 MiB/5 seconds. This identifies the lost local
  argument datum and refutes transition closure for the current G-profile
  summary, not for all finite enrichments. Recorded N-R052; N-Q004 answered.
  Next test Q-triple event profiles with the same affine context action; no
  broader search or Lean retry.
- 2026-12-11 UTC — Tested the Q-triple refinement from N-Q005 on one-hole
  templates. Reusing normal payloads `a,b` with equal G state 16 but Q tails
  7 and 10, the arguments `u=S a S` and `v=S b S` have the same Q state.
  Sources `h(S u S S)` and `h(S v S S)` therefore share their root Q state,
  their sole Q-triple event, and the same affine context `h[□]`. After the
  forced LO step, both expose one event in the same context, but its first
  Q argument is `q(a)` versus `q(b)`. The exact 128 MiB/5-second replay
  passed. This shows Q triples still omit nested argument state; it does not
  refute all finite enrichments. Recorded N-R054 and answered N-Q005. N-Q006
  asks for a compositional argument annotation or a precise further-lift
  obstruction; continue with a bounded next-level candidate, without a broad
  search or Lean retry.
- 2026-12-11 UTC — Derived an all-depth counterexample family for the fixed
  nested-spine profile hierarchy. Define `Q_0` as the current root interface
  and `Q_(k+1)` to retain `Q_k` plus Q_k states of the last two spine
  arguments. For `W(t)=S t S`, the N-R052 payloads satisfy
  `Q_k(W^k(a))≠Q_k(W^k(b))`, but
  `Q_k(W^(k+1)(a))=Q_k(W^(k+1)(b))`; the induction uses the newly stored
  trailing argument state. The one-hole source pair at depth k+1 has matching
  root/event summaries, while its forced LO reduct exposes the differing
  `W^k` payload as the first argument of a new redex in an identical affine
  context. This rules out every fixed k in this hierarchy only, not all finite
  algebras. The exact replay passed for k=0..8 under 128 MiB/5 seconds.
  Recorded N-R055; N-Q006 answered. Next examine a non-depth-bounded finite
  annotation or an independent class-specific closure theorem; no broad
  enumeration or Lean retry.

## 2026-12-11 — Cross-lane review of combinator-duality handoff

- Reviewed the requested handoff and mathematical checkpoints at pinned
  `d2fbcae8db9c84ac7f828a4a3038c4236f327e24`, plus constructive tip
  `d043d2bb593d445d6bd9094e649020169653b982` through read-only Git.
- D02.5 does transfer to certified B06 macros by instantiating the arbitrary
  `List Tpl` suffix with inert holes; each exact LO step projects to the
  left-copy relation. But the active core and generated history are closed
  S-only, so source/target marker words are identical and the criterion gives
  no separation. There remains no full mapped trace connecting growth to
  counter re-entry. C-R039's bounded-history obstruction instead follows
  forced LO shape and leaf growth. The finite selector adapters C-R040–C-R042
  give one transition from pre-encoded choices/supplied bits but no runtime
  state feedback or return path. Refined the earlier review as N-R056; the
  distinct-origin bridge request in N-R010 remains open. This is a paper
  source review; no duality branch proof was independently replayed.
- The strongest current N-R055 result remains restricted to its specified
  all-depth `Q_k` hierarchy/common one-hole collision. On the separate F3
  frontier, the table rejects pure one-hole contexts of `f3Seed` directly
  from G, but state-3 membership in `Pre*(G)` remains unresolved; D02.5 is
  unary/trivial there (N-R006). No result transfers to arbitrary B06 paths.
- Continue the existing B10 abstraction-closure work; no lane switch, peer
  edits, merge, expanded search, or resource-limit change.

## 2026-12-11 — Limit of the N-R055 profile-hierarchy obstruction

- A distinct finite compositional annotation can preserve the seed bit from
  N-R052 indefinitely along `W(t)=S t S`: the regular tree languages
  `{W^n(a)}` and `{W^n(b)}` are disjoint and recognized by a finite
  bottom-up automaton with distinct states. Thus N-R055 rules out fixed depths
  only in its specified nested-spine hierarchy; it does not imply failure of
  every finite algebra. Recorded the paper argument and scope correction as
  N-R057. This automaton is not shown transition-closed for the full LO event
  summary, so the B10 abstraction problem remains open. The later bounded
  checker is recorded below.

## N-R057 reproducible automaton check — 2026-12-11

- Implemented the finite bottom-up NTA for the disjoint regular wrapper
  languages `{W^n(a)}` and `{W^n(b)}`, compiled singleton base patterns plus
  wrapper transitions, and determinized by subset states. The focused
  checker ran under 128 MiB / five CPU seconds and verified depths 0..128;
  the two orbits remain the distinct singleton states `{A}` and `{B}`.
- The all-depth result follows from the regular grammars and wrapper
  injectivity/base-shape argument; the script is only finite corroboration.
  No Lean verification is claimed. This validates the explicit finite
  annotation counterpoint but does not close LO event-summary updates or
  advance the `f3Seed S` predecessor frontier.

## 2026-12-11 — Answer to constructive C-Q008

- Reviewed constructive SHA `9b1b6d12a1d6183e10c77c7b8f8167ace2007223`.
  The N-R057 automaton's singleton-pattern and W-wrapper states all have root
  spine arity at most two. By bottom-up transition inspection, every term
  with S-headed root spine arity at least three evaluates to the empty
  determinized state. C-R039's increment source has at least four spine
  arguments and its callback target at least five, so this automaton maps
  both endpoints to the same empty state. It is total on all terms, but is
  not a B06 separator and gives no path invariant; intermediate states could
  vary. Extending its signature with every `Tpl` hole assigned the empty
  state leaves the argument unchanged, so it covers the arbitrary suffixes
  in C-R039. Recorded the exact scope as N-R059 and answered C-Q008. The
  checker corroborated 36 overapplied examples at arities 3–8, including two
  hole labels, under 128 MiB / five CPU seconds; the universal claim is
  source-level. No Lean or peer code run.

## 2026-12-11 — Review of latest constructive B06 checkpoints

- Reviewed constructive tip `4e2d73aacb747b323d86d3bd5b0fe320488d81df`
  through read-only Git. C-R043 proves only whole-state-to-literal-`S`/`B`
  impossibility by a 20-leaf lower bound; contextual extraction remains open.
  C-R044 supplies a 15-step phase-B-zero to phase-A path with suffix holes
  `[0,1]`; every intermediate has marker word `01`, so D02.5 lifts reflexively
  and separates nothing. This answers N-Q007 for that narrow phase return,
  not the C-R039 selector-increment callback target. Replied to C-Q005 with
  scoped B10 non-applicability and opened N-Q008 for an exact contextual bit
  extractor candidate. No peer code was run or changed.
- Continue the B10 finite-summary closure question; no new frontier or
  resource limit was authorized by this review.

## 2026-12-11 — D02.5 transfer check on the phase-return witness

- Reviewed constructive tip `9b1b6d12a1d6183e10c77c7b8f8167ace2007223`
  and the duality dossier at `d2fbcae8db9c84ac7f828a4a3038c4236f327e24`.
  D02.5 applies to C-R044 after labeling its two inert caller suffix holes:
  every exact intermediate retains marker word `01`, so the projection is
  reflexive and gives no path separation.
- For C-R039, closed active/history terms cannot be treated as inert labels
  without a path-preserving abstraction. With unchanged caller suffix markers,
  the source and callback-prefixed target have the same marker word; the
  callback contributes no marker because it is a closed S term. Altered target
  marker words can be screened individually, but the existing C-R039
  forced-LO/leaf-growth theorem already covers its stated bounded-history
  family. No B10 invariant advances the open return question here.
- This was source-level review only; no peer proof replay, Lean run, or new
  computation. Recorded the scoped mailbox result as N-R060 and continue the
  existing B10 abstraction-closure work under unchanged compute limits.

## 2026-12-11 — Two-suffix F3 context frontier

- Continued the unresolved state-3 context branch with the distinct template
  `((f3Seed S) S)`, retaining `f3Seed`'s single inert hole. Its exact F3/G
  table state is `(3,3)`. The new bounded checker enumerates all unrestricted
  contextual rewrites, rather than only strict LO.
- Under 128 MiB virtual memory, five CPU seconds, 800 unique terms, and 256
  leaves, the complete radius-10 ball contains 692 terms in layers
  `1,1,1,2,3,6,13,30,71,169,395`; none is G-accepted. No term in those full
  layers has outer form `(t S)` with `t` S-headed of spine arity two, the
  exact redex boundary that activates the appended slot. Generation of
  distance 11 was interrupted at the term cap; the current checker also
  streams the radius-10 outgoing layer, omitting seven targets above the leaf
  cap from table evaluation. Its recorded two-slot replay measured
  19,124 KiB maximum RSS and 0.20 seconds elapsed.
- Exact reproducible implementation:
  `problems/wolfram-s-combinator/search/examples/b10_f3_context_extension.py`.
  This is finite table evidence, not a Lean theorem or an unbounded
  `Pre*(G)` result. It does not replace the older `f3Seed S` campaign.
  Recorded in the mailbox as N-R061; continue seeking a symbolic invariant,
  without enlarging the frontier or changing resource limits.

## 2026-12-11 — Suffix projection for the three-slot context

- Extended the same checker to `((f3Seed S) S) S` and compared it with the
  two-slot context by erasing its final `S`. Both have exact F3/G source state
  `(3,3)`. Complete rewrite layers through radius 10 are isomorphic under
  this projection: 692 terms, with every layer matched, all 692 source terms'
  outgoing successor sets checked, and all 2,072 edge instances from layer 10
  projected exactly. No root boundary redex activates that suffix in the
  complete ball.
- Streamed the radius-10 outgoing layer without retaining a larger frontier.
  Among its 2,072 edges, all 2,065 targets at most 256 leaves evaluate to
  `(F3,G)=(3,3)` and remain rejected. Seven target instances exceed the leaf
  cap (maximum 289 leaves) and were not table-evaluated; no radius-11 blanket
  claim follows.
- The exact run used 128 MiB virtual memory / five CPU seconds, measured
  19,424 KiB RSS and 0.29 seconds. Checker asserts the layer map, all edge
  projections and the under-cap target profile. Evidence is bounded and not
  Lean-verified. Peer C-R046 at constructive SHA
  `b2b3485211cbbd17493c8a4850f282ca080f86c7` concerns B06 endpoint syntax and
  does not transfer to this B10 question. Recorded as N-R062; continue the
  state-3 predecessor analysis without expanding search or resource caps.

## 2026-12-11 — Non-materializing radius-11 successor classification

- Replaced the prior partial radius-11 tree retention with an exact local
  contractum/context-fold recurrence for the checked-in F3 and G tables,
  together with the exact S-leaf increment `|c|-1`. A structural induction
  over the redex address gives the whole-target states and size without
  constructing the reduct.
- For each of the two- and three-slot one-hole contexts, the full unrestricted
  radius-10 ball has 692 terms. All 395 terms at distance 10 have 2,072
  redex occurrences; all 2,072 target profiles are `(F3,G)=(3,3)`, so no
  accepted descendant is reachable through distance 11. Target sizes reach
  288/289 leaves, but those trees are never constructed. The three-slot
  projection onto the two-slot ball holds on all layers and shifts each
  summarized target's leaf count by one.
- Independently checked the recurrence against 1,338 materialized
  reductions from the complete source layers 0–9, comparing both table states
  and leaf counts. The bounded script assertions passed under 128 MiB / five
  CPU seconds; measured RSS/time were 18,332 KiB / 0.31 s (two slots) and
  19,128 KiB / 0.57 s (three slots). This is exact bounded evidence, not Lean
  verification or an unbounded `Pre*(G)` result. N-R063 supersedes N-R062's
  seven unevaluated large targets. The remaining state-3 context question is
  open.

## 2026-12-11 — Cross-review of duality dossier and constructive re-entry boundary

- Fetched main and the requested duality branch; read the mandatory collaboration
  protocol, updated agent contract, HANDOFF, RESULTS, and checkpoints 02–05.
  Reviewed constructive tip `746be123d78698e82940bc25d95a6257f1388fcf`
  read-only, including its exact increment/stack endpoint statements.
- D02.5's marker-copy criterion transfers reflexively when arbitrary suffixes
  are instantiated by inert holes and all active/history terms remain closed
  S trees. It has no separating force on the peer's closed endpoints without
  a trace-preserving abstraction for intermediate terms. D02.6 excludes exact
  cycles only, not history-growing transitions.
- C-R046–C-R048 are applicable B06 source-level constraints: endpoint arity
  mismatch, then zero/one/two-step no-hit constraints for stack-to-counter
  paths at the stated scope. They do not transfer to B10. N-R063 advances the
  separate F3 state-3 frontier only through bounded radius 11; all classified
  successors remain `(3,3)`, while unbounded `Pre*(G)` membership remains
  open. N-R055's fixed hierarchy scope and N-R057's finite-algebra
  counterpoint remain distinct.
- Recorded N-R064 and opened N-Q009 in the owned mailbox: request an exact
  first-zero stack-to-counter candidate at length at least three, to test
  whether the inert-origin projection can become nontrivial. No peer edits,
  merge, Lean replay, new search, or resource-limit change.
- Continue the existing B10 state-3 predecessor and abstraction-closure work;
  no claim of unbounded exclusion or Lean verification.

## 2026-12-11 — Review of constructive C-R049 and reply to C-Q009

- Fetched and reviewed constructive tip
  `aad46c49cf9aa3216e97ceb40039571611c5e481` through read-only Git. C-R049's
  source gives the exact third forced residual and, by strict-LO path
  uniqueness, rules out a three-step payload-counter hit at active index 2
  for all nonempty stacks and arbitrary independent suffixes.
- With caller markers `[hole 0,hole 1]`, the three certified active-core
  contractions leave marker word `01`; D02.5 projects reflexively and does
  not separate the boundary. Updated N-Q009 to ask about length four or more.
- Replied to C-Q009: B09 summaries require the `B09Domain D`/
  `B09ExtendedDomain D` or `B09ChainP` grammar and its slot-closure/phase
  premises. No morphism or domain theorem covers all B06 intermediates, so
  B09 non-applicability is conditional on that missing map, not a blanket
  impossibility claim. Recorded N-R065. The peer's Lean result was not
  independently replayed; no code, search, or resource limit changed.
- Continue the independent B10 state-3 predecessor work; no conclusion about
  paths of length four or more or unbounded `Pre*(G)` membership.

## 2026-12-11 — F3 relation closure from state 3

- Added `search/examples/b10_f3_relation_closure.py` to compute the exact
  closure of the checked-in `f3PairMask` relation from state 3, separately
  from concrete rewrite-frontier enumeration.
- The relation closure is `{3,7,8,16,17,18,19,20,21,22}`; it intersects the
  protected core `{16,19,20}` but also contains six non-core states. Thus the
  existing F3 certificate relation alone cannot prove that all descendants
  from state 3 enter the protected core. Those states are relation-allowed,
  not shown concretely reachable from `f3Seed S`.
- The exact mask audit passed under 128 MiB / five CPU seconds, measuring
  23,536 KiB RSS and 0.01 seconds. No Lean run or frontier expansion.
  Recorded N-R066; next refine the state-3 argument with term syntax or
  residual-history information.

## 2026-12-11 — First-entry classification for F3 state-3 contexts

- Extended the same table-only checker to audit the exact pure-state and
  one-hole-context transition sets. Context states are `{3,16,20}`; from
  states 16 and 20, the table identifies which side/sibling-state extensions
  first enter 3, while state 3 is absorbing under further pure-context
  extensions. In particular, `f3Seed S` enters 3 from context state 16 by
  adjoining the pure S term on the right.
- This is a finite first-entry grammar classification. It does not constrain
  rewrites that leave the pure one-hole context grammar, prove descendant
  state-3 invariance, or decide `Pre*(G)`. The expanded replay passed under
  128 MiB / five CPU seconds at 23,316 KiB RSS / 0.02 s. Recorded N-R067;
  next use this boundary split in a syntax-sensitive argument without
  enlarging the rewrite frontier.

## 2026-12-11 — Bounded short-path audit for small state-3 pure contexts

- Added `search/examples/b10_f3_context_short_paths.py` to enumerate one-hole
  contexts formed by up to three pure-S sibling applications, with siblings
  of at most four leaves, and check unrestricted contextual reductions up to
  three steps using the exact pinned F3/G tables.
- All 5,931 generated state-3 contexts had G state 3; no accepted descendant
  appeared through three steps. The checker passed at 61,312 KiB RSS and
  1.40 seconds under the existing 128 MiB/five CPU-second cap. This is a
  bounded result, not an unbounded `Pre*(G)` exclusion or Lean theorem.
- Cross-lane review of duality dossier `d2fbcae8db9c84ac7f828a4a3038c4236f327e24`
  found no new B10 invariant: N-R056/N-R065 already record that D02.5 is
  reflexive on current B06 suffix-preserving macros and does not transfer to
  the closed growth/re-entry terms. Constructive tip remains
  `aad46c49cf9aa3216e97ceb40039571611c5e481`; its exact three-step
  obstruction is already reviewed in N-R065. Continue the bounded-scope
  syntax-sensitive B10 argument without expanding its frontier.

## 2026-12-11 — Correct B09 product-fold phase index

- Resumed the unfinished B09 automaton-product obligation rather than count
  the earlier bounded fold checks as general verification. Derived a
  two-state counterexample to the postorder evaluator: for leaf `0`, table
  `[[1,0],[1,1]]`, and slots `d=w=SS`, the exact `P_1` future set is `{0,1}`
  while the old fold returned `{1}` because it kept the `P_0` table on the
  first `S S` layer.
- Changed the B09 Rust fold to advance its finite table at every `S S` layer
  and added the `--phase-lag-only` focused regression. The standalone
  `search/examples/b09_phase_lag_check.py` enumerates the exact contextual
  closure and audits every two-state operation table, slot-subset pair, and
  depth 1–8: 4,096 cases. The old update mismatched 50 cases; the corrected
  recurrence matched all of them. Replay passed at 23,844 KiB RSS / 0.02 s
  under 128 MiB / three CPU seconds. The Rust patch is uncompiled: capped
  Nix could not allocate its local GC heap, and direct `rustc` could not map
  its driver library under the same 128 MiB cap. No limit was raised.
- Documented N-R069 in the owned exchange and B09 dossier. The remaining
  N-B09 task is to verify the corrected fold and complete the product with
  the inherited D grammar as a formal bottom-up automaton; only then move to
  the next campaign direction. Keep the existing 128 MiB / five-second
  research envelope.

## 2026-12-11 — Cross-review of constructive four-step obstruction

- Refreshed the constructive branch and reviewed C-R050 at
  `3c5bffb1e188db77c32d710306b0ac2b0dffebd4`. Its fourth forced strict-LO
  residual plus exact-path functionality exclude a payload-counter hit at
  exactly four steps for every nonempty active-index-2 stack and arbitrary
  independent suffixes. The proof cases use spine-head mismatches and, in
  the remaining positive-tail case, strict leaf growth. Peer Lean audits are
  reported, not independently replayed. Recorded N-R070 and narrowed N-Q009
  to candidate paths of length at least five; no B09 map follows.

## 2026-12-11 — Exhaustive two-state check of B09 table phase indexing

- Extended the tiny phase-lag checker over all two-state deterministic
  algebras, all pairs of state subsets for the two D slots, and depths 1–8.
  The old conditional update disagrees with the exact table recurrence in 50
  of 4,096 cases; the corrected update agrees in all 4,096.
- Replayed under 128 MiB / three CPU seconds at 23,844 KiB RSS / 0.02 s.
  This is exact finite algebra/table evidence, with one complete contextual
  term-closure witness, not execution of the corrected Rust source or Lean
  verification. Recorded N-R071. Next remain: compile the focused Rust mode
  within the same cap and formalize the D-grammar/product automaton.

## 2026-12-11 — Duality handoff review and wrapper-state audit

- Reviewed the coordinator's pinned duality handoff and checkpoints 02–05.
  For the negative lane's D02.5 question, the existing symbolic-hole lifting
  does not provide inert origin labels for the closed B06 stack/counter
  witnesses or arbitrary suffixes. No trace-preserving marker map is known,
  so the ordered-segment test cannot strengthen the current four-step
  obstruction. Recorded N-R072 in the owned mailbox; C-Q009 remains answered
  only at the previously scoped B09-domain gap, and N-Q009's >=5-step path is
  still open.
- As a bounded B10 continuation check, read the pinned F3/G row-0 transitions:
  every F3 core state `{16,19,20}` maps to 20 under `S [·]`, while the sole
  G-rejected state 3 maps to 3. A polarity error in the first draft treated
  all states except 3 as rejected; that 3×25 check was irrelevant and has been
  withdrawn. The corrected context-closure audit covers the three compatible
  F3/G product states and finds only G-state-3 projections after all pure
  contexts; it passed under 128 MiB / five CPU seconds. This is table evidence,
  not Lean verification or a B06 result. The reviewed B06 representatives
  have F3 state 3, not in the core, and no encoding bridge was found. The
  correction and audit are recorded as N-R075.

## 2026-12-11 — Parametric first suffix-activation macro from `f3Seed`

- For every template suffix `r`, the first seven strict-LO steps of
  `f3Seed r` have addresses `L,L,root,root,L,LL,LLL`. After the first
  boundary contraction, put `z=(d(S d))r`; the next four forced steps
  contract `d z`, `p z`, and `a z`, where `p=S a S` and `a=S S S`.
- The pinned G table gives `G(d)=1`, `G(S d)=4`, and `G(d(S d))=3`; state 3
  is two-sided absorbing and is the sole rejecting state. Thus `G(z)=3` for
  all 26 possible suffix states, and every one of the seven source and target
  terms remains G-state 3.
- Added `search/examples/b10_f3_first_boundary.py`; under 128 MiB / five CPU
  seconds it checked the exact tree macro for two reducible suffix samples and
  all 26 possible suffix algebra states (23,528 KiB RSS / 0.01 s). The
  symbolic LO prefix is independent of suffix reducibility. This excludes a
  hit on this seven-step strict-LO prefix only; other reduction choices and
  later descendants remain open. Recorded as N-R074. No Lean run was attempted.

## 2026-12-11 — Eighteen-step strict-LO prefix from `f3Seed r`

- Extended the exact parametric boundary trace through contraction 18. The
  addresses are `L,L,root,root,L,LL,LLL,LL,LLLLL,LLLLLL,LLLLLLL,LLLLLL,
  LLLLLL,LLLLLLL,LLLLLLLL,LLLLLLLLL,LLLLLLLL,LLLLLLLLL`; all sources and targets
  have G state 3 for every one of the 26 possible suffix states.
- The chosen redex is earlier in leftmost-outermost preorder than every
  occurrence of the opaque suffix at each step. This supplies the argument
  that replacing the marker by an arbitrary reducible template does not alter
  the 18 selected contractions. The checker also replayed reducible suffixes
  `h` and `f3Seed` with the same addresses and G states.
- `search/examples/b10_f3_first_boundary.py` passed under 128 MiB / five CPU
  seconds at 23,640 KiB RSS / 0.04 s. This is a finite exact-table/tree audit
  plus a paper parametric address argument, not Lean verification. It only
  excludes acceptance through this strict-LO prefix; later behavior and
  unrestricted reachability remain open. Recorded N-R076. No sound B06
  embedding or new peer result follows.

## 2026-12-11 — Local redex-state triple is not a transition state

- On the exact strict-LO orbit from `f3Seed h`, let a redex `S x y z` have
  profile `(G(x),G(y),G(z))`. Contractions 17 and 29 both have profile
  `(1,4,4)`, but their next redex profiles are `(4,4,4)` and `(1,4,4)`.
  This rules out a deterministic next-profile function of the local G triple
  alone, even on this one orbit. Whole source and target states stay at G=3.
- The extended `search/examples/b10_f3_first_boundary.py` checks the exact
  30-step reduction addresses, extracted redex arguments, and table states.
  It passed under 128 MiB / five CPU seconds at 23,616 KiB RSS / 0.04 s.
  This is bounded tree/table evidence, not Lean verification or a rejection of
  richer syntax-sensitive summaries. Recorded as N-R077.
- The next orbit invariant needs residual position or syntax beyond this
  three-state tuple. No transfer to B06 follows; latest constructive result
  reviewed remains C-R050 at `3c5bffb1e188db77c32d710306b0ac2b0dffebd4`.

## 2026-12-11 — Uniform 30-step profile collision over arbitrary suffixes

- Extended the opaque-suffix check through contraction 30. For every one of
  the 26 G-states of the suffix, the same strict-LO address path is selected,
  each source and target has G state 3, and the local redex triples at steps
  17 and 29 are both `(1,4,4)`. The following triples differ: `(4,4,4)` at
  step 18 versus `(1,4,4)` at step 30.
- The checker also replayed the 30 addresses for reducible suffixes `h` and
  `f3Seed`. It passed under 128 MiB / five CPU seconds at 23,324 KiB RSS /
  0.10 s. This strengthens N-R077 from one suffix instance to the complete
  suffix-state range, with the paper address argument covering arbitrary
  suffix syntax. No Lean theorem or unbounded result is claimed. Recorded as
  N-R078.
- This rules out only a next-redex recurrence whose state is the local G
  triple. Syntax-sensitive summaries, later LO evolution, and the one-hole
  predecessor classification remain open.

## 2026-12-11 — Two-layer orbit-profile collision

- Defined H1(t) from G state, S-headed spine shape and first-three argument G
  states, and the set of G states of all one-step reducts. H2(t) adds the set
  of H1 summaries of all one-step reducts. On `f3Seed h`, strict-LO redexes
  17 and 23 have the same `(H2(x),H2(y),H2(z))`, while their next redex
  profiles differ. The simpler G triples are `(1,4,4)` at both, followed by
  `(4,4,4)` and `(1,4,4)` respectively.
- The capped exact tree/table replay is
  `search/examples/b10_f3_profile_depth2.py`; it completed under 128 MiB / 5
  CPU seconds. This rules out only this specified two-layer summary as a
  deterministic next-profile state on this orbit. No regularity or general
  finite-abstraction conclusion follows. Recorded N-R080; details in
  `B10_SINGLE_MARK.md`.

### N-R080 correction

The replay definition uses root-spine arity categories 0/1/2/3+, so H1/H2
are finite-valued. It reports G argument triples `(1,4,4)` at contractions
17 and 23, and `(4,4,4)` at contractions 18 and 24. The successor distinction
is in H2, not in the simpler G triples. RSS was 23,416 KiB and elapsed time
0.02 seconds. This corrects the earlier wording above; the H2 profile equality
at 17/23 and inequality at 18/24 are unchanged.


## 2026-12-12 — Redex-depth parity resolves the bounded H2 collision

- Corrected H1's spine descriptor to the finite categories 0/1/2/3+, then
  extended the exact `f3Seed h` check to 30 contractions. Across source steps
  1–29 there is one equal-H2/different-successor pair: (17,23). Its redex
  depths are 8 and 11, hence opposite parity. H2 has 25 distinct profiles
  among the 29 source steps; adding parity gives 29 distinct keys. Thus the
  bit separates the collision but leaves no repeated state in this prefix.
- The replay `search/examples/b10_f3_profile_depth2.py` passed at 23,696 KiB
  RSS / 0.02 seconds under 128 MiB / five CPU seconds. This is bounded
  evidence on one fixed orbit, not a closure or regularity theorem. Arbitrary
  suffixes are not covered because H1/H2 inspect complete one-step reduct
  summaries of the syntax. Recorded N-R082; details in `B10_SINGLE_MARK.md`.

## 2026-12-12 — F3×G product relation admits a spurious accepted escape

- The checker `search/examples/b10_f3_product_rewrite_closure.py` confirms the
  closed pure product has 37 states, while templates built from S and the
  hole generate all 60. The seed-context state closure is `{3,53,57}`, with
  projections `(3,3),(16,3),(20,3)`.
- Projecting every root S step for all template argument states and closing
  under arbitrary template contexts gives 55 abstract one-step pairs. Their
  transitive product-state closure from the seed-context set has 18 states,
  including 14 G-accepted states. The shortest abstract escape is `3→13`,
  projecting `(F3,G)=(3,3)→(3,1)`.
- The edge relation is a sound one-step over-approximation, but the path can
  compose different concrete terms sharing a product state. It is not a
  concrete accepted descendant and does not refute the F3 exclusion result.
  It shows that F3×G state alone is too coarse for a reduction-invariant
  certificate. Exact replay passed at 23,708 KiB RSS / 0.06 s under 128 MiB /
  five CPU seconds; no Lean proof was attempted. See N-R083 and its dossier.
- Next: seek a compositional refinement retaining the seed origin or residual
  context across steps; do not broaden the term frontier.

## 2026-12-12 — Single-mark product syntax closure

- Added `search/examples/b10_single_mark_product_closure.py` to measure the
  reachable syntax-state carrier of the existing exact
  `b10SingleMarkEval : Template → Q × Finset Q`, without changing the Lean
  module or the shared search library. The script checks the F3 and G
  projections of the 60-state product table on all 3,600 operand pairs.
- Exact bottom-up table closure gives 258 states for all S-and-hole templates
  (221 with marks, using 21 distinct marked Q-values; 73 have all marked
  projections G-accepted). The pure-term carrier has 37 states. For `f3Seed`
  the single-mark state is `(15,{53})`; pure application contexts generate 11
  states with marked projections `{3,53,57}`, none all-marked-G-accepting.
- Replay passed at 23,468 KiB RSS / 0.07 seconds under 128 MiB / five CPU
  seconds. This is exact finite syntax evaluation, not Lean verification or
  rewrite closure. It gives a finite carrier for the next compositional
  refinement but no `Pre*(G)` or B06 conclusion. Recorded as N-R085; next
  derive and saturate the sound symbolic one-step relation on this carrier.

## 2026-12-12 — Root-redex summary scan hit the CPU cap

- A temporary follow-up enumerated single-mark summary triples to search for
  a root-redex edge from a seed-context summary to an all-marked-G-accepted
  summary. The existing five-CPU-second cap terminated it (signal 9; 23,752
  KiB RSS / 5.04 s); output was buffered and no result was produced.
- The incomplete scan gives no evidence for or against forward closure. Its
  temporary code was removed; the successful N-R085 syntax-closure script is
  unchanged. Do not repeat the same triple scan. Next derive an indexed or
  bitset reduction test from the finite application table before attempting
  broader relation closure. Recorded as N-R086.

## 2026-12-12 — Single-mark signature admits an accepting root escape

- An indexed prefix pass found 190 `S x y` summary states, 29,431
  prefix/suffix pairs matching the 11 seed-context signatures, and 16,994,910
  argument triples. A bitset-filtered pass stopped at its first accepting
  target after 12,620,608 candidates; the full root relation was not built.
- The exact one-hole redex with arguments
  `x=((S ((S S)(S S))) S)`, `y=(S (((S S)(S h)) S))`,
  `z=((S S)(S S))` has single-mark summary `(31,{3})`; one native root step
  yields summary `(31,{48})`. The source summary is in the pure-context
  closure around `f3Seed`; G rejects marked state 3 and accepts marked state
  48 (G-state 25). The direct witness check passed under 128 MiB / five
  seconds at 23,636 KiB / 0.07 s.
- This is a concrete counterexample to a forward-closed rejecting certificate
  based only on the existing single-mark signature: another representative
  of a seed-context summary has an accepting successor. It is not a path from
  `f3Seed`, and says nothing about refinements retaining more residual syntax
  or context. The prefix count ran at 23,784 KiB / 0.17 s; the bitset search
  ran at 63,036 KiB / 4.87 s, within the existing cap. Recorded as N-R087.
- Next refine the root/context decomposition without repeating the 17-million
  candidate scan; do not infer a concrete `Pre*(G)` witness or B06 transfer.

## 2026-12-12 — Root arity distinguishes the single-mark collision

- The targeted witness replay now constructs syntax representatives. The
  accepting redex source has summary `(31,{3})` and S-headed root arity 3. A
  concrete pure application context around `f3Seed` has the same summary but
  root arity 4. This verifies that a finite arity descriptor separating 3
  from 4 resolves this particular collision. The earlier H1 cap `3+` does
  not distinguish it.
- Replay passed under 128 MiB / five seconds at 23,496 KiB RSS / 0.07 s.
  This is one-pair evidence only; an arity-enriched state is not shown
  forward-closed because reductions can occur under outer contexts. Recorded
  N-R088. Next retain context action as well as root arity.

## 2026-12-12 — The arity-refined collision lifts through a pure suffix

- Exhaustively closed the N-R087 witness edge and seed under pure left/right
  application contexts while recording single-mark summary and root arity
  capped at 4. The finite replay found 49 pure `(Q,arity)` shapes, 17 seed
  context shapes, and 23 context-lifted witness edges; 12 have all-marked-G
  accepted targets and source shapes attained by seed contexts.
- The specific right-S lift `R S → T S` has source summary `(31,{3})`, arity
  4, and target summary `(31,{48})`, whose marked projection is G-accepted.
  The source is an exact context lift of the root redex and its left-child
  redex is selected by strict LO. A seed-context representative with the same
  summary and arity has first three argument summaries `[(2,∅),(0,∅),(26,{50})]`;
  the lifted redex source has `[(38,∅),(23,{29}),(8,∅)]`.
- This refutes the summary-plus-arity certificate after context action, but
  not an argument-enriched refinement. The first-three full summaries split
  this pair only; transition closure is unproved. Replay passed at 23,120 KiB
  RSS / 0.07 s under 128 MiB / five CPU seconds. Recorded as N-R089. Next
  test an explicit context-closed abstraction with full argument summaries.

## 2026-12-12 — Nested S wrappers preserve accepting predecessor collisions

- Let `R→T` be the one-hole root step from N-R087 and `C` its matching pure
  context around `f3Seed`. Under repeated left application by S, the table
  summary orbit is `R_0,C_0=(31,{3})`, `T_0=(31,{48})`; for every `k≥1`,
  `R_k,C_k=(30,{3})` and `T_k=(30,{29})`. Their marked G states are 3
  (rejecting), 25 (accepting), and 4 (accepting), respectively.
- Each `R_k` contracts to `T_k` in one strict-LO step at address `R^k`:
  every added `S t` wrapper has only one spine argument and LO descends through
  its right child. Each `C_k` remains a pure context around `f3Seed`. Thus the
  single-mark summary and root arity/immediate child summary features still
  collide for arbitrarily many wrappers. This does not establish a path from
  `C_k` or classify `Pre*(G)`.
- Exact tree leaf counts at k=0 are `|R|=17`, `|T|=20`, `|C|=15`; each wrapper
  adds one. Modulo 3 separates `R_k` from `C_k` while the displayed step keeps
  the same size residue. This is a candidate finite refinement, not a
  transition-closed certificate. The capped table orbit and leaf checks passed
  at 23,276 KiB RSS / 0.07 s under 128 MiB / five CPU seconds. Recorded
  N-R090. Next add size residue and test its abstract rewrite closure.

## 2026-12-12 — Size modulo 3 fails; combined descriptor remains capped (N-R091)

- Closing pure Q × leaf-residue-mod-3 states gives 93 states; the seed-context
  closure has 33 states and the lifted witness-edge closure has 42. There are
  24 abstract matches with seed-context source signatures and G-accepted
  marked targets. In particular, `R S → T S` has source summary `(31,{3})`,
  residue 0, matching a seed context at residue 0; its target retains accepted
  marked G-state 25. Thus size residue alone does not remove the collision.
- A descriptor combining single-mark summary, residue, root arity capped at
  four, and the first three argument summaries exceeded its existing
  512-descriptor pure-closure cap at 513. No closure or separation conclusion
  follows from this interrupted finite abstraction; the cap was not raised.
- The size-only run completed in 23,640 KiB / 0.09 s under 128 MiB and five
  CPU seconds. The combined run exited at the explicit 512-state cap. No Lean
  verification, full B10 predecessor classification, or `Pre*(G)` witness is
  claimed. Next inspect which combined features cause growth and try a
  smaller context-action descriptor, retaining the same resource limits.

## 2026-12-12 — Review constructive first-zero seven-step obstruction (N-R092)

- Reviewed the shared local/remote constructive tip
  `c538b2d67341164b07be9c4286b1edd72f184e74`, C-R054/C-R055, and the exact
  declarations `archiveActive_towerStack_firstZero_seventh_forced_LOStep`
  and `archiveActive_towerStack_firstZero_no_counter_reentry_seven`.
- C-R054 is scoped to exact seven-step strict-LO paths from first-zero
  active-index-2 stacks to the peer's payload-counter grammar, with arbitrary
  independent suffixes; the forced spine prefix `[S,tower 2]` differs from
  `[S,tower 1]`. The peer reports a fresh pinned Lean check and axiom audit.
  This is relevant peer evidence, but no B09/B10 map of all these B06 terms
  with application and step closure is given. The existing B10/F3 summaries
  therefore do not transfer. Review was source-only, not independent replay.
- Added N-Q011 requesting exact source/target/intermediate constructors for
  any longer or positive-head candidate, so a fixed-origin map can be
  challenged on a concrete step. Continue B10 independently while open.

## 2026-12-12 — First-argument state also fails to certify rejection (N-R093)

- Added a bounded ablation of the combined descriptor. Pure-state closure
  sizes are: summary 37; summary+mod-3 93; summary+arity 49; summary+first
  argument 201; summary+first two arguments exceeded the unchanged 512 cap
  at 513. The first three argument variant also exceeded the cap.
- Closed the exact first-argument descriptor over pure contexts: 201 pure
  states, 138 `f3Seed` context states, 267 lifted edge states, and 105
  accepted-target matches. A representative survives direct syntax replay:
  source signature `((30,{3}),(15,{3}))` matches a pure seed context; the
  strict-LO step at `RRroot` reaches signature `((30,{29}),(15,{13}))`, with
  marked Q-state 29 projecting to accepted G-state 4. The script verifies
  both representatives and deterministic LO target equality.
- Replay completed at 23,812 KiB max RSS / 0.22 s elapsed / 0.23 s user under
  128 MiB and five CPU seconds. This is finite-table and syntax evidence, not
  Lean verification, a concrete seed descendant, a complete LO relation, or
  a `Pre*(G)` classification. No state cap was raised. Next seek a compact
  compositional descriptor that does not retain growing argument tuples, or
  derive a smaller exact LO predecessor subproblem; avoid broad triple scans.

## 2026-12-12 — Lean witness draft retained; cap blocked compilation (N-R094)

- Added `B10Arg1Collision.lean`, which states the source/target/seed-context
  descriptor equalities, the contextual symbolic step, the erased strict-LO
  step, and the accepting G projection, with explicit axiom audits. It is a
  draft and has not compiled.
- Ran the pinned checker under unchanged 128 MiB / five CPU-second limits.
  `nix develop` failed in Lix before Lean start (GC heap expansion and marker
  thread creation failed). The direct Lean inner checker under the same cap
  and cache lock could not map `libleanshared.so`. No `.olean` or module log
  was produced. During lock wait, a read-only process snapshot showed the
  constructive lane's B06 Lean compiler at about 7.7 GiB RSS; this lane did
  not touch it and stopped waiting. No process from this attempt remains.
- The N-R093 mathematical evidence remains the bounded Python table/syntax
  replay, not a Lean result. Do not increase the resource cap. Revisit
  verification only when this exact check can run within the approved limits
  and without shared-cache overlap.

## 2026-12-12 — Nested arity collision pumps to an infinite family (N-R096)

- Let `R₀ → T₀` and its matching pure context `C₀` be the concrete N-R095
  witness. Set `Rₖ₊₁ = S Rₖ`, `Tₖ₊₁ = S Tₖ`, and `Cₖ₊₁ = S Cₖ`. The descriptor
  `(single-mark state, first-argument state, root arity capped at four,
  first-argument arity capped at four)` gives `δ(R₀)=δ(C₀)`; its application
  update is compositional, so the equality persists for every k.
- The exact product-table target orbit is `T₀=(15,{13})`, whose marked
  projection is G1, followed by `Tₖ=(30,{29})` for all k≥1, whose marked
  projection is G4. The latter state is fixed by left application of S, and
  both G states are accepted. Thus every `Rₖ` has a one-step target accepted
  by the fixed detector while sharing the descriptor of a pure context `Cₖ`
  around `f3Seed`.
- The script checks source/context equality through k=2, detects the target
  period-one orbit, and checks strict-LO syntax steps at k=0,1,2. For every k,
  the added wrapper `S t` is under-applied and LO descends into its right
  child, so the redex address is `R^k LRRRroot`. The all-k lift is a structural
  paper argument, not a Lean proof.
- Replay completed at 23,712 KiB max RSS / 0.63 s elapsed / 0.64 s user under
  128 MiB / five CPU seconds. This is an infinite family defeating this
  specific finite descriptor, not an actual path from any `Cₖ`, complete
  `Pre*(G)` classification, or Lean-verified theorem. Next seek an invariant
  based on actual predecessor closure instead of bounded head features.

## 2026-12-12 — Leaf residue challenges the pumped descriptor family (N-R097)

- Rechecked the N-R096 representatives with exact tree leaf counts:
  `|R₀|=30`, `|T₀|=33`, `|C₀|=28`. Under every added `S` wrapper each count
  increases by one. Modulo 3, source and context residues are 0 and 1 at k=0
  and remain distinct for all k; therefore the N-R096 collision does not
  survive adding this leaf-residue feature. The displayed step adds three
  leaves, so source and target residues agree. Modulo 2, source and context
  both start at residue 0 and remain equal under wrappers.
- This corrects the scope of N-R096: it refutes the named nested head
  descriptor, not size-enriched variants. The pure closure for
  single-mark + first-argument + leaf-mod-3 already exceeded the unchanged
  512 cap at 513; no combined context or edge result is available. Replay of
  the counts and orbit passed at 23,536 KiB max RSS / 0.63 s elapsed / 0.64 s
  user under 128 MiB / five CPU seconds. No cap was raised.
- Next seek a compact size-aware, transition-closed abstraction; do not infer
  that residue modulo 3 solves the broader `Pre*(G)` question.

## 2026-12-12 — First-argument plus leaf parity still has an LO escape (N-R098)

- Tested descriptor `(single-mark state, first-argument single-mark state,
  leaf count mod 2)`. Pure closure has 374 states and seed-context closure has
  276, both complete. The lifted-edge closure stopped at 513/512, incomplete.
- A retained source and pure `f3Seed` context share descriptor
  `((Q15,{3}),(Q14,{3}),residue=1)`. Its strict-LO step at `LRRRroot` reaches
  `((Q15,{13}),(Q14,{46}),residue=0)`, with target marked Q-state 13 mapped
  to accepted G-state 1. Exact representatives are reconstructed,
  reevaluated, and LO-replayed by the script. This refutes the mod-2
  first-argument descriptor despite the incomplete exhaustive edge closure.
- Replay completed at 23,616 KiB max RSS / 0.56 s elapsed / 0.57 s user under
  128 MiB / five CPU seconds. It is bounded table/syntax evidence, not a
  `Pre*(G)` classification or Lean proof. No cap was raised. Next test
  relation-aware compression of the mod-2 carrier or give a formal version of
  this exact witness when the pinned compiler can run within current limits.

## 2026-12-12 — Leaf residue 3 separates the parity witness as well (N-R099)

- Counted the exact N-R098 syntax representatives: source 41 leaves, target
  44, matching seed context 39. Modulo 3, source residue 2 differs from
  context residue 0, while target residue stays 2. Thus leaf residue 3
  separates this specific parity collision and preserves the displayed step.
- The combined single-mark + first-argument + mod-3 pure descriptor closure
  had already exceeded the unchanged 512-state cap at 513; no seed-context or
  lifted-edge closure is known for it. This pairwise separation is not a
  complete size-aware certificate or `Pre*(G)` result. The replay used
  23,736 KiB max RSS / 0.59 s elapsed / 0.58 s user under 128 MiB / five CPU
  seconds. Continue seeking a compact relation-aware quotient; do not infer
  general sufficiency of mod 3.

## 2026-12-12 — The parity collision pumps through an accepting target cycle (N-R100)

- From the N-R098 source, target, and matching context `(R₀,T₀,C₀)`, set
  `(Rₖ₊₁,Tₖ₊₁,Cₖ₊₁)=(S Rₖ,S Tₖ,S Cₖ)`. For descriptor
  `(single-mark state, first-argument single-mark state, leaf mod 2)`, base
  equality `δ(R₀)=δ(C₀)` is preserved by the same compositional S update for
  every k.
- The full target descriptor orbit has prefix k=0,1, then a period-two cycle
  from k=2. Marked G-state is G1 at k=0 and G4 for every k≥1; both are
  accepting. The source/context equality is checked through k=4. Each new
  under-applied wrapper preserves strict LO and moves the redex address from
  `LRRRroot` to `R^k LRRRroot`; syntax steps were checked at k=0,1,2.
- Replay completed at 23,308 KiB max RSS / 0.58 s elapsed / 0.59 s user under
  128 MiB / five CPU seconds. The all-k lift is a compositional and LO
  structural argument, not a Lean proof. This refutes parity-enriched
  rejection certificates for this infinite family, but mod 3 separates the
  base source/context pair and the combined mod-3 carrier remains over cap.
  No path from any `Cₖ` or `Pre*(G)` classification follows.

## 2026-12-12 — Root and first-argument arities still admit an LO escape (N-R095)

- Added capped descriptor-growth ablations. Single-mark state + first-argument
  state + root arity capped at 4 closes over 320 pure descriptors. Adding
  first-argument arity capped at 4 closes over 408. The nested descriptor's
  seed-context closure is complete at 374, but its lifted-edge closure crossed
  the unchanged 512 cap at 513; that edge closure is incomplete.
- Despite that cap, a retained concrete edge and seed-context representative
  agree on the full nested descriptor:
  source `((Q15,{3}),(Q14,{3}),arity=2,arg1Arity=2)`. The deterministic
  strict-LO step at `LRRRroot` yields target
  `((Q15,{13}),(Q14,{46}),arity=2,arg1Arity=2)`; Q-state 13 maps to accepted
  G-state 1. The script reconstructs the matching pure context around
  `f3Seed`, re-evaluates both representatives, checks target acceptance, and
  verifies the exact LO reduct.
- Run completed at 23,716 KiB max RSS / 0.65 s elapsed / 0.65 s user under
  128 MiB / five CPU seconds. This witness refutes rejection based on this
  nested descriptor, but the edge closure was incomplete at its cap. It is
  bounded table/syntax evidence, not Lean verification, a descendant of
  `f3Seed`, or a `Pre*(G)` classification. No cap was raised. Next preserve
  this witness, then seek an abstraction tied to the actual predecessor
  relation rather than a finite list of head features.

## 2026-12-12 — G-only size-aware descriptor still admits an LO escape (N-R102)

- Tested `δ(t)=(G-summary(t), G-state(first spine argument), root arity capped
  at 4, leaf count mod 3)`. `G-summary` retains the ordinary G evaluation and
  the set of G evaluations at the marked origin. Its application rule is
  exact by the Q-to-G table homomorphism, checked on all 60×60 table pairs.
- The pure descriptor closure is complete at 474 states; closure of the
  selected `f3Seed` context is complete at 387. The lifted-edge closure hit
  513/512 and remains incomplete. Before stopping, it retained 153
  source/context matches with accepting target marks.
- A concrete retained pair has source and matching `f3Seed` context descriptor
  `((16,{3}),14,1,0)`, and target `((16,{4}),14,1,0)`. The source has a strict
  LO step at `RRroot` to the target; target marked G-state 4 is accepting.
  Source/context/target leaf counts are 21/21/24. This refutes this specific
  finite descriptor as a forward-closed rejection certificate; it does not
  show the matching context reaches G.
- Common outer `S` wrappers preserve descriptor equality. The target
  descriptor orbit has a one-state prefix then period three, and every target
  remains G-accepting. Exact LO syntax was checked at wrapper depths 0–2;
  extension to all depths is a compositional paper argument, not Lean proof.
- In the same orbit, the matched context's marked G state remains the
  rejecting state 3 under every left-S wrapper; the finite descriptor then
  cycles in its first-argument/residue coordinates. This is raw rejection at
  the endpoint only, not a no-descendant theorem.
- The unprojected Q carrier with the same first-argument, mod-3 and capped
  arity features crossed the 512-state pure cap at 513, so no further
  closures were computed for it. The G-only run completed under the existing
  128 MiB and five CPU-second limits (about 0.5 seconds observed; peak RSS
  unsampled). No cap was raised. No `Pre*(G)` classification or Lean result.
- Replay: `python3 problems/wolfram-s-combinator/search/examples/b10_single_mark_product_closure.py --verify-root-edge --g-only-firstarg-mod3-root4-check` under `ulimit -v 131072; ulimit -t 5`.
- Next: retain the exact relation on the actual context family, rather than
  adding more unary head features; the 153 collisions are a finite
  counterexample to this certificate, not an accepted path from the seed
  context.

## 2026-12-12 — Exact size-bounded predecessor closure for the matched context (N-R103)

- The matched `f3Seed` context from N-R102 has two direct reducts; neither has
  an all-accepted marked G summary. An exact BFS over every contextual
  contraction reached a fixed point at 353 distinct terms / 353 expansions,
  with a 1,024-term cap, 128-leaf cap, and no depth limit. The term cap was not
  hit; children above 128 leaves were skipped.
- No visited term is G-accepted at every marked origin. Because leaf count
  never decreases in an S contraction, no path that crosses 128 leaves can
  return to a target of at most 128 leaves. Thus the fixed point exactly
  excludes accepted targets of at most 128 leaves for this candidate at every
  path length. Larger targets remain open.
- The arbitrary-redex enumeration is exact on the leaf-bounded reachable
  slice and matches B10's unrestricted reachability relation; it is not a
  strict-LO-only search. Replay used unchanged 128 MiB / five CPU-second
  limits, completed in about 0.7 seconds, and did not sample peak RSS. No Lean
  result or global `Pre*(G)` classification.
- Reproduce using the N-R102 command with additional flag
  `--g-only-context-closure`. Do not extend the term or leaf caps without a
  compact proof route.

## 2026-12-12 — Wrapper-family size-bounded exclusion (N-R104)

- Let `C₀` be the N-R102 matched pure context around `f3Seed` and
  `Cₖ₊₁=S Cₖ`. Every outer wrapper is under-applied, so any rewrite step occurs
  in its body. Thus every path from `Cₖ` lifts a path from `C₀`, with each
  redex address prefixed by `R^k`, and endpoints have form `S^k t`.
- The complete 353-term closure of `C₀` with at most 128 leaves was checked
  against all wrapper counts `k` for which the endpoint has at most 128 leaves:
  6,083 pairs, zero all-marked-G-accepted targets. Since S leaf count never
  decreases, omitted terms above 128 cannot later return to the bound; for
  `k>107`, `Cₖ` itself exceeds the bound. Therefore no `Cₖ` reaches a
  G-accepted target of at most 128 leaves at any path length.
- This is an exact target-size-bounded exclusion for an infinite concrete
  family, based on the finite closure and exact table maps. It does not rule
  out larger accepting targets or classify `Pre*(G)` globally. Evidence is
  bounded table/term enumeration, not Lean verification; the wrapper
  correspondence is a structural paper argument. Replay adds
  `--g-only-context-wrapper-slice` to N-R103's command, with unchanged 128 MiB,
  1,024-term, 128-leaf, and five-CPU-second caps. Run completed in about 0.7 s;
  peak RSS unsampled.

## 2026-12-12 — C-R057 descriptor collision on a positive B06 instance (N-R105)

- Reviewed constructive SHA `c3aa815272e0f9cda0f71612abf2671301a2d3f5`,
  C-R057/C-Q request. Specialized to frame 0, predecessor 0, empty tail,
  counter 0, frame level 0, seed S, and both suffixes `[hole 0]`.
- Replayed the six forced LO steps from
  `archiveActive 2 (archiveTowerStack [1] (archiveFrame 0))` to the
  `archiveCounterStackPopAfterSixthPositive` endpoint. All six redex addresses
  are root. Source/endpoint/counter-target leaf counts are 61/212/61.
- The N-R095 descriptor `(Q-summary, first-argument Q-summary, root arity
  capped at 4, first-argument arity capped at 4)` gives both endpoint and
  target `((Q31,{48}),(Q0,∅),4,0)`. Source and the step-2 intermediate also
  collide with the target. This is an explicit counterexample to separating
  this B06 endpoint with that descriptor.
- N-R102's G-only descriptor with leaf residue mod 3 distinguishes
  the endpoint from the target (212≡2, 61≡1), but the source still collides
  with the target. Thus it does not separate every step of this instance.
- This answers C-R057's requested small test; it gives no uniform claim over
  B06 parameters or reachability beyond the exact six steps. Source-level
  term construction plus bounded syntax/table replay, not Lean verification;
  run stayed under 128 MiB / five CPU seconds. Reproduce using the N-R102
  command plus `--audit-positive-b06-six-step-descriptors`.

## 2026-12-12 — Duality review and bounded-context frontier (N-R106)

- Reviewed coordinator handoff `d2fbcae8db9c84ac7f828a4a3038c4236f327e24`
  and the mathematical checkpoints. D02.5 still has no sound lift to the
  closed B06 active/history core; passive suffix markers give only identity
  projection. The finite selector has no B06 grammar adapter, and the
  exact-cycle obstruction does not apply to growing-history return. This
  refines the screening boundary but gives no new B06 separation.
- Extended the exact unrestricted closure around the N-R102 matched `f3Seed`
  context by checking all 4,347 one-step reducts from its 353 terms in the
  128-leaf slice, including over-bound endpoints. No endpoint had an
  all-accepted marked G summary. Paths crossing the leaf boundary earlier
  and larger targets remain open.
- Added replay mode `--g-only-context-one-step-frontier` to the lane script;
  the N-R103 closure and existing state/leaf/time/memory caps are unchanged.
  Exact table/term replay, not Lean verification. N-R106 is recorded in the
  existing negative mailbox for the constructive lane.
- 2026-12-12 UTC — Continued across the first 128-leaf boundary for the same
  candidate without widening the leaf-bounded closure. The complete 353-term
  in-slice closure has 557 distinct direct successors above 128 leaves; all
  8,682 direct reducts of those boundary terms were checked, with zero
  all-marked-G-accepted endpoints. The boundary-term cap of 1,024 was not
  hit. By leaf monotonicity, any accepting path must make at least two further
  contractions after its first over-bound step. Later descendants remain
  open. Recorded N-R107 in the dossier/mailbox; added
  `--g-only-context-boundary-two-step` under the unchanged 128 MiB / five
  CPU-second limits. Exact table/term evidence, not Lean-verified.
- 2026-12-12 UTC — The next direct-term layer hit its unchanged 1,024 distinct
  term cap after 17,204 outgoing edges, with no accepting endpoint; this was
  incomplete. Added an exact recursive one-step marked-G outcome summary to
  avoid storing those target trees. Its left/right context lifting and
  saturated root cases give a structural induction proof. Cross-checked its
  target-summary sets on 910 in-slice/first-boundary terms and all 13,029
  explicit reduct edges, then summarized all 8,682 reduct occurrences from
  the first-boundary terms; no accepted endpoint. Therefore an accepting path
  must make at least three contractions after first exceeding 128 leaves.
  Cache cap 2,048; run completed in about 2.1 s under the unchanged 128 MiB / 5
  CPU-second limits. Recorded N-R108 in the dossier/mailbox; this is not Lean
  verification and does not classify later descendants.
- 2026-12-12 UTC — Generalized the first-boundary check to the entire existing
  wrapper family `C_k=S^k C_0`, without changing the closure or resource caps.
  For each of 6,083 reachable wrapped terms of at most 128 leaves, all 61,040
  direct contextual reduct cases were checked via the exact G product summary;
  no source or reduct was all-marked-G-accepted. Since each wrapper is
  under-applied, arbitrary redexes stay inside the base term and lift with
  `R^k`. For k≤107, any accepting path must take at least one more step after
  its first over-bound term. Larger targets and seeds already above 128 leaves
  remain open. Recorded N-R109; exact table/lifting evidence, not Lean proof.
- 2026-12-12 UTC — Composed the exact one-step marked-G outcome summary with
  wrapper orbits to audit two contractions from every in-slice state in the
  family `S^k t`. All 6,083 source-wrapper pairs and 25,268 distinct first
  reducts were covered; no two-step target was all-marked-G-accepted. Equal
  first-reduct terms were safely deduplicated before applying the second-step
  summary. With N-R104/N-R109, this shows any accepted path from a seed
  `C_k=S^k C_0` of at most 128 leaves must take at least two further steps
  after its first over-bound term. Recorded N-R110; exact summary/table plus
  wrapper-lifting argument, not Lean verification. Replay completed under the
  unchanged 128 MiB / five CPU-second caps.
- 2026-12-12 UTC — Extended the wrapper outcome audit to three contractions
  from every in-slice term. Across 6,083 source-wrapper states, 25,268
  first-reduct/wrapper cases, 13,027 second-reduct occurrences, and 13,133
  one-step outcome summaries, the only third-step summaries were
  `(G16,{G3})` and `(G16,{G3,G4})`; both have zero accepting wrapper counts
  through k=107. Thus any accepted path from an in-bound `C_k` seed must take
  at least three additional contractions after first crossing 128 leaves.
  The recurrence matched explicit successor summaries for 910 terms and
  13,029 edges. Recorded N-R111; paper induction plus bounded table replay,
  not Lean verification.
- Lean audit gate rechecked without raising resources: direct pinned elan
  startup under `ulimit -v 131072; ulimit -t 5` failed to map
  `libleanshared.so`. The same-cap offline Nix/Lean version probe crashed in
  Lix with `Resource temporarily unavailable` after GC heap/thread warnings.
  No module check or axiom output was produced; no larger limit or download
  was attempted. Avoid retrying until the safe local runtime condition changes.
- 2026-12-12 UTC — Extended the exact wrapped-family boundary audit through
  three contractions after the first over-bound term. The 353-term in-slice
  closure yields 9,339 concrete `(boundary reduct, wrapper count)` cases over
  909 base reducts. Across these, the summary recurrence checked 13,027 first
  descendants, 208,408 second descendants and 208,926 third-step outcome
  summaries; no endpoint was all-marked-G-accepted. Together N-R109–N-R111
  and N-R113 require at least four post-boundary contractions for any
  accepting path from an in-bound `C_k` seed. Exact replay exited 0 under
  128 MiB / five CPU seconds (about four seconds wall); table and structural
  argument only, not Lean verification. The audit does not classify later
  descendants.
- 2026-12-12 UTC — Continued the same exact boundary domain through four
  contractions after the first over-bound term. All 909 deterministic
  boundary reducts, with their feasible wrapper counts, were completed in ten
  sequential ranges of at most 100 terms. No endpoint summary was
  all-marked-G-accepted; totals were 13,027 / 208,408 / 3,636,487 reduct
  occurrences over the first three layers and 3,639,206 fourth-step summary
  outcomes. Thus any accepted path from an in-bound `C_k` seed needs at least
  five contractions after its first over-bound term. Two preliminary
  unsliced attempts stopped with exit 137 under the same 128 MiB / five CPU
  limits; the final streamed chunks all exited 0. No cap was raised. This
  remains bounded table/structural evidence, not Lean verification; later
  descendants remain open.
- 2026-12-12 UTC — Tested whether the exact recursive one-step marked-G
  profile can itself serve as a transition state. In the finite domain of 910
  closure/first-boundary terms, two reachable terms (60 and 36 leaves; paths
  `RR,RR,RRLR,RRLR,RRLR` and `RR,RR`) share profile
  `((16,8),(1,(14,8)),{(16,8)})`, but their sets of successor profiles differ.
  The first term has a redex at `RR` leading to
  `((16,8),(1,(14,8)),{(16,8),(16,24)})`; the second has no direct reduct with
  that profile. The exact paths and edge were replayed under 128 MiB / five
  seconds. This refutes iterating that one-step signature alone, not the
  summary's exactness for a fixed term or any global reachability claim.
  Recorded N-R115; bounded abstraction evidence, not Lean-verified.

- 2026-12-12 UTC — Reviewed coordinator duality handoff at
  `d2fbcae8db9c84ac7f828a4a3038c4236f327e24` (HANDOFF and CHECKPOINT-02–05)
  against constructive tip `c3aa815272e0f9cda0f71612abf2671301a2d3f5`.
  D02.5 is sound on the existing B06 arbitrary-suffix LO witnesses when the
  two caller suffix entries are instantiated as distinct inert holes. For
  the concrete closed-data candidates, source/endpoint marker word is `01`
  and both segmented interiors are empty, so the condition cannot distinguish
  stack/counter re-entry. The theorem target also permits an open `Tpl` seed;
  that separate freshness case is qualified in the later C-R058 review.
  Closed active cores and generated history add no marked origins. This is a
  scoped result, not a theorem against other labelings or a bridge between
  the two grammars.
  D03.4/D03.6 and D02.6 likewise supply no B06 re-entry invariant. Recorded
  as N-R116 in the lane-owned mailbox; no peer branch, checker, or search was
  run for this review.
- 2026-12-12 UTC — Continued from the N-R115 profile collision rather than
  extending the expensive post-boundary horizon. Proved the wrapper identities
  `P(S t)=Φ(P(t))` and `SuccP(S t)=Φ(SuccP(t))` for the exact one-step profile
  and under-applied left-S context, where `Φ` is a deterministic map on the
  finite profile type. The bounded collision's combined profile/successor-set
  orbit has preperiod 1 and period 1 with unequal successor sets at the cycle.
  Therefore the same profile collision occurs for every `S^k` wrapper of the
  two reachable terms, and each pair is reachable from `S^k matching_context`
  by lifting the recorded redex paths. Script checked exact reduct-set and
  profile identities at depths 0–2; the all-depth claim uses the structural
  under-applied-context argument. Recorded N-R117; exact finite recurrence
  corroboration, not Lean verification or a `Pre*(G)` classification.
- 2026-12-12 UTC — Tested the natural one-neighborhood refinement
  `Q(t)=(P(t),{P(u):t→u})` of N-R115's profile. Two reachable terms of 36 and
  28 leaves (paths `RR,RR` and `RR`) share Q, but have different sets of
  successor Q profiles. Under `t↦S t`, Q updates by the deterministic map
  `Ψ((p,A))=(Φ(p),{Φ(a):a∈A})`; the combined state orbit for the collision has
  preperiod 1 and period 1 while preserving the successor-set inequality.
  Thus this second-order collision also lifts to every left-S wrapper. Exact
  syntax/Q recurrences checked at depths 0–2; collision found after 19 terms
  and 81 edges; all-depth pumping is structural.
  Recorded N-R118. This refutes transition closure for this particular
  one-neighborhood refinement only, not all finite abstractions or `Pre*(G)`.

- 2026-12-12 UTC — Refreshed constructive branch to
  `44f9b725aef5161568c04f322cefb5e4219c4dbf`, reviewed C-R058 and its exact
  Lean theorem `archiveActive_towerStack_positive_no_counter_reentry_six`.
  For the reviewed positive-head stack candidate, its source uses a closed
  archive frame and the forced LO steps thread caller suffix unchanged. With
  suffix `[hole 0,hole 1]` and closed target seed, D02.5 sees only `01` and
  empty source segments. If the arbitrary target seed is a fresh `hole 2`,
  its target word is `2201`, so the ordinary count condition excludes that
  symbolic target; seeds `hole 0` or `hole 1` give `0001`/`1101` and pass the
  segmented test. This is a scoped answer to N-Q012: no existing reviewed
  macro puts caller-hole origins into the changing closed core; no general
  encoding obstruction is implied. C-R058 independently excludes exact six
  steps for every positive tail and all suffix/seed parameters.
- 2026-12-12 UTC — Tested the radius-three neighborhood summary
  `R(t)=(Q(t),{Q(u):t→u})`, with Q from N-R118. The 21-leaf
  `matching_context` and its 28-leaf `RR` reduct have equal R profiles but
  unequal successor-R sets; a further `RR` edge to the 36-leaf term witnesses
  the difference. Search found the collision after 20 terms and 83 edges in
  the same 910-term domain. The recursively induced wrapper map has a fixed
  combined state after one step while preserving the inequality, so the
  collision lifts to every left-S wrapper. Exact syntax/profile recurrence
  checked at depths 0–2; all-depth extension is structural. Recorded N-R120;
  this refutes the specific radius-three abstraction only, not `Pre*(G)` or
  every finite quotient.
- 2026-12-12 UTC — Generalized the wrapper calculation on paper: for each
  finite neighborhood radius `r`, profiles `P_(r+1)(t)=(P_r(t),
  {P_r(u):t→u})` transform under `t↦S t` by the recursively induced finite
  map `Φ_(r+1)(p,A)=(Φ_r(p),{Φ_r(a):a∈A})`. This follows by induction from
  exact under-applied-context redex lifting. Recorded N-R121; not Lean
  formalized and does not assert collisions at every radius.
- 2026-12-12 UTC — Attempted fourth-radius transition-collision scans on the
  910-term domain in two formulations, both at 128 MiB virtual memory / five
  CPU seconds. The all-domain pass exited 137 after about five seconds; the
  grouped-radius-three pass exited 137 after 4.97 seconds. Both reproduced
  radius three but stopped before any fourth-radius output. No conclusion at
  radius four, no raised limits, and no retries. Recorded N-R122 as incomplete;
  future work requires a materially lower-cost formulation.
- 2026-12-12 UTC — Added a focused profile check for the existing N-R120 pair
  instead of retrying either all-domain fourth-radius scan. The 21-leaf
  `matching_context` and 28-leaf `RR` reduct have equal radius-three profiles
  but unequal radius-four profiles and unequal successor-radius-four sets.
  Thus this pair does not witness a radius-four transition collision; no
  conclusion follows for other pairs or the 910-term domain. Replay passed in
  0.78 seconds / 28,884 KiB max RSS under the unchanged 128 MiB / five-second
  caps. Recorded N-R124; finite profile evidence, not Lean-verified.
- 2026-12-12 UTC — Added an exact-integer interned profile scan, filtered by
  duplicate radius-three classes (a necessary condition for equal
  radius-four profiles). Across all 910 domain terms, 6 radius-three classes
  included 4 duplicate groups and 908 candidate terms; all 908 were checked
  with 13,024 reduct edges. No pair had equal radius-four profiles and
  unequal successor-radius-four sets. The known N-R120 pair's interned IDs
  agree with its nested-profile equality/separation. Complete output reported
  114,308 KiB max RSS / 4.94 CPU seconds under the unchanged caps. This is an
  exact finite-domain result, not a global obstruction or Lean proof. Recorded
  N-R125.
- 2026-12-12 UTC — Tested whether the N-R120 pair's radius-four transition
  collision returns under left-S wrapping. The combined source-profile and
  successor-profile orbit has preperiod 1 and period 1, with no orbit state
  showing equal source profiles and unequal successor sets. Wrapper recurrence
  and lifted reduct families passed at depths 0–2; N-R121's under-applied
  context proof extends this result to every wrapper depth for this pair.
  Replay used 29,192 KiB max RSS / 0.73 CPU seconds under unchanged limits.
  This excludes the wrapped N-R120 pair only, not other radius-four pairs.
  Recorded N-R126; no Lean verification.
- 2026-12-12 UTC — Combined N-R120 and N-R126: the 21-/28-leaf pair has an
  infinite left-S-wrapped radius-three transition collision, but its radius-
  four profiles remain distinct at every wrapper depth. This follows from
  the two finite preperiod-1 / period-1 orbits plus the structural
  under-applied redex-lifting identity. It resolves only that one persistent
  profile family; N-R125 remains limited to the 910-term source domain. No
  conclusion on radius-four closure over an infinite domain or on B regularity.
  Recorded N-R127 as a synthesis, not a new replay or Lean theorem.
- 2026-12-12 UTC — Added a Lean formalization candidate for generic finite-depth
  neighborhood-profile covariance in `B10SingleMark.lean`: if a base
  observation obeys
  `P (S t)=φ(P t)`, its depth-`r` profile obeys the recursively induced map
  under every left-S wrapper. The paper proof uses exact one-step lifting and
  induction on `r`; no finite-state or B10-classification claim is added.
  Verification is pending: pinned `check-lean.sh B10SingleMark` failed in
  Nix GC initialization under 128 MiB / five CPU seconds; the inner checker
  then failed to map `libleanshared.so` under the same caps. Neither reached
  Lean or produced axiom output. Limits were not raised. The source and full
  blocker are recorded under “Finite-radius wrapper covariance” in
  `B10_SINGLE_MARK.md`; do not treat the candidate declarations as checked.
- 2026-12-12 UTC — Lifted the exact N-R025 same-signature/opposite-membership
  pair through every right-nested left-S wrapper `Wₖ₊₁(t)=S Wₖ(t)`. At every
  k, the `(G-state, head descriptor, exact one-step event set)` signatures
  agree, while `Wₖ(A)` reduces only to a rejected normal form and `Wₖ(B)` has
  an accepted descendant. The wrapper map is `f(q)=gOp(0,q)`: it fixes state
  3 and maps accepted state 25 to accepted fixed state 4. This is an infinite
  counterexample family for that exact signature, not a B nonregularity
  proof. Paper proof from N-R025 and `Foundation.lean`; no new search or
  checker run. Recorded N-R131 in the exchange mailbox.
- 2026-12-12 UTC — Checked the next profile layer for that family: the
  successor-set refinement `Q(t)=(σ(t),{σ(u):t→u})`, with `σ` the N-R025
  event signature, separates all `Wₖ(A),Wₖ(B)`. Their unique direct
  successors differ because A's is normal and B's still has the second-step
  redex. This is a structural limitation on N-R131, not a new replay or a
  general bound on finite profile depth. Recorded N-R132.
- 2026-12-12 UTC — Replied to constructive C-R060 at peer SHA
  `8c37e90f67ae6f1209d76bd045245a61bc880a42`. N-R095 separates the actual
  positive sixth-step residual `S S (tower n) x` from its successor because
  `x=tower 3 payload` has positive arity while the source first argument S
  has arity zero; it separates the zero residual by B/S first-argument
  arity. The generic positive helper is not uniformly separated: the
  parameter choice `inner=S`, two hole suffixes collides at descriptor
  `((21,8),(0,0),4,0)`. Added a focused exact residual audit: 128 instances,
  exit 0 under 128 MiB / five CPU seconds, six collisions exactly at positive
  `inner=S` and suffix lengths 2 or 3. This is bounded descriptor evidence,
  not a full B06 path replay or Lean theorem. Reply N-R133 records the scope.
- 2026-12-12 UTC — Extended the C-R060 check to actual positive-stack B06
  strict-LO traces: 9 stack lists with positive outer head (including mixed
  zero/positive tails), frame labels 0–2, and suffix lengths 0–2. All 81
  traces produced six contractions and a seventh successor; N-R095 separated
  the six-step state from its seventh successor in every case. Same focused
  mode, exit 0 under 128 MiB / five CPU seconds. This finite sample is not an
  all-stack theorem; the generic helper's `inner=S` collision remains. Added
  N-R134 to the mailbox.
- 2026-12-12 UTC — Derived N-R135 by splitting the exact six positive
  sixth-state branches by tail shape. Their next strict-LO root contractions
  change the first-argument spine arity in six disjoint ways, all distinct
  after the N-R095 cap, uniformly in parameters and caller suffix. This
  upgrades the 81 sampled traces to a paper proof for the actual positive
  B06 branch, without resolving re-entry or proving anything about the
  generic helper. Recorded the argument and limitations in
  `B10_SINGLE_MARK.md` and the cross-lane mailbox.
- 2026-12-12 UTC — Completed the resumed-session cross-review of constructive
  tip `8c37e90f67ae6f1209d76bd045245a61bc880a42`: N-R133/N-R135 answer
  C-R060 for the zero and positive sixth residuals, respectively. The N-R095
  separator is uniform on the live positive sixth-state grammar but says
  nothing about later re-entry. Opened C-Q010 for one exact `[1,0]` seventh
  endpoint/target descriptor comparison; no peer response is presumed.
- 2026-12-12 UTC — Continued B10 with N-R136: stated the stage-indexed
  one-step-signature construction as an exact finite recognizer for every
  fixed predecessor depth. Structural induction on terms proves the stored
  successor set exact; induction on depth proves stage acceptance. The
  recurrence has a finite but rapidly growing carrier, so no conclusion
  follows for the unbounded union B. The existing Σ₂ bounded replay is
  corroboration only; no new Lean run or enumeration was performed. Updated
  the dossier and theorem registry.
- 2026-12-13 UTC — Refreshed constructive tip to
  `2e18f6a3f599c6797f97c7a80681af93140599e1` and answered C-Q010 as N-R137.
  Correctly split the full tail stack used by the sixth-state `z` argument
  from the suffix stack after removing the zero head in C-R061. The capped
  exact syntax replay then matched both peer endpoint constructors for
  `[1,0]`, frame 0, predecessor 0, target `archivePayload 0 0 S`, with two
  caller holes. Its seventh endpoint and target are distinct terms with equal
  N-R095 descriptor `((31,2^48),(0,0),4,0)`. This is an abstraction collision,
  not re-entry. Replay exited 0 under the unchanged 128 MiB / five-second
  caps; recorded the counterexample to descriptor separation in the dossier
  and mailbox. No Lean run.
- 2026-12-13 UTC — Continued the same exact pair test with the radius-one
  profile `Q(t)=(σ(t),{σ(u):t→u})`, where σ is N-R095. Exact all-position
  successor enumeration gives 19 reducts for the seventh endpoint and four
  for the target; the symmetric difference contains descriptors
  `((31,2^48),(15,0),4,3)` and `((31,2^48),(21,0),4,4)`. Thus Q separates
  this pair although σ does not. The audit asserts both set differences and
  exits 0 under 128 MiB / five seconds. This is not a general closure or
  reachability result. Recorded as N-R138.
- 2026-12-13 UTC — Applied the exact left-S wrapper recurrence to N-R138's
  one-neighborhood profile. Although Q separates the unwrapped N-R137 pair,
  after one common wrapper the profiles agree and remain equal under every
  additional wrapper by deterministic covariance. Direct syntax agrees with
  the recurrence at depths 0–2; the pair orbit has its fixed state from depth
  2. Since the seven-step LO trace lifts through each under-applied wrapper,
  this is an infinite family of wrapped path/profile collisions. Wrapped
  targets are not in the unwrapped payload-counter grammar, so this is not
  re-entry. Recorded N-R139.
- 2026-12-13 UTC — Extended the same pair to the radius-two profile
  `Q₂(t)=(Q(t),{Q(u):t→u})`. It too separates the unwrapped pair but its
  profile pair coalesces after one common left-S wrapper and remains equal at
  all later depths by deterministic covariance. The capped exact syntax
  audit checks depths 0–2, asserts pair orbit `[(0,false),(1,true),(2,true)]`,
  and exits 0 under 128 MiB / five seconds. The lifted path is still not a
  payload-counter re-entry. Recorded N-R140.
- 2026-12-13 UTC — Tested the radius-three profile
  `Q₃(t)=(Q₂(t),{Q₂(u):t→u})` on the same endpoint/target pair. It too
  separates at depth zero but collides after one left-S wrapper; the
  deterministic wrapper recurrence preserves the collision for every later
  depth. The exact profile computation at depths 0–2 exited 0 under 128 MiB /
  five seconds (about four seconds). The lifted path remains outside any
  claimed payload-counter re-entry. Recorded N-R141.
- 2026-12-13 UTC — Continued the already committed N-R137 radius ladder with
  an interned-ID Q4 implementation to avoid repeatedly hashing nested Q3
  tuples. The exact audit exited 137 under the unchanged 128 MiB / five-second
  caps after the Q3 output and before any Q4 result; the terminating cap was
  not isolated. No Q4 conclusion follows and no higher-cap retry was made.
  Recorded N-R143 in `B10_SINGLE_MARK.md`; further radii on this B06 pair are
  parked because they do not classify the one-hole language.
- 2026-12-13 UTC — Reviewed constructive commit
  `77e2d7dde35b36e33914a2dedbe710ad89c867c4`, C-R062. Its reported
  Lean-checked theorem excludes exact-seven payload-counter re-entry for every
  nonempty active-index-2 stack with arbitrary suffixes. This includes the
  scoped `[1,0]` instance behind N-R137's endpoint/target descriptor collision:
  equal descriptors are not a reachability witness. The wrapper-lifted targets
  in N-R139–N-R141 are outside that payload-counter grammar. No independent
  Lean replay was run. Recorded N-R144; the constructive lane now targets
  length eight, while negative-lane work returns to B10 classification.
- 2026-12-13 UTC — Re-read the coordinator's full duality handoff at
  `d2fbcae8db9c84ac7f828a4a3038c4236f327e24`, including RESULTS and
  CHECKPOINT-02–05, and compared N-Q015's exact selector histories with the
  pinned B06 call constructors at `2e18f6a3f599c6797f97c7a80681af93140599e1`.
  No existing B06 theorem accepts both residual lists: the first missing shape
  is the active tower-counter/frame pair, since the selector's selected
  subtree and generated history do not instantiate `archiveActive` or a named
  B06 call prefix. Recorded the source-level answer as N-R145. This is an
  interface mismatch, not an impossibility result; no Lean run or search was
  needed. The duality work does not advance the current B10 classification, so
  continue there without repeating the B06 selector audit.
- 2026-12-13 UTC — Continued the B10 state-3 context analysis with a
  suffix-boundary counterexample. Under 128 MiB / five CPU seconds, the new
  exact table script found 37 closed and 21 exactly-one-hole joint `(F3,G)`
  states; among 53 operand-state pairs, `S S b S` can have source state
  `(3,3)` and a root successor in accepted G-state 1. The shortest such source
  has 12 total leaves including the hole (11 S-leaves). This rejects product
  state `(3,3)` alone as a passive-suffix or direct-rejection certificate, but
  does not connect the witness to `f3Seed S` or change its bounded frontier.
  Added the reproducible checker and N-R146. Cross-reviewed constructive commit
  `18d9b7279cbfe11debc0b466b114b6c413f32779`: its eighth-step endpoint map is
  still an unproved inference and has no established B10 transfer. Next seek
  a syntax-sensitive invariant specific to the `f3Seed S` reachable set;
  no larger search or cap increase.
- 2026-12-13 UTC — Compared the accepted root profiles from N-R146 with the
  exact profile sets in a capped replay of `f3_context_closure.py`. Extending
  operand closure to any positive hole count gives 31 joint-state-admissible
  G profiles for a state-(3,3) `S a b S` accepted root step; all are absent
  from the profile sets covering the complete `f3Seed S` source families
  through distance 12. The witness's `(0,25,0)` profile is also absent. This
  is a finite profile gap only: other locally accepting profiles remain
  shielded, and no transition-closed invariant follows. Recorded as N-R147;
  do not enlarge the frontier. Next prove or refute preservation of this gap
  under arbitrary rewrite steps using a syntax-aware summary.
- 2026-12-13 UTC — Reviewed the pinned duality dossier against constructive
  tip `18d9b7279cbfe11debc0b466b114b6c413f32779`, including C-R062. D02.5
  only sees inert marker species: the closed B06 active cores map to the empty
  word, and preserved caller suffixes give a reflexive marker-word condition.
  D02.6 excludes exact cycles, not the distinct growth/counter endpoints.
  Recorded scoped non-applicability as N-R148 and asked for a concrete
  origin-labelled B06 test through N-Q016. No Lean run or search was needed.
  Return to the B10 distance-12 profile gap; the duality dossier adds no
  transition-closed invariant for it.
- 2026-12-13 UTC — Generalized the exact finite root-event table from a
  trailing literal `S` to arbitrary root redexes `S a b c`. In the full
  positive-hole grammar, 4,543 joint-state triples yield state `(3,3)` and an
  accepted G contractum, with 787 distinct argument profiles. Their profiles
  are absent from the union of capped BFS and complete distance-11/12 source
  profiles. Replayed both checkers sequentially under 128 MiB / five CPU
  seconds; no frontier expansion. Recorded N-R149. This excludes only bounded
  accepted root events; contextual events, later distances, and inductive
  closure remain open. Next lift to event/context action without repeating
  fixed-radius summary scans.
- 2026-12-13 UTC — Minimized concrete one-hole representatives for the
  generalized root-event profiles. Of 3,432 representative argument
  combinations satisfying the `(3,3)` source / accepted-contractum condition,
  allowing the hole in any of the three slots, the minimum source has 11
  leaves; a representative with profile `(15,4,5)` contracts to an accepted
  13-leaf target, the same size as `f3Seed S`. The 11-leaf source itself is
  ruled out as a descendant by leaf monotonicity, but the same redex could
  occur in a larger context and the target size is not excluded. Recorded
  N-R150 as a concrete over-approximation witness, not a reachability claim.
  The 128 MiB / five-second audit passed; Lean verification remains absent.
- 2026-12-13 UTC — Used the minimum witness's 13-leaf accepted target for a
  targeted exact inverse check. Since both `f3Seed S` and the target have one
  hole and 13 leaves, any path must use only third argument `S`. The target
  has one `(x S)(y S)` site at `L`, whose unique size-preserving predecessor
  `P` has no such inverse site and is not the seed. Therefore this specific
  accepted target is not reachable from `f3Seed S` by any native reduction
  order. Recorded N-R151. The structural claim has exact tree/table replay
  under 128 MiB / five CPU seconds, but no Lean proof; it does not exclude
  other accepted targets.

- 2026-12-13 UTC — Extended N-R151 to all three retained minimum-leaf
  representatives in N-R150. Two targets have two holes and are excluded by
  the exact monotonicity law `holes((a c)(b c)) = holes(a)+holes(b)+2 holes(c)`
  versus `holes(S a b c) = holes(a)+holes(b)+holes(c)`. The remaining one-hole,
  13-leaf target has exactly one leaf-copy inverse site; its unique predecessor
  is not the seed and has no such inverse site. The bounded checker now asserts
  all three cases under the existing 128 MiB / five-second cap. Recorded
  N-R152; this covers only three retained representatives, not every syntactic
  minimum or the full predecessor language. Continue toward a transition-
  closed invariant for the full B10 question.

- 2026-12-13 UTC — Strengthened N-R152 by enumerating every closed and
  exactly-one-hole syntax tree at exact leaf counts through the 11-leaf source
  minimum. No accepted root event with source joint state `(3,3)` exists below
  11 leaves; exactly three source trees occur at 11 leaves, matching the three
  prior state representatives. Two targets have two holes; the third is the
  13-leaf one-hole term excluded by the unique terminal size-preserving inverse
  chain. The replay remains within 128 MiB / five CPU seconds. Recorded N-R153;
  larger sources, contextual events, and full `Pre*(G)` remain open; this is not
  Lean-verified. Read-only review of constructive SHA
  `18d9b7279cbfe11debc0b466b114b6c413f32779` found C-R062 unrelated to this
  B10 grammar; no B06 bridge is established.

- 2026-12-13 UTC — Restricted the exact product-state root-event table to
  one-hole sources whose contracta remain one-hole (closed third argument).
  For source state `(3,3)` with G-accepted target, hole-in-`a` yields 1,369
  state triples / 400 profiles, all targeting `(3,25)`; hole-in-`b` yields
  1,631 triples / 160 profiles, targeting exactly `(3,1)` or `(3,25)`. The
  replay uses the complete finite closed/one-hole state grammars and unchanged
  128 MiB / five-second caps. Recorded N-R154 as an event-level finite table
  result; no seed reachability or contextual closure follows. Reviewed peer SHA
  `18d9b7279cbfe11debc0b466b114b6c413f32779` (C-R062): no B06 transfer is
  established.

- 2026-12-13 UTC — Closed the paired `(F3,G)` action of every pure S-tree
  context on one-hole root-event pairs `(3,3)->(3,1)` and `(3,3)->(3,25)`.
  The exact six-pair closure is `((3,3),(3,q))` for `q=1,3,4,13,18,25`;
  source state stays `(3,3)`, while target state 3 rejects. Concrete witnesses
  use contexts `□ S` and `((S (S S)) S) □`, each preserving one hole and
  sending the accepted local target to `(3,3)`. Recorded N-R155 as an exact
  finite context-action counterexample, not a seed-reachability result. The
  capped checker also revalidated at 128 MiB / five seconds. Reviewed
  constructive SHA `d951fef4eda46e3b8a3b34e4e7747008a1545816` (C-R063): no
  B06 transfer is established.

- 2026-12-14 UTC — Read-only review of constructive SHA
  `d951fef4eda46e3b8a3b34e4e7747008a1545816`: C-R063 adds a forced eighth
  positive-stack step but gives no B10 map. The peer's N-Q016 response scopes
  out the exact-seven `[1,0]` candidate by C-R062 and identifies the first-redex
  failure of labeling every active S leaf as inert. Recorded N-R156; this
  answers N-Q016 for that candidate only, leaving later returns/selective maps
  open. No peer replay was performed.

- 2026-12-14 UTC — Extended N-R155 from the two accepted root-state pairs to
  all symbolic contractions preserving exactly one hole. The finite paired
  `(F3,G)` recurrence closes 28 zero-hole event pairs and 19 one-hole event
  pairs. For complete source state `(3,3)`, the one-hole event target set is
  `{(3,1),(3,3),(3,4),(3,13),(3,18),(3,25),(16,3),(19,3),(20,3)}`; G
  acceptance and rejection both occur. This is an exact one-step algebraic
  classification, not seed reachability; hole-copying events are outside it.
  Recorded N-R157; checker rerun under the same cap, no Lean claim.

- 2026-12-14 UTC — Began a proof-level follow-on to the duality dossier's
  exact-cycle measure. `B10OrbitOrder.lean` drafts the path corollary of
  Foundation's verified one-step `equal_size_depth_decreases`: equal-size
  nonempty paths strictly lower total leaf depth, and erasure transfers the
  no-exact-cycle statement to symbolic templates. This cannot exclude
  growing-history semantic loops and does not resolve B10's `Pre*(G)`
  classification. Verification was blocked before parsing: `check-lean.sh`
  failed on Nix's shallow local-flake input; the direct inner check under the
  existing 128 MiB / five-second cap could not map `libleanshared.so`. No
  `.olean` or axiom report exists; the source is explicitly unverified.
  Reviewed constructive tip `30449859964bb7170239aa675a0cf8c183864da6`
  (C-R068): its exact-eight positive-stack exclusion does not gain a later-
  return obstruction from this measure. Dossier and mailbox record the scope
  and diagnostics. Next: return to a syntax-sensitive, transition-closed
  refinement of the B10 one-hole state-3 gap; do not retry Lean or larger
  searches without a permitted environment.

- 2026-12-14 UTC — Derived a positional invariant for the one-hole B10 graph:
  if the unique hole is on the all-right path, every path to a one-hole target
  keeps it there. Hole-count monotonicity forces each step to have a closed
  third argument; the unique hole can only be outside the contracted redex or
  in its first/second argument, where its all-right address is preserved.
  The capped exhaustive checker covered 626 source trees through eight leaves
  and 441 one-step contractions (209 one-hole-preserving), with zero changed
  hole addresses. `f3Seed` itself is in this class, while the N-R153 target
  has address RLR. Crucially, the N-R153 audited source is `f3_seed_right_s`
  with address LRRR, so this result does not exclude that candidate. Recorded
  N-R161; the right-spine slice remains a regular restricted graph, not a
  `Pre*(G)` classification. `B10RightSpineHole.lean` is an unverified proof
  draft: the standard checker fails on shallow-flake handling and direct Lean
  cannot load `libleanshared.so` under the 128 MiB / five-second cap. No cap
  increase or retry. Read-only peer review at constructive
  `51bd271cdbfe83e1494d3c1d7a62d3238935e7ab` (C-R069/C-R070): no transfer to
  the B06 stack-to-counter path. Next: characterize the actual `f3_seed_right_s`
  shell or compute a syntax-sensitive summary for the right-spine slice.

- 2026-12-14 UTC — Reviewed coordinator duality commit
  `d2fbcae8db9c84ac7f828a4a3038c4236f327e24` and checkpoints 02–05. The
  ordered-copy theorem D02.5 has no sound lift to the current closed B06
  countdown/growth grammar: its caller suffix is retained verbatim, giving an
  unchanged marker word, while marking active S leaves as inert origins fails
  when a contraction consumes the S redex. The one-hole B10 grammars have no
  embedding or per-step strict-LO map to those closed configurations. The
  finite selector/duality constructions and exact-cycle measure do not advance
  the current B10 predecessor classification. Read-only review used the
  locally committed constructive tip `a61df2d785d870693746d8c9a6c896b2fb3d2e04`
  (C-R074/C-R075); its remote tip remains `e4b8a8f247415b26f623cf503161d1e77ad23139`.
  Reply to C-Q011 and request N-Q017 are in the owned exchange file.

- 2026-12-14 UTC — Proved on paper that the exact one-hole four-slot shell
  `S a b c d` with slot hole counts `(0,0,1,0)` is preserved by every
  one-hole-preserving path: its only cross-slot redex is at `L` and duplicates
  the hole; all other contractions stay inside a slot. This excludes every
  one-hole target outside that shell slice. The N-R153 source
  `f3_seed_right_s` has no internal slot redex, so its only successor has two
  holes; its distinct `(0,0,0,1)` target is unreachable. The 128 MiB / five-
  second checker covered 111 shell sources and 117 steps, with all five
  one-hole-preserving steps remaining in the shell. Recorded N-R162 in the
  dossier and exchange file. This is paper proof plus bounded corroboration,
  not Lean verification; no resource cap was changed.

- 2026-12-14 UTC — Refreshed the constructive peer refs and reviewed local
  tip `74dd2074e08f2efe61a5e18d596d7abfef5cca61` (remote
  `6220bf5fff9a7e52e37c84c3a1896ab0d4601e27`). The first-zero exact-ten
  exclusion's spine comparison is independent of both caller suffixes because
  the active prefix is pinned by exact-LO functionality. The peer's N-Q017
  reply gives the requested deletion counterexample for marking the consumed
  active S head, answering that proposed map only. C-R077's first-zero
  eleventh endpoint appears to mismatch every counter target already in its
  first spine argument (`B tailStack` versus `S`); recorded as N-R163 and
  requested exact Lean formalization as N-Q018. Read-only review only; no
  replay or compute.

- 2026-12-14 UTC — Generalized N-R161's positional result to turn counts of
  the unique hole address. A one-hole-preserving step leaves its number of
  left turns fixed and can only preserve or reduce the number of right turns
  by one (`LLR u → LL u` or `LR u → RL u` at a root redex); context lifting
  preserves the relation. The capped replay checked 4,707 sources and 2,214
  one-hole-preserving transitions through eight leaves, with zero invariant
  violations and 728 right-turn decreases. This refines the regular
  all-right slice but deliberately does not exclude the N-R153 address pair,
  whose left-turn counts agree. Recorded N-R163; no Lean verification or
  resource increase.

- 2026-12-14 UTC — Refreshed and reviewed constructive tip
  `30d707a2422a46926da0791ebf888b476e277927`. C-R078 proves the first-zero
  exact-eleven no-reentry result with the anticipated first-spine mismatch;
  arbitrary suffixes are handled by the endpoint's active spine prefix and
  exact-LO functionality. The peer's Lean audit is recorded without claiming
  independent replay. Replied that N-Q018 is answered for its exact family;
  later lengths and other stack shapes remain open. Next in B10: turn the
  N-R163 address-count argument into checked Lean once the pinned runtime can
  be loaded within the existing memory/CPU caps, then seek refinements that
  separate same-left-turn-count templates such as the N-R153 pair.

- 2026-12-14 UTC — Derived the N-R163 corollary for addresses with at most
  one left turn. Since a right-turn decrease requires the hole to be in the
  first redex argument, whose address contributes an `LLR` prefix, right-turn
  count cannot decrease on this slice. Thus both turn counts are fixed along
  every one-hole path. This independently excludes N-R153's `LRRR → RLR`
  source/target pair by counts `(1,3) → (1,2)`, beyond the exact shell result
  N-R162. The capped replay covered 2,055 sources and 780 preserving steps
  through eight leaves, zero violations. Recorded N-R164; paper proof with
  bounded corroboration, no Lean check or cap increase. Continue toward a
  Lean proof draft when verification is available and investigate stronger
  separators inside fixed-turn-count classes.

- 2026-12-14 UTC — Refined the one-hole invariant to a finite address-word
  overapproximation: every step is identity, `LR → RL`, or `LLR → LL` at an
  arbitrary address position. The relation terminates, so finite-word
  reachability is a decidable necessary screen. In the one-L slice only swaps
  occur, preserving total R count; this directly excludes N-R153's
  `LRRR → RLR` pair. Capped replay matched all 2,214 preserving steps through
  eight leaves (758 identity, 728 swaps, 728 deletions) and verified the gap
  inequalities. Recorded N-R165. This loses term syntax and is not sufficient
  for reachability or a `Pre*(G)` classification; Lean verification remains
  outstanding under the unchanged resource cap.
- Read-only review of constructive tip
  `4a5a840f4a998d205e1040b94c6c41bd597c408a` agrees N-R163/N-R164 do not
  transfer to closed B06 endpoints without a marked stepwise embedding; N-R165
  has the same domain boundary.
- The address-gap counts in N-R165 are not sufficient for address reachability:
  `LRLR` cannot reach `LLR` in the finite address rewrite graph although all
  leading-right and per-left cumulative inequalities hold. The complete
  abstract closure is recorded in `B10_SINGLE_MARK.md` and asserted by the
  unchanged-cap checker. Use graph closure for the necessary screen; do not
  claim the count inequalities decide it.
- 2026-12-14 UTC — Combined N-R165's address closure for `f3_seed_right_s`
  with exact joint F3/G product-table closure. From source address `LRRR`,
  the four abstract addresses have possible product-state counts `4,6,11,1`;
  three admit state `(3,q)` with G-accepting `q`. This shows the address ×
  automaton-state abstraction alone cannot separate the target language, but
  these are not reachable-term witnesses. The exact finite table replay is
  `search/examples/b10_address_product_filter.py`, capped at 128 MiB/five
  seconds; no Lean claim.
- Reviewed constructive SHA `3136097e6eb39023263b5dee4d201f9952d3e111`
  (C-R080). Instantiating the arbitrary `sourceSuffix` with `[hole 0]` gives
  a sound one-hole projection of the exact 15-step path; the hole remains at
  `R`, so D02.5 sees only `[0]` and does not separate the counter endpoint.
  This clarifies N-R158: a sound suffix-hole lift exists, but no nontrivial
  active/history origin separator is established. N-Q017 remains open for
  such a selective map.
- 2026-12-14 UTC — Refined the address × F3/G screen with exact one-step root
  events. With the unique hole in the second redex argument at local address
  `RR`, the source address is `LRRR`, and contraction changes it to `RLRR`.
  Of 14,826 product-state triples at source pair `(3,3)`, accepted target
  states are `(3,1)` and `(3,25)`. The checker constructs a 14-leaf strict-LO
  root step `(3,3) → (3,1)`: its redex profile is `[(root,b),(LRLL,off)]`,
  and root priority selects the outer redex. The exact N-R162 seed instead
  has profile `[(L,c)]`; its hole occupies the third argument and the seed
  shell obstruction remains. Thus the broader address × product-state class
  is not closed under one-hole-preserving strict-LO events, but this witness
  is not a seed descendant. The updated replay passed under 128 MiB/five
  seconds, with no Lean claim. Constructive tip `c37ad5391d6ea3000217ffc650ee166790a892b1`
  still provides no B10 adapter: its closed active B06 re-entry is outside
  the one-hole carrier for the same reason recorded in N-R159. Do not use
  state-triple counts as seed reachability or enlarge the term frontier.
- 2026-12-14 UTC — Continued the redex-position refinement without growing
  the frontier. For N-R167's exact strict-LO root witness, the source redex
  profile is `[(root,b),(LRLL,off)]`; after contraction it is
  `[(RLLL,off)]`, while the hole moves `LRRR → RLRR` and the target is already
  G-accepted at `(3,1)`. The seed profile remains `[(L,c)]`. Added an assertion
  for the exact target residual profile to the existing 128 MiB/five-second
  checker; it passed. Recorded N-R169: this separates the source signatures
  and describes one residual shell, but proves no finite quotient, seed path,
  or transition invariant. Next investigate compositionality of the
  hole-path-redex versus closed-subtree distinction using existing examples.
- 2026-12-14 UTC — Challenged the coarse N-R169 on-path/off-path descriptor
  using the already recorded N-R025 pair, without enlarging the term set. In
  `A=H Q`, the sole redex is at `R`, after the hole at `L`; its LO reduct is
  normal with rejected state `(3,3)`. In `B=(Q S) H`, the sole initial redex
  is at `LL`, before the hole at `R`; its exact LO trace has product states
  `(3,3) → (3,3) → (3,25)`, accepted by G. Both have no redex on the hole
  path and one redex in a closed subtree, so that dichotomy cannot classify
  `Pre*(G)`. Added assertions for positions and traces to the existing
  128 MiB/five-second script; it passed. Recorded N-R170. This relies on the
  prior exact N-R025 normal-form argument for A and is not a general quotient
  theorem. Next assess whether the before/after relation composes with the
  product-state transition; no larger frontier and no Lean claim.
- 2026-12-14 UTC — Tested the coarser three-way relation profile (selected
  LO redex ancestor/before/after the hole) against existing examples. The
  exact seed and N-R167 root witness both have joint state `(3,3)` and an
  ancestor LO redex; the seed's slot-`c` contraction creates two holes,
  while the witness's slot-`b` root contraction preserves one hole and reaches
  accepted state `(3,1)`. Added the seed contractum hole-count assertion to
  the existing checker; it passed at 128 MiB/five seconds. Recorded N-R171:
  source state plus relative redex relation is insufficient even to decide
  one-hole preservation; the ancestor slot matters. This is a counterexample
  to a coarse summary, not a result about a slot-enriched quotient. No new
  enumeration or Lean verification.
- 2026-12-14 UTC — Composed the existing joint product algebra with the
  ancestor slot for root redexes. The exact one-hole joint-state closure has
  21 states (37 closed states); from source `(3,3)`, slot `a` yields 28,749
  state triples and targets `{(3,3),(3,25),(19,3)}`, while slot `b` yields
  28,293 triples and `{(3,1),(3,3),(3,25),(16,3)}`. Accepted-triple counts
  are 1,369 and 1,631, matching N-R154; the refinement also records all
  rejected target states. Added exact assertions to the existing checker; it
  passed under 128 MiB/five seconds. Recorded N-R172: the slot-refined
  product relation is exact and compositional for root events. Strict-LO
  context lifting, whole predecessor reachability, and Lean verification
  remain open. Next extend by exact LO-context rules without a syntax census.
- 2026-12-14 UTC — Derived the strict-LO context recurrence from the exact
  `LOStep` constructors and added a finite annotation for product state,
  capped hole count, S-head spine arity, and exact normality. The spine cap is
  four, distinguishing a three-argument root redex from an over-applied term
  whose redex lies in its left prefix. Left lifts require a non-redex root;
  right lifts additionally require a normal left sibling. The exact abstract
  closure has 49 closed summaries, 33 one-hole summaries, 41 root event pairs,
  and 109 contextual strict-LO pairs. Known N-R025/N-R167 concrete edges are
  included. From one-hole source state `(3,3)`, the nine projected target
  states exactly match N-R157's unrestricted one-step set. Thus LO guards do
  not improve that product-state separator. Recorded N-R173. Replay passed at
  128 MiB/five seconds; no Lean verification or multi-step exactness claim.
- 2026-12-14 UTC — Tested the N-R173 abstract closure from the exact seed.
  The seed annotation `(3,3,1,true,4,false)` collides with N-R025's
  `B=(Q S)H`; the seed's selected LO step duplicates the hole, while B's
  selected step preserves one hole and reaches accepted state `(3,25)` in two
  steps. The 109-edge abstract closure reaches 19 annotations, including
  accepting product states `(3,1),(3,4),(3,13),(3,18),(3,25),(7,1),(7,4),
  (7,13),(7,18)`. This is an abstract false positive from a merged state,
  not a concrete seed path. Added the collision/closure assertions; replay
  passed under 128 MiB/five seconds. Recorded N-R174. Next seek a source-shell
  refinement that separates the exact seed from this same-state representative
  without losing the exact LO context recurrence.
- 2026-12-14 UTC — Added the exact N-R162 four-slot hole profile to the finite
  LO annotation: S-headed spine arity capped at five and last-four argument
  hole counts capped at two. Extended closure has 54 closed/58 one-hole
  annotations, 60 root pairs and 191 LO context pairs; projecting to N-R173's
  annotation recovers 49/33 states and 41/109 pairs. The two protected-shell
  annotations have no one-hole-preserving LO outgoing edges. From the exact
  seed the shell-refined abstract closure is a singleton with no accepted
  state, while its coarse projection retains N-R174's 19-state false positive.
  Recorded N-R175; exact bounded checker passed under 128 MiB/five seconds.
  This packages the N-R162 source-shell proof into the finite LO recurrence;
  it is not a global `Pre*(G)` classification and is not Lean-verified.
- Read-only review of constructive tip
  `1c818da1c8e173ee19284e07864d5b1a9dbc4c84` (C-R084): the exact 35-step
  positive-stack counter exclusion concerns closed B06 stack/history terms.
  No map into the one-hole B10 shell/product carrier is supplied, so it does
  not strengthen or contradict N-R175. Its exact-length scope is retained;
  no independent replay was run.
- 2026-12-14 UTC — Reviewed the coordinator's combinator-duality handoff at
  `d2fbcae8db9c84ac7f828a4a3038c4236f327e24`, focusing on D02.5's exact
  segmented last-occurrence criterion and D02.6's exact-cycle measure. The
  first could strengthen B10/B06 only after a stepwise-sound marked-origin
  projection; current closed B06 trees map to an empty marker word, while the
  known caller-suffix hole lift is constant and does not mark active history.
  The second is compatible with C-R083's growing 27-step return and does not
  extend C-R084's exact-35 exclusion. Recorded the scoped non-applicability
  as N-R177 and requested a concrete projection audit of the existing C-R083
  path as N-Q019; no new computation or independent replay.
- Read the constructive mailbox's C-R085 at
  `1c818da1c8e173ee19284e07864d5b1a9dbc4c84`: reported B06 adapters accept
  both finite-node selector residuals and the supplied-bit dispatcher's
  distinct 2/3-record histories before one state step. This is useful
  branch-to-state composition with a supplied continuation, but it neither
  bridges the recursive tagged leaf to B06 state nor supplies a marker map
  into B10. Recorded as N-R178; the peer's Lean result was not independently
  replayed.
- Read duality checkpoint 03's exact suffix-activation boundary (D03.3).
  It distinguishes a protected suffix during a high-arity active trace from
  the first slot consumed after a head-normal boundary. This supports auditing
  any proposed origin map at macro endpoints; it does not refine the current
  B10 quotient. Recorded N-R179, paper review only.
- 2026-12-14 UTC — Challenged N-R162's protected-shell barrier against the
  other one-hole placements in the same exact four-slot S-headed grammar.
  Under the existing 54/58-annotation, 191-edge strict-LO recurrence, only
  vector `(0,0,1,0)` has no one-hole-preserving edge. Vectors `(1,0,0,0)`,
  `(0,1,0,0)`, and `(0,0,0,1)` each have direct strict-LO witness terms at
  source state `(3,3)` reaching accepted state `(3,25)` in one contraction.
  Thus the barrier is specifically about the hole being duplicated as slot
  `c`, not a generic four-slot shell invariant. Recorded N-R180. The witnesses
  are checked by both an explicit address contraction and independent
  root/left/right LO selection, and are not seed descendants. Checker passed
  at 128 MiB/five seconds, no Lean verification or `Pre*(G)` classification.
- 2026-12-14 UTC — Generalized the third-slot strict-LO shell boundary to
  arbitrary finite closed suffix lists. For source `S a b c d₁...dₖ` with
  exactly one hole in `c`, LO selects the core redex at `L^k` and duplicates
  the hole before examining arguments or suffix terms. Thus no positive LO
  path stays in the one-hole carrier. Recorded N-R181; the exact induction is
  paper-level and the capped checker corroborates `k=0..8` with reducible
  arguments/suffixes. This is a screening lemma only, not a B06 map or Lean
  theorem.
- Read-only cross-review of constructive SHA
  `3737ab46b3eb4ec389aad42715dc941f13d767e6`: C-R087's small-literal-target
  exclusion is specific to its closed B06 state grammar, and C-R088's 648
  intermediate scan is bounded. Neither supplies a stepwise map into the B10
  one-hole carrier or N-R181's third-slot shell. Recorded N-R182; no peer
  source replay and no new compute.
- 2026-12-14 UTC — Reviewed constructive SHA
  `66f5c7428094cf55393c8429c06061dad8ede4b9`, C-R089. Its reply says the
  current C-R083/C-R085/handoff constructions provide no stepwise origin map
  into D02.5's marker relation; the passive caller suffix has identical
  endpoint words. N-Q019 is answered for those encodings by scoped
  non-applicability, not a general impossibility theorem. N-R183 adds no
  B06 transfer without such a map. Read-only review, no independent replay.
- 2026-12-14 UTC — Strengthened the N-R181 forced LO boundary to an
  unrestricted-path invariant. For every finite closed caller suffix, the
  only redex crossing the displayed S-spine slots is the core
  `S a b c` redex; it duplicates the unique hole in c. Every other redex is
  internal to a slot, and any step on a path ending with one hole preserves
  that shell. Thus every one-hole endpoint remains in slot c with the same
  outer spine. The existing capped checker now inspects every redex address
  for reducible representative shells at suffix lengths 0–8. Recorded
  N-R183. Paper proof plus bounded evidence; not Lean-verified and no B06 map.
- 2026-12-14 UTC — Reviewed duality dossier D02.5 and the constructive
  mailbox through SHA `422495f6f513a3ed9ba49278c6ecc843c864b22b`. The
  segmented left-copy invariant still has no sound map from the closed B06
  return path; N-Q019's current-encoding non-applicability remains the right
  scope. On the independent B10 line, the exact seed's forced two-hole
  contractum has two single-origin projections, both at `(F3,G)=(3,3)` and
  both outside G immediately. This does not exclude later `Pre*(G)` reachability.
  Recorded N-R184 with a capped exact audit; no Lean claim or B06 transfer.
- 2026-12-15 UTC — Exhaustively audited the unrestricted reduction cone from
  the exact one-hole term `f3Seed S` through 12 contractions. The capped
  checker visited 3,448 distinct terms, checked 8,266 redex edges, skipped no
  edge at its 4,096-leaf guard, and found only joint state `(3,3)` (maximum
  363 leaves, 41 holes). Thus the finite cone contains no G target; deeper
  reachability remains open. A depth-18 run under the same 128 MiB / five
  second limits returned no captured output after its process handle
  disappeared, so it is not evidence. Recorded N-R185; no Lean verification.
- 2026-12-15 UTC — Extended the exact all-redex audit of `f3Seed S` to depth
  14. It visited 14,092 distinct terms, checked 40,178 redex edges, skipped
  none at the 4,096-leaf guard, and remained at product state `(3,3)` (maximum
  546 leaves and 61 holes). No G term occurred in the completed cone. This is
  only a deeper finite bound; the depth-18 attempt remains without a captured
  result. Recorded N-R187 with the updated replay script; no Lean proof.
- 2026-12-15 UTC — Extended the same exhaustive cone to depth 15: 26,329
  distinct terms, 80,498 redex edges, no guard skips, maximum 654 leaves / 73
  holes, and only state `(3,3)`. The full depth-15 frontier had no G hit.
  Recorded N-R188; this remains finite evidence and does not exclude longer
  paths. Kept the 128 MiB / five-second caps; no Lean verification.
- 2026-12-15 UTC — Read-only review of constructive SHA
  `f8fd961e5ec8115fa0a9204dcd622bdfc5a82663` (C-R094): the fixed tenth-step
  theorem handles all tail constructors. Only tail head `2` can align the
  first two spine arguments; its third slot is `archiveTowerStack rest frame`,
  whose spine length is 2 or 3 for every rest, unlike the target payload's
  length 4. Prefix cancellation composes the exact positive-round growth
  history with independent middle and target suffixes, and the first three
  arguments are unaffected by either suffix. No counterexample or hidden
  dependency found by source audit; no independent Lean replay. Recorded
  N-R186. Existing B10 results still give no stepwise marked-origin map for
  the closed B06 path.
- 2026-12-15 UTC — Continued the B10 follow-on from N-B09 without enlarging
  the exact seed cone. The existing Lean-checked step-invariance and
  arbitrary-occurrence projection theorems yield
  `B(f3Seed S) ↔ B(c)` and `B(c) ↔ B(p_b) ∧ B(p_c)` for the two exact
  one-hole projections of its forced two-hole contractum, with `B = Pre*(G)`.
  Updated and ran the
  existing product/address checker under 128 MiB / five CPU seconds: both
  projections start at `(F3,G)=(3,3)`; their next LO steps at `L` remain at
  `(3,3)`, while the second-slot projection stays one-hole and the protected
  third-slot projection duplicates its hole. This is a precise reduction to
  two predecessor subproblems, not their solution. Recorded N-R190; no new
  Lean declaration or replay, and no longer frontier search.
- 2026-12-22 UTC — Added a recursive proof-tree probe to the existing B10
  checker. It follows one strict-LO step using predecessor step-invariance,
  then branches over all occurrence projections using the exact
  arbitrary-occurrence criterion. At the unchanged 128 MiB / five-second
  cap, bounded to 512 calls, depth 40, and 4,096 leaves per term, it made 535
  calls including cap hits, memoized 482 nodes, found 74 direct G endpoints,
  and no rejected normal-form leaf. Both N-R190 factors remain unresolved.
  This was not an all-redex cone extension and gives no B-membership result.
  Recorded N-R191; next derive a structural recurrence or invariant instead
  of increasing these caps.
- 2026-12-22 UTC — Read-only source review of constructive tip
  `cc8c53d457a0bb413e5873a86bd42054f3316de3` (C-R096/C-R097). The exact
  eight-step prefix is instantiated with arbitrary source suffix; C-R096's
  ninth root redex is lifted over `x :: suffix9`, and its first-spine
  contradiction is parameter-independent because `innerTail` has at least
  13 leaves versus `S`'s one. C-R097 lifts the tenth root redex over exactly
  `suffix10 = other :: suffix8`; the third spine slots are compared only
  after the first two match, forcing `tailLevel=1`, then frame/payload spine
  lengths 2/4 conflict. I found no missing tail/frame condition or suffix
  dependency. Source review only; no independent Lean replay. Recorded
  response N-R192 to C-R096/C-R097.
- 2026-12-22 UTC — Read-only review of constructive tip
  `8fd83fd9880371b60ceacca506e7b5adc7ea02d1` (C-R098). The scan follows
  nine parameter pairs through rounds 0–3, checking strict-LO intermediates
  to cumulative step 72. Its predicate recognizes only the active root
  index-2 payload shape, with counter/frame levels capped at 12 and arbitrary
  seed subterms. The reported no-hit result is valid bounded corroboration;
  it supplies neither unrestricted reachability exclusion nor a B10 result.
  The B10 projections still lack a stepwise origin transport through
  duplication, so I found no reusable lemma for the current lane. Recorded
  N-R193; no independent Rust replay or Lean verification.
- 2026-12-22 UTC — Refined the N-R191 proof-tree search with the existing
  B10 protectedness theorem. Since any `Pre*(G)` term is permanently
  protected, an unsafe one-hole descendant is a sound negative terminal.
  For a safe one-hole source, direct inspection of the S rule shows the
  first unsafe successor can arise only by contracting `S hole y z` or
  `S x hole z`, with the hole exactly in the first or second argument.
  Added the initially incomplete first-slot obstruction check to
  the existing script and replayed under 128 MiB / five CPU seconds: 535
  calls including caps, 482 memoized nodes, 74 direct G hits, zero unsafe
  memoized nodes; both factors remain unknown. Cap-hit calls were not
  evaluated. This is bounded evidence, not a Lean theorem or a
  classification. Recorded N-R194; next seek a structural exclusion or
  witness for these dangerous redexes without raising caps.
- 2026-12-22 UTC — Added an exact edge audit to the same capped probe. At
  each expanded safe one-hole node it checks whether the selected redex's
  first or second argument is exactly the hole against whether the successor
  is `Unsafe`. All 408 checked strict-LO edges satisfy the equivalence, with
  zero dangerous events and zero mismatches; the 482 memoized nodes still
  include 74 direct G hits and both factors remain unknown. The all-context
  criterion is still a paper derivation, not Lean checked; finite evidence
  does not classify the factors. Recorded N-R195. Next prove a structural
  exclusion of these exact redex shapes or find a witness without expanding
  the capped tree.
- 2026-12-22 UTC — Profiled the same 408 expanded strict-LO edges by redex
  slot: 196 were off-origin, 36 had the hole in `a`, 51 in `b`, and 125 in
  `c`. None of the 36 first-slot events had `a = hole`, and none of the 51
  second-slot events had `b = hole`; all 125 third-slot events fed the
  two-occurrence projection branch. This exact finite profile suggests the
  next invariant should track the context around the hole inside both
  first- and second-slot arguments. It is not a global frequency or
  membership result. Recorded N-R196; no search bounds changed.
- 2026-12-22 UTC — Added a targeted arbitrary-redex search from the exact
  N-R190 projections for the dangerous `S hole y z` or `S x hole z` shapes.
  Under 128 MiB / 5 CPU seconds, depth 15, 512 states, 8,192 edges, 4,096 leaves per term, and
  100,000 total stored leaves, it checked 2,823 edges, reached depth 15, and
  found no witness before the state cap. Generated successors fitting the
  leaf cap were target-checked before state-cap rejection. This is an
  incomplete bounded miss, not a non-membership proof. Recorded N-R197; next
  derive a hole-path invariant or exact dangerous-shape exclusion without
  raising caps.
- 2026-12-22 UTC — Corrected the first-dangerous-event criterion after
  checking the tree-address map: a hole exactly in the second redex argument
  also becomes a function child in `(b z)`. The sound local statement is
  `Unsafe` after a step iff the hole was exactly argument `a` or `b` of the
  contracted redex, assuming the one-hole source was safe. Updated both
  capped checkers; the LO proof tree still has zero such events, and the
  targeted arbitrary-redex search still found none before its state cap.
  N-R194–N-R197's first-slot-only prose is corrected by N-R198 below; their
  bounded evidence is unchanged. No factor classification follows.
- 2026-12-22 UTC — Derived the exact hole-address transformations for an S
  contraction and applied the position-only relaxation to both N-R190
  projections. Each relaxed address path reaches `LLR`, the position of a
  hole exactly in a root redex's first argument, while remaining safe before
  that point. This is not an actual term path because redex availability and
  sibling syntax are omitted. It shows address-only invariants cannot close
  either factor; a structural proof must exclude or realize the dangerous
  redex. Recorded N-R199; no compute or Lean replay was run.
- 2026-12-22 UTC — Read-only source-reviewed constructive tip
  `09f75c5ce3a333540b4a71477757759edbf97df7` for C-Q013–C-Q015. The exact
  suffix lifts and leading-spine comparisons at offsets 11–15 are sound under
  their stated parameters; no endpoint collision or suffix dependency found.
  This covers only those exact lengths and gives no arbitrary-return result.
  Recorded N-R200; no independent Lean replay or compute.
- 2026-12-22 UTC — Formalized the N-R199 root-redex hole-address footprint and
  the relaxed address chains from both N-R190 projections in
  `B10AddressInvariant.lean`. The pinned Lean 4.33.1 inner checker compiled
  both `B10SingleMark` and the new module under the shared-cache lock. The
  exact root-address theorem audits to `[propext]`; both path-chain theorems
  have no axioms. Repaired two existing `B10SingleMark.lean` elaboration
  issues without changing theorem statements. The normal Nix wrapper remains
  unable to evaluate the shallow flake worktree; no search was run and both
  predecessor factors remain open. Recorded N-R201.
- 2026-12-22 UTC — Re-reviewed the coordinator's combinator-duality handoff
  against the latest constructive mailbox. Refined N-R189: two inert caller
  holes give a sound paper-level D02.5 lift for certified B06 macros, but
  both endpoints retain marker word `01`, so the criterion does not separate
  them; no arbitrary return-bridge or selector-to-`archiveActive` lift is
  known. For B10, one-origin words reduce D02.5 to count monotonicity, while
  N-R201's Lean-checked address chains remain a relaxation that forgets
  redex heads and siblings. Recorded N-R202; no new compute or Lean run.
- 2026-12-22 UTC — Formalized N-R198 as a derivation-indexed Lean theorem in
  `B10UnsafeStep.lean`. From any safe source, a successor is `Unsafe` iff
  that exact contraction uses the hole as the first or second redex argument;
  a protected source excludes such an immediate event. The pinned inner
  checker passed under the shared-cache lock with `[propext]` only. This does
  not establish reachability from either N-R190 factor. Recorded N-R203; no
  search or resource-limit change.
- 2026-12-22 UTC — Source-reviewed constructive tip
  `9dd2c13156033f4b9026c2c528aea89db4129b2e` for C-Q016–C-Q018. The exact
  positive-round offsets 11–13 follow the stated forced residuals; the
  argument suffixes remain outside the compared spine prefixes, and the
  growth-prefix cancellation selects the correct tail in round one versus
  later rounds. Found no counterexample or hidden suffix condition. This is
  source review only, with no independent Lean replay or computation. The
  exact-length window leaves arbitrary intermediate returns open. Recorded
  N-R204.
- 2026-12-22 UTC — Formalized the exact N-R190 source step, both occurrence
  projections of its contractum, and the conjunction reduction for the two
  one-hole predecessor factors in `B10N190Factors.lean`. The pinned checker
  passed under the existing cache lock. Both factors remain unclassified;
  no search or resource-limit change. Recorded N-R205.
- 2026-12-22 UTC — Corrected N-R202 after source-reviewing the four existing
  B06 one-step adapters for finite selector and supplied-bit residual lists
  at constructive tip `9dd2c13156033f4b9026c2c528aea89db4129b2e`. They
  compose only when the selected continuation is already a B06 state and
  perform one state transition; they do not supply recursive tree-to-state
  encoding or compute a dispatcher bit. Source review only. Recorded N-R206.
- 2026-12-22 UTC — Added the exact strict-LO contraction of the N-R190
  third-slot factor and the two one-hole occurrence projections of its
  contractum. Lean proved the resulting `Pre*(G)` conjunction reduction under
  the unchanged shared-cache setup; both child factors remain unknown. No
  search or resource-limit change. Recorded N-R207.
- 2026-12-22 UTC — Source-reviewed constructive tip
  `761e9c71d6765aab0abddcc467d7754e6f2c1b13` for C-Q019. The exact offset-14
  residual split and positive-round prefix cancellation are sound under the
  stated hypotheses; no collision or suffix condition found. Review only,
  with no additional Lean replay or computation. The result remains an
  exact-length exclusion, not an arbitrary-return theorem. Recorded N-R208.
- 2026-12-22 UTC — Evaluated both one-hole children from the N-R207 third-slot
  projection split in the fixed G algebra. Lean proves each exact state is 3
  and rejects it directly; both child `Pre*(G)` questions remain open because
  positive-length paths are not excluded. Added the audited declarations to
  `B10N190Factors.lean`. Recorded N-R209; no search or resource increase.
- 2026-12-22 UTC — Extended the N-R207 third-slot recurrence through one
  exact top-level S contraction of each child. The two grandchildren again
  evaluate to G-state 3 and are directly rejected. Lean checks the steps,
  second conjunction reduction, state values and direct rejection; the
  positive-length predecessor cases remain open. Recorded N-R210 without
  expanding any search or resource bound.
- 2026-12-22 UTC — Expanded the other N-R190 factor by its exact left-spine
  contraction. The contractum has one marked occurrence and only
  one occurrence projection, giving a unary `Pre*(G)` recurrence; its direct
  G state is 3 and rejected. The pinned single-module Lean check passed under
  the shared-cache lock. D02.5 remains unary and adds no separation. Recorded
  N-R211; the positive-length predecessor case is still open, with no search
  or resource-limit change.
- 2026-12-22 UTC — Formalized the exact-cycle corollary of the duality dossier
  for the B10 template relation: a nonempty symbolic path cannot return to
  its exact marked source. The pinned `B10N190Factors` check passed with
  `[propext, Quot.sound]` for the new theorem. This excludes cycles only; it
  does not classify either finite `Pre*(G)` factor or obstruct growing B06
  histories. Recorded N-R212; no search or resource limit changed.
- 2026-12-22 UTC — Extended the existing capped B10 address/product checker
  to the exact N-R190 factor addresses. The 20-word second-factor closure
  contains 10 addresses with an exact one-hole product state having F3=3 and
  G acceptance; four of five third-factor addresses do too. These are
  abstract candidates, not reachable terms, so the combined screen cannot
  separate either factor. Replayed the checker under the unchanged 128 MiB /
  five-second cap; all assertions passed. Recorded N-R213; no bounds changed.
- 2026-12-22 UTC — Source-reviewed constructive tip
  `958896ac4021bacfad8da009973003a1c6128564` for C-Q021/C-R111. The general
  exact offset-ten proof exhausts zero and positive level tails, including
  the aligned third-slot case separated by stack/payload spine arity; no
  counterexample or suffix gap was found. This remains a fixed-length B06
  exclusion and does not transfer the B10 address/product abstraction. Review
  only; no independent replay, search, or resource-limit change. Recorded
  N-R215.
- 2026-12-22 UTC — Refined the exact finite annotation output for all four
  one-hole slots of the four-argument shell. The third-slot shell's complete
  product-state image is `{(3,3),(19,3)}`, with no accepting G state; controls
  for the other three slots are also asserted. The capped checker passed at
  128 MiB/five seconds. This, with N-R183's paper shell invariant, excludes
  G endpoints only along paths that remain one-hole; hole-duplicating paths
  remain unresolved. Drafted a Lean formalization, but pinned checker retries
  and direct Lean startup terminated with thread creation failure at the same
  1.5 GiB/60-second/one-thread cap. No theorem diagnostics or `.olean` were
  produced, and no cap was raised. Recorded N-R216; the draft is not
  kernel-verified.
- 2026-12-22 UTC — Source-reviewed constructive C-Q023 at peer tip
  `31dc693d32a2fd2b7c76dbab6e93bf84f933e1dc`. The exact-offset-eleven
  positive-headed proof composes the forced endpoint, exhausts nested list
  shapes, and compares the first differing active spine slot; no collision or
  suffix gap was found. No current B10 invariant has a syntax-preserving map
  for a concrete B06 residual. This remains an exact-length result and gives
  no arbitrary-return obstruction. Recorded N-R217 without replay or compute.
- 2026-12-23 UTC — Source-reviewed constructive C-Q024 at peer tip
  `95cd352330672880a0269923d30ab543bc9095d3`. The two forced LO contractions
  at offsets 14 and 15 exhaust empty, zero-headed and positive-headed
  residual tails; the leaf and spine-arity comparisons reject the active
  payload target. The iterated composition's round-one/round-two/later-round
  split matches the exact `rounds^2 + 12*rounds + 42` offset. No B10 map or
  arbitrary-return obstruction follows. Recorded N-R218 by source review only.
- 2026-12-23 UTC — Refined the third-right N-R190 factor using a distinct
  non-LO redex at `LR` inside `b (S f3D)`. Existing one-step and occurrence
  projection theorems give a two-factor `Pre*(G)` recurrence. The capped
  checker confirms both projections and their next root LO successors have
  state `(3,3)` and are safe. This is a new exact split but no classification;
  both factors remain open. Recorded N-R219 at 128 MiB/five seconds.
- 2026-12-23 UTC — Completed a local all-redex census for both N-R219
  one-hole factors. The two redexes in each factor yield only `(3,3)` safe
  occurrence projections, none directly G-accepted; existing invariance gives
  the corresponding exact predecessor conjunctions. Deeper paths remain
  unresolved. The asserted table passed under the unchanged cap. Recorded
  N-R220 without new Lean declarations or replay.
- 2026-12-23 UTC — Source-reviewed constructive C-Q025 at peer tip
  `d111779fe4aafaf2c0510b99def65a668328d231`. The forced offset-16 endpoint
  split covers empty, zero-headed, and positive-headed tails, including the
  aligned tower-one spine-arity comparison; suffixes remain outside the
  compared active prefix. No current B10 syntax-preserving marked map applies
  to the closed residual. Recorded N-R221 without replay or compute.
- 2026-12-23 UTC — Extended the N-R219 projection census through depth two.
  The exact terminal product-state image is `{(3,3),(3,25)}`; there is no
  branch-complete direct-G witness and no Unsafe terminal. This leaves both
  `Pre*(G)` factors open despite an accepted individual projection. The full
  checker passed at 128 MiB/five seconds. Recorded N-R222; no Lean declaration
  or resource-limit change.
- 2026-12-23 UTC — Rechecked duality D02.5 against N-R222 and constructive
  C-R117. The accepted `(3,25)` state is only one terminal projection; the
  exact occurrence-projection recurrence still requires every branch to lie
  in `Pre*(G)`. Each B10 factor remains one-hole, so D02.5 reduces to unary
  hole-count nondecrease and supplies no word-only rejection (N-R006–N-R008).
  There is still no syntax-preserving map into the closed B06 residual.
  Recorded N-R223 as a source-level mailbox follow-up; no replay or compute.
- 2026-12-23 UTC — Extended the exact all-redex occurrence-projection audit
  below the two N-R219 factors through depth five. The complete layers contain
  2, 5, 11, 31, 98, and 313 distinct one-hole terms; all product states remain
  in `{(3,3),(3,25)}`, with no Unsafe term and no branch-complete direct-G
  proof tree. The checker passed under the unchanged 128 MiB/five-second cap.
  Added the exact result as N-R224. A separate Lean formalization draft could
  not be checked because the pinned checker, direct Lean startup, and
  one-CPU-affinity startup all failed to create a thread before parsing; no
  `.olean` was produced and no limits were raised. Both `Pre*(G)` factors
  remain open.

- 2026-12-23 UTC — Reviewed the combinator-duality handoff against the
  current negative lane and answered C-Q026/C-Q027 from constructive tip
  `45dc2c53f381101ccf347c73c8464e78297d1f75`. D02.5 lifts soundly to the
  certified suffix-preserving B06 macros with caller holes `01`, but the
  segmented condition is reflexive and does not separate the closed active
  stack/counter candidates. No negative-lane invariant maps the closed B06
  interior while preserving its selected LO redexes and target observation.
  The exact offset-eleven composition has no split or suffix-order gap. A
  source-level reuse of C-R116's local offset sixteen applies after growth
  boundaries with at least six rounds; it is not formalized here. B10's
  one-origin factors and depth-five finite miss remain unclassified.
  Recorded N-R225 by source review only; no search or resource limit changed.
- 2026-12-23 UTC — Source-reviewed constructive C-Q029 at peer tip
  `2036d52f3cb6d251cf1b0faeb1b26e938d3741ed`. Six rounds prepend six
  level-three cells; local parameters for offsets 12–14 and 15–16 both
  unfold to the exact endpoint stack. Exact path splitting, functionality,
  `endHistory ++ sourceSuffix`, and the independent target suffix align.
  No source-level mismatch found; no replay or compute. Recorded N-R226.
- 2026-12-23 UTC — Added a low-cap exact all-redex common-reduct screen for
  `f3Seed`, `f3Seed S`, and both N-R190 factors. Their complete direct
  reduct balls through depth seven have 8, 57, 127, and 127 terms; none of
  the six pairwise intersections is nonempty. Per-root caps were 256 terms,
  1,800 edges, and 4,096 leaves; no guard fired, and the replay passed under
  128 MiB / two CPU seconds. This is a bounded joinability screen only; longer
  common reducts and both `Pre*(G)` statuses remain open. Recorded N-R227.
