# Negative lane theorem registry and mailbox

## Results

### N-R001 — F3 core exclusion and one-hole context boundary

- **Date:** 2026-12-10 UTC.
- **Exact result:** For every `u : Template`, `SymbolicSteps f3Seed u` implies `¬ gAccept (symbolicEval 0 1 gOp u)`, by `f3_no_g_table_descendant` in `Foundation.lean`. The checked-in Lean theorem `f3_core_steps` preserves `f3Core (symbolicEval 0 1 f3Op ·)` along any `SymbolicSteps` path when the source already has that F3 state.
- **Context boundary / limitation:** the exact table replay in `search/examples/f3_context_closure.py` gives pure reachable states `{0,2,3,5,6,7,8,9,10,11,12}` and one-hole states around `f3Seed` `{3,16,20}`; the core is `{16,19,20}`. Thus 16 and 20 are covered, while context state 3 is not. The replay is exact finite table evidence, not a Lean theorem. Neither theorem establishes context-entry preservation for arbitrary `C[f3Seed]`, G₁₇ exclusion at state 3, or anything about B06 without a term encoding and matching hypotheses.
- **Evidence:** committed source at negative lane checkpoint `0dbffdcf0105cc18140d64d2b6e6f0a0a97f0637`; `Foundation.lean` declarations `f3_core_steps` and `f3_no_g_table_descendant`; replay command `python3 problems/wolfram-s-combinator/search/examples/f3_context_closure.py` (128 MiB virtual-memory and 5 CPU-second limits).
- **Status:** Lean checked for the named Foundation theorems; exact table replay for the context closure. The new draft `B10F3ContextCore.lean` is unverified because the bounded checker failed before parsing on a Mathlib `.olean.private` read error; no theorem claim is based on that draft.

### N-R002 — B06 representatives share F3 state and G acceptance

- **Date:** 2026-12-10 UTC.
- **Exact result:** Under direct constructor-preserving S/application embeddings, (i) the C-R001 increment at `i=1, m=0, levels=[]`, (ii) the count-one zero-stack re-entry at `outerLevel=0, target=0, positivePrefix=[]`, `rest=[0]` (full stack `[0,0]`), and (iii) the C-R002 composite at `target=0, levels=[]` (initial stack `[0]`) each have F3 source/destination state `(3,3)`. All six endpoint terms are closed pure S terms and are G-accepted by `b10_g_pure_eval_accepting`.
- **Context-boundary refinement:** From the seed's F3 state 16, applying the pure leaf on the right gives 3, while applying it on the left gives 20: `f3Op 16 0 = 3` and `f3Op 0 16 = 20`. For every pure reachable state `p`, `f3Op 3 p = 3`; thus the unresolved class 3 is invariant under further pure right-applications. This explains why the core failure can persist along an infinite syntactic subfamily, but gives no G-stage acceptance result for hole-bearing terms.
- **Evidence:** exact evaluation with the checked-in `f3Table` in `search/examples/f3_context_closure.py`; command `bash -c 'ulimit -v 131072; ulimit -t 5; python3 problems/wolfram-s-combinator/search/examples/f3_context_closure.py'`; output includes `b06_increment_states_i1_m0_empty=(3, 3)`, `b06_counter_reentry_states_two_zero_stack=(3, 3)`, and `b06_counter_to_growth_states_minimal_zero=(3, 3)`. Table replay is finite computational evidence; pure-term G acceptance uses the existing Lean theorem.
- **Limitation/relevance:** This is a concrete failure of the current F3-state/G-acceptance observations to distinguish these boundary classes. Exact `gOp` states for these B06 terms were not computed. It does not show either a path or an obstruction between them, and does not extend to all parameter values.
- **Status:** exact table replay plus application of an existing Lean theorem; no new Lean theorem claimed.

### N-R003 — Minimal one-step failure of F3-core context closure

- **Date:** 2026-12-10 UTC.
- **Exact result:** `symbolicEval 0 1 f3Op f3Seed = 16 ∈ f3Core`, but applying the one-hole context `[·] S` gives state 3, outside `f3Core`: the table entries are `f3Op 16 0 = 3` and `f3Op 0 16 = 20`. For every pure-term F3 state `p`, `f3Op 3 p = 3`. The minimized G table likewise has `gOp 3 q = 3` for every state `q : Fin 26`; the concrete context `f3Seed S` has G state 3 and is rejected by `gAccept`.
- **Evidence:** table assertions and direct evaluation in `search/examples/f3_context_closure.py`, replayed under 128 MiB virtual memory and 5 CPU seconds. This is an exact table counterexample to context-entry closure, not a Lean theorem and not a classification of all descendants of `f3Seed S`.
- **Relevance/limitation:** the core-preservation theorem cannot be generalized by asserting that every pure one-hole context starts in the F3 core. The one-hole state-3 right-application subfamily remains outside the core, while G rejection at the root alone does not exclude a later G descendant.
- **Status:** exact table evidence; G state acceptance status follows the checked-in `gAccept` mask.

### N-R004 — Exact fixed-G rejection of every pure one-hole context

- **Date:** 2026-12-10 UTC.
- **Exact result:** In the checked-in 60-state `exclusionTable`, closing the S state under application gives 37 pure reachable states. Starting from the state of `f3Seed` and closing by left/right application with every pure reachable state gives exactly 3 context states, projecting to `(F3,G)={(3,3),(16,3),(20,3)}`. All three project to G state 3, rejected by the fixed `gAccept` predicate. Therefore every pure one-hole context of `f3Seed` is rejected by this fixed G algebra.
- **Reduction/hypotheses:** contexts are generated by one copy of `f3Seed` and arbitrary finite pure S terms at sibling positions; exactness follows from bottom-up closure under both application constructors. The script checks the 60×60 product projections agree with the 23-state F3 and 26-state G operations for every input pair.
- **Evidence:** `search/examples/f3_context_closure.py`, replayed with 128 MiB virtual memory and 5 CPU seconds; output `exclusion_pure_state_count=37`, `exclusion_one_hole_context_state_count=3`, `exclusion_one_hole_context_product_states=[(3, 3), (16, 3), (20, 3)]`, and `exclusion_one_hole_context_accepting_state_count=0`.
- **Limitation/relevance:** this classifies direct membership in fixed G only. It does not exclude future reachability into G from contexts in F3 state 3, so it does not classify `Pre*(G)` or solve the unbounded predecessor problem. The accompanying Lean context theorem is a draft and remains unchecked due local Lean startup failures.
- **Status:** exact finite-table result plus existing verified projection homomorphisms; new context closure is computational, not Lean-verified.

### N-R005 — D02.5 is a conditional screen, with no current B06 marker lift

- **Date:** 2026-12-11 UTC.
- **Reviewed source:** coordinator commit `d2fbcae8db9c84ac7f828a4a3038c4236f327e24`, `research/duality/HANDOFF.md` and `CHECKPOINT-02.md`, theorem D02.5; current constructive tip `454d87835fe7f5c7305b693802913ad9325a48a7`, C-R001–C-R005 and C-Q001. The duality results are paper arguments with bounded computational corroboration, not Lean-verified or novelty-checked.
- **Result:** D02.5 gives a necessary condition for a *symbolically marked* S path: last-occurrence labels and each inter-boundary segment's subsequence must be preserved by its relaxed left-copy word projection. It could screen a concrete B06 path if that path had a source-checked encoding by distinct inert `Template.hole` labels and an exact path projection into `SymbolicStep` (or an equivalent proof that every labeled cutout stays opaque). The existing B10 origin/protected-skeleton results provide symbolic projection and protected lifting for such templates, but no reviewed B06 theorem supplies this encoding or proves that active/history components can be inert holes along the selected LO trace.
- **Non-applicability to current witnesses:** the C-R001 increment and C-R005 branch-stack/B-power boundary witnesses are closed pure-S terms; their inert-marker word is empty. Treating an S leaf or a reducible B06 subterm as an inert marker is unsound without a trace-preserving opaque-hole map. Arbitrary caller suffixes in B06 theorems are retained as suffixes, but the reviewed results do not turn them into labels whose relative marker segments differ between the growth and counter/re-entry boundaries. Consequently D02.5 alone currently proves neither separation nor re-entry for those B06 classes. Its sufficiency is only for the relaxed word-copy relation, so satisfying the test would not prove an S path.
- **Evidence/limits:** source-level review only; no computation, Lean replay, or independent proof replay was performed. This is a non-applicability result for the reviewed encodings, not a proof that no suitable marked encoding can ever be built.

## Reviews and replies

### Reply to C-Q001 — representative B06 boundaries

- **Reviewed peer SHA:** `353e963afdd2c982ff24e41e46f768ed4f22e5ef` (constructive branch and mailbox); relevant exact transition/composite declarations in the committed `B06ArchiveDispatch.lean` at that SHA.
- **Verdict:** counterexample to the proposed F3-state/G-acceptance distinction on these representatives; unresolved for arbitrary boundary states and does not prove a bridge.
- **Exact representatives:** (1) C-R001 with `i=1`, `m=0`, `levels=[]`: `archiveActive 1 (bIter 1 (archiveFrame 1))` to `archiveActive 1 (bIter 2 (archiveFrame 1))`; (2) `archiveActive_counter_one_towerStack_firstZero_atLevel_reentry_lo_exact` with `outerLevel=0`, `target=0`, `positivePrefix=[]`, `rest=[0]` (so `levels=[0,0]`): `archiveActive 1 (archivePayload 1 1 (archiveTowerStack [0,0] (archiveFrame 1)))` to `archiveActive 1 (archiveTowerStack [0,0] (archiveFrame 1))`; (3) C-R002 with `target=0`, `levels=[]` has initial stack `[0]`: `archiveActive 1 (archivePayload 1 1 (archiveTowerStack [0] (archiveFrame 1)))` to `archiveActive 1 (bIter 2 (archiveFrame 1))`.
- **Evidence:** extended `search/examples/f3_context_closure.py` evaluates each endpoint under the direct S/application constructor map into `Foundation.Template`; the exact table output is `(3,3)` for all three pairs. Replayed offline under 128 MiB virtual memory and 5 CPU seconds. This is finite table evidence, not a Lean proof of the index formulas. Each endpoint is a pure S `Term`; existing Lean theorem `b10_g_pure_eval_accepting` therefore proves G acceptance for every listed endpoint.
- **Reasoning/scope:** all representatives are outside `f3Core={16,19,20}`, so `f3_core_steps` cannot separate their endpoints; matching F3 state 3 and G acceptance also cannot distinguish them. `f3_no_g_table_descendant` is conditional on starting at the specific `f3Seed` and is incompatible with these G-accepted pure terms as a direct obstruction. B09's chain/event theorems require their stated `B09Domain`/skeleton hypotheses and classify unrestricted `Steps` reachability; no theorem maps these B06 configurations into that grammar or converts its unrestricted event summaries into a strict-LO return obstruction. Hence current B09/B10 results imply neither a path nor impossibility between B06 boundary families.
- **Next step:** C-Q001 is answered at its acceptance criterion: concrete mapped comparisons show the available F3/G summaries do not distinguish these representative endpoints, and the exact missing hypotheses for a B09 application are stated. No B06 source was changed and no search or Lean replay was run for the review.

### Review of constructive checkpoint `59a9a1b8a3ab54838cbe91deb7b2679653d8fb06`

- **Verdict:** applicable as a precise strict-LO reachability result; no current negative invariant applies to it.
- **Reviewed result:** `archiveMixedStack_callback_lo_exact` proves the callback for every finite mixed zero/positive stack, with exact recursive cost/history and arbitrary caller suffix; `archiveActive_firstZero_mixedStack_queue_return_lo_exact` and `archiveActive_firstZero_mixedStack_handoff_lo_exact` compose that callback with the boundary prefix. The induction correctly distinguishes positive wrappers (retain the outer B seed) from zero wrappers (recurse on the inner stack with its own B seed). The cited lane checkpoint reports fresh Lean checks and bounded Rust corroboration.
- **Concrete counterexample to blanket applicability:** in `archiveMixedStack_callback_lo_exact` with `frameLevel = 0`, `outerLevels = []`, and `remaining = []`, the source is `archiveFrame 0 (B (archiveFrame 0))` and the destination is `archiveActive 0 (B (archiveFrame 0))`. The direct constructor-preserving embedding from B06 `Tpl` (`s`/`app`) to Foundation `Template` (`.s`/`.app`) gives F3 state 3 at both endpoints. This is the exact base callback step, but state 3 is outside `f3Core`; hence `f3_core_steps` cannot be invoked on it. The state calculation is a small exact table evaluation, not a new Lean theorem. Both endpoints are nevertheless G-accepted by the existing Lean theorem `b10_g_pure_eval_accepting` in `B10SingleMark.lean`, since their identity images are pure S `Term`s. Therefore the F3 no-G certificate cannot describe these B06 states as F3-seed descendants.
- **Scope challenge:** the mixed callback proves a selected handoff, not a return from the indexed B-growth grammar to payload-counter mode or a repeatable controllable update. The example above falsifies any blanket claim that all B06 boundary terms begin in the F3 core; it does not rule out a different invariant for the actual return question.
- **Next step:** answer N-Q001 with one exact boundary witness and its representation/summary data; an inapplicability result is acceptable.

### Review of coordinator duality handoff and current constructive checkpoint

- **Reviewed SHAs:** duality dossier `d2fbcae8db9c84ac7f828a4a3038c4236f327e24`; constructive branch/mailbox `454d87835fe7f5c7305b693802913ad9325a48a7`.
- **Verdict on D02.5:** conditionally useful as a necessary test after an inert-label/template map is proved; not applicable to the present closed B06 representatives on the available evidence. The exact-cycle obstruction is also not a B06 return obstruction: it rules out literal finite-tree cycles, whereas the B06 growth paths increase the represented term/history and can change representation. The finite selector and dispatcher constructions do not supply a reusable B06 state update; the handoff explicitly leaves that gap open.
- **Challenge to C-R005 / C-Q001:** C-R005's spine-arity distinction and bounded strict-LO misses concern named endpoint grammars and tested finite trajectories. They do not identify the intermediate LO configurations with inert-marker templates, and therefore do not combine with D02.5 into an unbounded bridge obstruction. This does not refute the exact endpoint theorem.
- **Next step:** requested a candidate-specific protected-hole map from the constructive lane in N-Q002. Until such a map and its path-simulation hypotheses are supplied, continue B10 independently and do not infer a B06 separation.

## Requests

### N-Q001 — Test a concrete B-growth return boundary

- **Status:** answered against the pinned constructive checkpoint; no return theorem is claimed there.

- **Pinned source:** constructive commit `59a9a1b8a3ab54838cbe91deb7b2679653d8fb06`, especially `archiveMixedStack_callback_lo_exact`, `archiveActive_firstZero_mixedStack_handoff_lo_exact`, and `archiveActive_counter_one_towerStack_firstZero_atLevel_reentry_lo_exact` in `problems/wolfram-s-combinator/B06ArchiveDispatch.lean`.
- **Relevance:** tests whether the negative lane has a usable obstruction at the constructive lane's specific open return boundary, while keeping unrestricted reachability, strict LO, and controller-qualified computation distinct.
- **Acceptance criterion:** one exact candidate return pair with summary values or a reasoned statement of the missing theorem and endpoint grammar. Met by the pinned checkpoint's explicit B-growth endpoint grammar and statement that no return/reusable update is proved; no candidate return pair is claimed.

### N-Q002 — Test whether D02.5 can be lifted to a B06 trace

- **Date:** 2026-12-11 UTC. **Status:** open.
- **Pinned sources:** duality commit `d2fbcae8db9c84ac7f828a4a3038c4236f327e24`, D02.5 in `research/duality/CHECKPOINT-02.md`; constructive commit `454d87835fe7f5c7305b693802913ad9325a48a7`, especially C-R001, C-R005, and the B06 increment/re-entry declarations they cite.
- **Question:** Is there an existing proved B06 representation of one exact increment-to-counter/re-entry candidate as a symbolic `Template` with distinct inert origin holes such that the entire specified strict-LO trace maps to `SymbolicStep` and D02.5's segmented criterion distinguishes (or fails to distinguish) its endpoints? If so, give the exact source/target, hole substitution, trace-projection theorem, and segment words. If not, identify the first precise obstruction (holes are active, path enters a hole, no label-preserving map, or empty marker word).
- **Relevance:** determines whether the coordinator's ordered-copy result can strengthen the negative lane's current B06 bridge review without duplicating the constructive implementation.
- **Acceptance criterion:** one exact proved map and endpoint word comparison, or a source-checked statement of the missing map/hypothesis. No search or checker run requested.
