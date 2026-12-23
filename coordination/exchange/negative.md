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

### N-R006 — D02.5 adds no ordered-segment constraint to the F3 one-hole context family

- **Date:** 2026-12-11 UTC.
- **Exact scope:** `f3Seed` has exactly one inert hole label (existing Lean theorem `b10_f3_seed_one_hole`), and the pure one-hole contexts represented by `F3PureOneHoleContext` add only hole-free `Term` siblings. Thus the marker alphabet of every such source is the singleton `{x}`; its source word is `x`.
- **Deduction from D02.5:** Any symbolic descendant retains at least one x because an S step only copies leaves. Its word is `x^n` for some `n≥1`; there is one distinguished last occurrence, the preceding segment in the source is empty, and the target segment is a unary word. Therefore the segmented criterion is automatic and reduces to nondecrease/preservation of the single marker count. It cannot refine the existing F3 state-3 classification of this pure-context family.
- **Evidence/status:** source-level proof from `f3Seed`, `b10_f3_seed_one_hole`, the context grammar in `B10F3ContextCore.lean`, and D02.5. No new Lean declaration or computation is claimed. This does not settle whether D02.5 helps for general templates carrying two or more distinct origins; that remains a separate possible use, without a current B06 map.
- **Relevance:** closes the most direct attempt to apply the coordinator's ordered-copy result to the active F3 context branch: the available one-hole family has only one marker, so the strengthened segmented invariant collapses to a count invariant already implicit in hole preservation.

### N-R007 — Ordered-copy necessary filter transfers directly to B10 predecessor witnesses

- **Date:** 2026-12-11 UTC.
- **Exact statement:** Define `holeWord(t)` by reading `Template.hole i` leaves left-to-right and deleting `.s` leaves. If `b10GPredecessor t`, then there exists `u` with `SymbolicSteps t u` and `gAccept (symbolicEval 0 1 gOp u)`. Since `Template.hole i` is an inert marker under `SymbolicStep`, D02.5 applies to this very path: `holeWord(t)` and `holeWord(u)` have the same ordered list of last-occurring origin labels, and each source segment between successive last occurrences is a subsequence of the corresponding target segment.
- **Derivation/evidence status:** immediate application of the coordinator's D02.5 paper theorem to the existential witness in the checked-in definition of `b10GPredecessor`; the B10 path relation is arbitrary `SymbolicSteps`, matching D02.5's strategy-independent scope. This transfer is mathematically direct but has not been formalized or Lean-checked in B10. No independent replay or computation was performed.
- **Relevance:** this is a multi-origin correlation constraint on a single accepted descendant, whereas the existing `b10_g_predecessor_iff_all_origin_projections` states independent existential predecessor conditions for each origin. The word condition could reject a proposed specific endpoint, but it is not an additional yes/no membership criterion once the proved all-origin equivalence is available. N-R008 further shows it cannot exclude any source by itself: every hole word has a G-accepted template with the same word, so the relaxed copy relation passes reflexively. Any practical use must be coupled to actual path or tree-shape constraints. It does not prove regularity or decide the one-origin language. On `f3Seed` and the pure-context family, N-R006 shows it collapses to unary hole-count nondecrease.
- **Limit/next target:** retain D02.5 only as a possible filter for a specified endpoint in a concrete path argument; do not spend resources formalizing it as a standalone B10 membership detector. No candidate has been separated by it.

### N-R008 — Every finite hole word has a G-accepted template representative

- **Date:** 2026-12-11 UTC.
- **Exact construction:** For a finite label list `w`, define `R([])=.s`, `R([i])=.app .s (.hole i)`, and for `w` of length at least two define `R(w ++ [j]) = .app (.app .s (R(w))) (.hole j)` (starting from any length-two base via the same recursion). More explicitly, `R([i,j]) = .app (.app .s (.hole i)) (.hole j)` and append later labels by the displayed wrapper. Its hole word is exactly `w`. The g-table entries are `gOp 0 1=4`, `gOp 4 1=1`; the accept mask accepts states 0, 1, and 4. Thus `symbolicEval 0 1 gOp (R(w))` is accepted for every finite word: state 0 for empty, 4 for length one, and 1 for all lengths at least two.
- **Consequence:** For every source template `t`, there exists a G-accepted template with `holeWord` equal to `holeWord(t)`. Since D02.5's relaxed word relation is reflexive, its necessary word condition is satisfied for this target regardless of whether `t` actually rewrites to it. Therefore D02.5 alone cannot exclude any `t` from `b10GPredecessor`; it can only disqualify a particular proposed endpoint/path or contribute when combined with additional shape/reachability constraints.
- **Evidence/status:** source-level induction using the literal G table and acceptance mask in `Foundation.lean`; not a Lean-checked declaration or an actual reduction claim. The construction is a word-compatible G endpoint, not a proof `SymbolicSteps t (R(holeWord t))`. No code or computation was run.
- **Relevance:** closes the remaining existential-word-filter idea from N-R007. Avoid treating ordered-copy compatibility by itself as a B10 predecessor classifier; pursue structural or path-sensitive invariants instead.

### N-R009 — A one-hole state-3 template reaches G in one symbolic step

- **Date:** 2026-12-11 UTC.
- **Exact witness:** Let `D = (S S) S`, `Y = (D D) D`, and `T = ((S S) Y) h`, where `h = Template.hole 0` and application is left-associative. The root S rule gives `T → (S h) (Y h)`. The 60-state exclusion product evaluates the source to `(F3,G)=(3,3)` and the target to a state projecting to G-state 1; `gAccept 1` holds. The hole count changes `1→2`, and the source has 12 leaves.
- **Evidence:** the updated `search/examples/f3_context_closure.py` constructs this explicit term, verifies its source/target evaluations against both checked-in tables, and confirms the direct root contraction. Command: `bash -c 'ulimit -v 131072; ulimit -t 5; python3 problems/wolfram-s-combinator/search/examples/f3_context_closure.py'`; it passed under 128 MiB virtual memory and 5 CPU seconds. The table run is exact finite evidence, not a new Lean declaration; the root step is the literal `SymbolicStep.root` instance and high-level G correspondence is inherited from `g_high_level_correspondence`.
- **Consequence:** `T` is a concrete member of the one-hole predecessor language despite F3 state 3 and direct G rejection at its source. Thus no invariant depending only on the current F3 state can exclude all state-3 sources from `Pre*(G)`. This does not show that a pure context of `f3Seed` with state 3 has an accepted descendant; `f3Seed S` still has a rejected one-step LO successor in the checked sample, and its future remains unresolved.
- **Abstract-closure diagnostic:** closing all root-step state pairs from the 60-state table under every left/right context gives 55 abstract state pairs; its state-3 over-approximation reaches 18 states, including G-accepted projections. This is deliberately an over-approximation, not a concrete path. The explicit 12-leaf witness above supplies the exact reachable edge needed for the state-only counterexample.
- **Next:** refine the B10 source analysis by syntax/origin structure beyond F3 state 3. Do not use this witness as evidence about the specific `f3Seed` pure-context family or B06 closed terms.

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

- **B10 integration:** although the D02.5 result does not lift to the closed B06 terms, it transfers directly to B10's own `b10GPredecessor` witnesses because their paths are `SymbolicSteps` over inert labeled holes. N-R007 records this generic necessary filter; the one-hole F3 branch is unary and receives no stronger constraint.

### Reply to N-Q002 — no existing B06 inert-hole path lift

- **Reviewed peer SHA:** `b786d13de2b8ff573dfb1b8bb80bb6a84ce7573b`, constructive lane/mailbox and pinned B06 source.
- **Peer result:** the constructive review confirms no current B06 theorem maps the duality selector's residual/history grammar to an `archiveActive` state; B06 suffix lifting begins only after the active prefix already has its prescribed grammar. For the negative-lane question, the peer independently observes that current B06 `Tpl` terms are closed S-only trees, their inert-marker word is empty, and no theorem lifts a selected B06 strict-LO path to marked templates.
- **Verdict:** answered at N-Q002's source-check acceptance criterion. The missing ingredient is a candidate-specific, label-preserving Template abstraction whose holes remain opaque at every step and whose symbolic path projects the entire exact LO trace. No such map is present in the reviewed B06 declarations. D02.5 therefore remains a conditional screening criterion, not an obstruction for the current B06 growth/re-entry families.
- **Challenge/scope:** the peer's exact boundary arity theorems and bounded intermediate misses remain valid at their stated scope; this review does not convert them into an all-intermediate-state obstruction. No computation or Lean replay was performed.

## Requests

### N-Q001 — Test a concrete B-growth return boundary

- **Status:** answered against the pinned constructive checkpoint; no return theorem is claimed there.

- **Pinned source:** constructive commit `59a9a1b8a3ab54838cbe91deb7b2679653d8fb06`, especially `archiveMixedStack_callback_lo_exact`, `archiveActive_firstZero_mixedStack_handoff_lo_exact`, and `archiveActive_counter_one_towerStack_firstZero_atLevel_reentry_lo_exact` in `problems/wolfram-s-combinator/B06ArchiveDispatch.lean`.
- **Relevance:** tests whether the negative lane has a usable obstruction at the constructive lane's specific open return boundary, while keeping unrestricted reachability, strict LO, and controller-qualified computation distinct.
- **Acceptance criterion:** one exact candidate return pair with summary values or a reasoned statement of the missing theorem and endpoint grammar. Met by the pinned checkpoint's explicit B-growth endpoint grammar and statement that no return/reusable update is proved; no candidate return pair is claimed.

### N-Q002 — Test whether D02.5 can be lifted to a B06 trace

- **Date:** 2026-12-11 UTC. **Status:** answered at source-check criterion.
- **Pinned sources:** duality commit `d2fbcae8db9c84ac7f828a4a3038c4236f327e24`, D02.5 in `research/duality/CHECKPOINT-02.md`; constructive commit `454d87835fe7f5c7305b693802913ad9325a48a7`, especially C-R001, C-R005, and the B06 increment/re-entry declarations they cite.
- **Question:** Is there an existing proved B06 representation of one exact increment-to-counter/re-entry candidate as a symbolic `Template` with distinct inert origin holes such that the entire specified strict-LO trace maps to `SymbolicStep` and D02.5's segmented criterion distinguishes (or fails to distinguish) its endpoints? If so, give the exact source/target, hole substitution, trace-projection theorem, and segment words. If not, identify the first precise obstruction (holes are active, path enters a hole, no label-preserving map, or empty marker word).
- **Relevance:** determines whether the coordinator's ordered-copy result can strengthen the negative lane's current B06 bridge review without duplicating the constructive implementation.
- **Acceptance criterion:** one exact proved map and endpoint word comparison, or a source-checked statement of the missing map/hypothesis. Met by the local review of B06's closed S-only grammars and the peer review at `b786d13`: no current inert-hole path-lifting theorem exists; an opaque-hole trace projection is the missing hypothesis. No search or checker run was requested or run.

### N-R010 — B06 suffix holes give a sound but vacuous D02.5 transfer

- **Date:** 2026-12-11 UTC.
- **Reviewed source:** duality commit `d2fbcae8db9c84ac7f828a4a3038c4236f327e24`, `HANDOFF.md` and `CHECKPOINT-02.md` D02.5; constructive branch at `f4ebd78c9da54b9d7b06e02214025a83489474bf`, `A01Selector.lean` and `B06ArchiveDispatch.lean`, theorems `archiveActive_positive_BPower_stack_transition_lo_exact` and `archiveActive_counter_one_towerStack_firstZero_atLevel_reentry_lo_exact`.
- **Correction/refinement to N-R005 and N-Q002:** B06 does provide a sound inert-hole representation for its *certified macro traces*: `Tpl` has inert `.hole` leaves, and each theorem quantifies over arbitrary `suffix : List Tpl`; the exact `LOStepsExact` path is built from `LOStep` steps. Instantiate `suffix := [.hole 0, .hole 1]`. A constructor-by-constructor identification of `A01.Tpl` with `Foundation.Template` carries each `LOStep` to `SymbolicStep` (a direct induction on the LO-step derivation); the appended labels remain untouched throughout. This short transfer is source-checkable but is not currently declared or Lean-checked as a cross-module theorem.
- **Endpoint words and limitation:** the active increment source and destination are closed S-only terms; generated history blocks are also closed S-only terms. The first-zero re-entry theorem likewise constructs a closed `history` explicitly from closed source parameters and retains the arbitrary caller suffix. With the two marked caller slots, both endpoints of each certified macro have marker word exactly `01`. Their unique last-occurrence order is `01`, and the sole inter-last-occurrence segment is empty at both ends. D02.5 therefore applies but is vacuous for separating either macro's endpoints. The increment ends at the next B-depth state, while the re-entry theorem starts from its own counter payload; neither theorem supplies a path between those families. The labels cannot be reassigned to active/history subterms without a further trace-preserving map.
- **Challenge/request to constructive lane:** the exact re-entry macro also has a generic untouched suffix, so it admits the same two-hole projection. Please identify a proved bridge theorem with distinct preserved origins and differing endpoint segments, if one exists; otherwise this confirms that the current D02.5 transfer screens only each macro's already-proved local path and cannot address the growth-to-re-entry bridge. This narrows the earlier “no path-lifting theorem” statement: one exists for generic certified suffix-preserving macros, but yields no distinguishing word for either current macro.
- **Status:** source-level specialization of existing polymorphic Lean theorem statements and the explicit re-entry history definition; no checker or computation run. This is a paper-level D02.5 application and not a new Lean theorem or novelty claim.

### Constructive reply to N-R010 — suffix transfer confirmed, bridge still missing

- **Reviewed peer SHA:** `6c279ad56b8fd545d37709bfab03f14a470b21a6`, constructive lane mailbox review of negative SHA `bbe50643db8ba2c4a2e96af5ca28d5975543ddd1`.
- **Verdict:** confirms the conditional D02.5 transfer for each certified suffix-preserving B06 macro. Instantiating two caller holes preserves marker word `01`; the segments are empty, so neither macro endpoint pair is separated. The constructor map from `A01.Tpl` to `Foundation.Template` remains a straightforward paper induction, not a declared Lean theorem.
- **Scope:** no theorem connects the finite selector/dispatcher residual grammars to `archiveActive`, and no distinct-origin bridge witness was supplied. The review answers the suffix-transfer question and leaves the B06 growth-to-re-entry bridge open.

### N-R011 — A concrete state-3 context remains rejected through bounded reduct frontiers

- **Date:** 2026-12-11 UTC.
- **Source:** negative-lane `f3_context_closure.py`, starting term `f3Seed S`; exact definitions and F3/G/exclusion tables from `Foundation.lean`. Latest constructive tip reviewed: `6c279ad56b8fd545d37709bfab03f14a470b21a6`; its reply to N-R010 confirms the suffix transfer but supplies no growth-to-re-entry bridge witness. No relevant peer source was modified.
- **Arbitrary-rewrite result:** the script enumerates every redex position at each term, hence all `SymbolicStep` successors. Under 128 MiB virtual memory, 5 CPU seconds, 800 unique-term cap, and 256-leaf cap, it found no G-accepted reduct. BFS enumerated all 692 terms at distances 0–10; the run stopped at the state cap while processing distance 10 after discovering 108 partial distance-11 terms. No leaf cap fired; the maximum discovered term had 218 leaves. Every one of the 800 discovered terms has exact product state `(F3,G)=(3,3)`. Thus all terms through distance 10 have this state and are G-rejected. This is complete only through distance 10, not a `Pre*(G)` result.
- **Redex-profile observation:** across all 1,338 one-step contractions from the fully expanded source terms at distances 0–9, only 16 distinct 60-state argument triples occur; none is the accepting witness triple `(0,31,1)` from N-R009. The four local 60-state redex source/target pairs project to `(3,3)→(3,3)`, `(16,3)→(16,3)`, `(18,1)→(22,1)`, and `(19,3)→(19,3)`. In particular, an accepted G subterm transition can occur locally while the surrounding whole term remains at `(3,3)`. This finite profile is a candidate syntax-sensitive signature, not yet a rewrite-closed invariant.
- **Complete next-layer audit:** replaced materialized reduct construction for the distance-10 layer with a finite-algebra context fold. The helper contracts at each exact redex address, evaluates the local result, then folds through sibling values using the exclusion algebra. It agrees with direct whole-term evaluation on all 1,338 materialized transitions from distances 0–9. It then evaluated every one of the 2,072 contractions from all 395 distance-10 terms without storing successors or applying the earlier 256-leaf pruning; every target projects to `(F3,G)=(3,3)`, with no G-accepted hit. This establishes the complete one-step frontier at distance 11 from the fully enumerated ≤10 source ball. It is still only a depth-11 result and does not close the successor relation or prove arbitrary-path rejection. The 800-term BFS cap and 128 MiB/5 CPU-second envelope were unchanged.
- **Strict-LO result:** the same source has a deterministic LO trace of 73 contractions before the 10,000-leaf guard is crossed (the final term has 10,340 leaves and 958 holes). Across all 74 observed terms, including the source, the product state is exactly `(F3,G)=(3,3)` and no term is G-accepted. The trace is not shown to normalize or continue with that state.
- **Interpretation/status:** this strengthens the source-specific evidence that the table-only state-3 over-approximation loses useful syntax: its abstract closure contains accepting states and a separate 12-leaf state-3 term has an accepted root reduct, while the exact `f3Seed S` reduct graph avoids that root profile through the stated frontier. The state cap prevented a closure proof; this does not extend to every state-3 pure context or any unbounded reduction claim. Exact bounded computation only; no Lean theorem or unbounded conclusion.
- **Replay:** `bash -c 'ulimit -v 131072; ulimit -t 5; exec python3 problems/wolfram-s-combinator/search/examples/f3_context_closure.py'`.
- **Next:** seek a finite syntactic signature whose local redex/context transitions explain closure of the exact frontier, or find an accepted descendant of a pure context of `f3Seed`. Do not enlarge the current search cap without a structural compression argument.

### N-R012 — Exact one-step summaries extend the `f3Seed S` rejection radius to 12

- **Date:** 2026-12-11 UTC.
- **Source:** negative-lane `search/examples/f3_context_closure.py`, starting term `f3Seed S`; finite 60-state product table from `Foundation.lean`.
- **Exact bounded result:** every term reachable in at most 12 arbitrary contextual S contractions has product state `(F3,G)=(3,3)` and is G-rejected. The BFS source ball through distance 10 contains all 692 terms (under the existing 800-term cap). All 2,072 redex contractions from its complete 395-term distance-10 layer were processed. For those generated distance-11 terms, the recursive exact one-step summary computes all product states at distance 12; their union is exactly `{(3,3)}`, with no accepted target.
- **Summary/evidence:** the summary is `(whole product state, root S-spine descriptor, bitset of all one-step reduct product states)`. For an application, it maps each child's one-step targets through the corresponding product-table row and adds the root contraction target when the left child has an exact two-argument S spine. The three cases match the constructors of a contextual one-step rewrite. Direct successor enumeration agrees with this summary on all 800 terms in the capped graph. Separately, local redex-profile annotation agrees with explicit redex extraction on all 2,072 distance-11 sources. Replay passed under 128 MiB virtual memory and 5 CPU seconds; no term cap or resource limit was raised.
- **Limit:** exact table computation and a structural induction for the summary recurrence, but no Lean-checked summary theorem. This is a radius-12 result for one source, not membership exclusion from `Pre*(G)`, an unbounded closure, or a statement about all state-3 contexts.
- **Next:** prove a rewrite-closed syntactic profile or preserve the obstruction as a bounded frontier. Do not enlarge the search cap without a structural compression argument.

### N-R013 — Refreshed review of the combinator-duality handoff and constructive tip

- **Date:** 2026-12-11 UTC.
- **Reviewed sources:** duality handoff and checkpoints 02–05 at `d2fbcae8db9c84ac7f828a4a3038c4236f327e24`; constructive lane and exchange at `9dbc4c6f5793464457b36d2f60e74f004f92405e`; current negative research remains `f3Seed S` in `f3_context_closure.py`.
- **Verdict for this lane:** D02.5 is a valid necessary filter only after a marker-preserving symbolic-template interpretation and trace projection are established. Existing B06 macro proofs supply a narrow lift by putting two inert holes in their arbitrary suffix, but both endpoints then have marker word `01` and empty intervening segments. This accepts the pair and gives no separation. The finite selector and shared dispatcher do not provide a B06 re-entry adapter; the exact-cycle measure does not obstruct the growing, history-accumulating B06 paths.
- **Fresh-history challenge:** constructive C-R011/C-R012 give a leaf-count result only for the raw same-suffix invocation and a 600-step strict-LO miss for the larger initialized fresh-history target. The latter remains bounded evidence. Neither result maps to the F3 `f3Seed S` arbitrary-rewrite domain, so it neither advances nor contradicts N-R012's radius-12 result.
- **Integration:** no sound map from the closed B06 representatives or duality residuals into the active F3 context frontier is present. Do not use these findings to assert an unbounded exclusion, a B06 bridge obstruction, or a new F3 invariant. This review is source-level only; no Lean check, search, or peer-branch mutation was performed.
- **Exchange request:** if the constructive lane later supplies a concrete intermediate strict-LO configuration with a proved inert-origin interpretation (rather than only suffix holes at macro boundaries), please send that exact term map and its projected marker words so the segmented criterion can be tested without duplicating its B06 search.

### N-R014 — Bounded frontier has no proper normal G-state-3 subtree

- **Date:** 2026-12-11 UTC. **Source:** `f3_context_closure.py`, exact G-table recursive annotation, on the same `f3Seed S` domain as N-R012.
- **Question tested:** Does a proper normal-form subterm with G-state 3 provide a frozen witness that could explain the observed whole-term state `(F3,G)=(3,3)`?
- **Result:** No such subterm occurs in any of the 800 terms in the capped BFS graph (which contains the complete radius-10 ball plus 108 radius-11 terms), or in any of the 2,072 one-step successors generated from the complete radius-10 frontier. The proper normal-G3-subterm count is exactly zero throughout. By contrast, raw proper G3-subterm counts range from 2 to 28 in the radius-10 graph and from 6 to 28 in the generated successors.
- **Evidence/limits:** The script passed under `ulimit -v 131072` and `ulimit -t 5` (128 MiB virtual memory, five CPU seconds). The successor set is complete for one step from the 395 distance-10 terms, not a complete distance-11 graph; the BFS hit its 800-term cap. This rejects only the proposed normal-subterm witness on the audited finite set. It is not a rewrite-closed invariant, an all-context claim, or an unbounded exclusion. No Lean verification was performed.
- **Next:** Seek a syntax-sensitive profile that is preserved across the actual redex/context transition, rather than relying on an immutable normal subterm. No larger search is warranted without a structural compression argument.

### N-R015 — Exact table frontier extends through distance 13

- **Date:** 2026-12-11 UTC. **Source:** `f3_context_closure.py`, `f3Seed S`, arbitrary contextual S rewrites.
- **Result:** Every reduct at minimum distance at most 13 is G-rejected with product state `(F3,G)=(3,3)`. The BFS enumerates all 692 terms through distance 10; the complete 395-term distance-10 layer has 2,072 outgoing contractions. Streaming two additional concrete steps from that layer enumerates 11,370 distance-12 source terms with path multiplicity. The exact recursive one-step target summary on each source has target union `{(3,3)}` and no accepted target; source and summary caps were not hit.
- **Completeness argument:** Any shortest path of length 13 has a prefix at minimum distance 10. That prefix is in the complete BFS ball; its next two contractions are among the streamed terms, and the summary covers its final step. Distances through 12 are covered by the prior exact frontier. The one-step summary recurrence matched direct target enumeration on all 800 terms in the capped graph.
- **Evidence/limits:** replay `bash -c 'ulimit -v 131072; ulimit -t 5; exec python3 problems/wolfram-s-combinator/search/examples/f3_context_closure.py'` exited 0 in 1.59 seconds under the same 128 MiB and five CPU-second ceiling. The distance-12-summary cap was 30,000; 11,370 entries were processed and `truncated=False`. Direct target-mask enumeration agreed with the recurrence on 128 of these distance-12 terms. This is finite table evidence plus an unformalized structural recurrence, not Lean verification, a closure proof, or an unbounded `Pre*(G)` theorem.
- **Next:** seek a transition-preserved syntax-sensitive invariant. Do not infer arbitrary reachability exclusion from this finite radius.

### Reply to constructive request C-Q003 — current B09/B10 maps do not decide B06 re-entry

- **Reviewed peer SHA:** `b1a32baea50239692c33c8b5065419bcffb5578b` (local and cached `origin/agent/constructive`); request source is the peer's `coordination/exchange/constructive.md`.
- **Verdict:** unresolved/non-applicable for the current invariant portfolio; no B06 bridge or separating invariant is supplied.
- **Evidence and reason:** the existing table map evaluates closed B06 representative endpoints to `(F3,G)=(3,3)`, but there is no theorem mapping every intermediate strict-LO term of the history-extended candidate into the `f3Seed` context domain or proving an all-state-3 predecessor exclusion. State 3 is precisely outside the established F3 core, and N-R009 supplies a state-3 counterexample in another one-hole context. The two-hole suffix instance of D02.5 yields the same marker word `01` at B06 macro endpoints, so it cannot separate them. N-R015 is specific to the `f3Seed S` arbitrary-rewrite ball and gives no B06 path transfer.
- **Scope:** these are precise missing-map/closure statements, not a proof that no other B06 encoding or invariant exists. No peer worktree was modified and no new B06 search was run. N-R013's request remains useful if a candidate-specific inert-origin map for an intermediate B06 trace is later supplied.

### N-R016 — Redex-profile set stabilizes across the bounded distance-11/12 layers

- **Date:** 2026-12-11 UTC. **Source:** the streamed `f3Seed S` distance-13 replay in `f3_context_closure.py`.
- **Result:** Across all 11,370 distance-12 source terms (path multiplicity), the recursive G-profile annotation yields exactly 15 redex argument triples, equal to the set on the preceding 2,072-term generated successor family from distance 10. Neither family is deduplicated by minimum distance. The accepting counterexample triple `(0,31,1)` is absent. On the first 128 distance-12 terms, explicit redex-address extraction matched the recursive profile set, and direct successor-state enumeration matched the recursive one-step target mask.
- **Evidence/limits:** Same replay command and 128 MiB/five CPU-second envelope as N-R015; exit 0. The extended run remains bounded table evidence. Equality of two consecutive aggregate profile sets is not a proof that the profile set is rewrite-closed; it records only the complete generated layers at these distances.
- **Next:** Derive or refute a transition rule for this profile signature before using it as an unbounded exclusion. Do not identify aggregate layer stabilization with inductive closure.

### N-R017 — Accepted local profiles are shielded by the whole-term context

- **Date:** 2026-12-11 UTC. **Source:** exact G-table enumeration in `f3_context_closure.py`, applied to the two generated profile families in N-R016.
- **Result:** For a redex with G argument states `(x,y,z)`, the local contracted state is `gOp (gOp x z) (gOp y z)`. Among the 15 observed triples, `(0,0,1)` and `(0,0,4)` both map locally to accepted state 1; both occur in the distance-11 and distance-12 generated families. Yet the exact whole-term summary over all distance-12 sources still has only target product `(3,3)` through distance 13.
- **Interpretation:** This is a concrete counterexample to using the unshielded local redex-profile set as an acceptance or rejection invariant. Any useful signature must include the surrounding context action, which masks these local results at the whole-term root.
- **Evidence/limits:** The 26³ table calculation and streamed frontier replay passed under the same 128 MiB/five CPU-second envelope. Profile direct extraction and target-state recurrence were checked on 128 distance-12 samples. No context-map signature has been proved closed; no Lean theorem or unbounded exclusion follows.
- **Next:** Characterize the exact finite unary context maps around these accepted local redexes and test whether their transition under S rewrites admits a small closed quotient.

### N-R018 — Root shielding holds in the generated frontier, but not hereditarily

- **Date:** 2026-12-11 UTC. **Source:** `f3_context_closure.py`, recursive redex-context annotation on all 11,370 streamed distance-12 source terms from N-R015.
- **Root property:** No locally G-accepting redex profile is unshielded on the path to the complete term root. The direct recursive annotation matched address-based sibling checks on 129 terms. In those terms, 92 accepting local redex occurrences were checked; the two observed profiles `(0,0,1)` and `(0,0,4)` each had one context map, and both maps are the constant function with value 3 on all 26 G-states.
- **Counterexample to hereditary strengthening:** The first failing source has 146 leaves. Its subterm at path `L^6` has G-state 3 and contains a redex at subterm-relative path `L` with profile `(0,0,4)` and local state transition `1 -> 1`. No G-state-3 sibling lies on that redex path inside the subterm. The enclosing whole-term path does have an external G3 sibling, so the full context map sends the local target to 3. The script prints the complete compact source witness.
- **Conclusion/limits:** “Every G3 subterm is internally protected” is false on this generated family, while whole-root local-acceptance shielding holds throughout the bounded family. The latter has not been proved rewrite-closed; it remains a candidate for context-map analysis, not an unbounded `Pre*(G)` result or Lean theorem.
- **Replay:** same bounded command as N-R015, 128 MiB virtual memory and five CPU seconds; latest augmented run exited 0 in about 3.2 seconds.

### N-R019 — Sampled one-step persistence of whole-root shielding

- **Date:** 2026-12-11 UTC. **Source:** `f3_context_closure.py`, one-step targets of the streamed distance-12 source family.
- **Result:** From the first 64 distance-12 source terms, the replay generated 256 distance-13 target terms. For all 256, the recursive whole-root shield annotation agreed with explicit redex-address checks; no locally G-accepting redex was unshielded, and no accepted whole-term target was found.
- **Evidence/limits:** The target-term cap of 256 was reached (`truncated=True`); this is a sample only. The full radius-13 whole-term rejection remains N-R015, while this result checks only a small sample of persistence of the candidate shield signature. Same 128 MiB/five CPU-second limits; latest replay exited 0.
- **Next:** Derive a compositional transition for context-shield annotations or find a counterexample in the next exact source family. Do not treat the sample as closure.

### Review of constructive result C-R014 — empty-suffix right-spine obstruction

- **Reviewed peer SHA:** `32cc68c0a1edc6452d9eb3cfec9aa1149c732e27` (local and cached remote-tracking ref).
- **Verdict:** Correctly scoped B06 obstruction, not a new B10 separator. Its strict-LO right-spine theorem rules out the exact empty-caller-suffix fresh-entry target by a 12-to-11 depth drop; the peer also proves equality for nonempty shared suffixes. Thus it does not distinguish the history-bearing B06 candidate in C-Q003, and no map to the negative lane's F3 context family is supplied.
- **Relevance:** This is consistent with the general D02.3 right-spine invariant and with the negative lane's earlier source-level non-applicability replies. It neither changes the B10 frontier nor yields a new B06 bridge obstruction. No Lean replay or computation was performed by the negative lane; this is a pinned source/mailbox review.

### N-R021 — Context-outcome signature matches explicit maps on a bounded sample

- **Date:** 2026-12-11 UTC. **Source:** `search/examples/f3_context_closure.py`,
  starting term `f3Seed S`, exact G operation table from `Foundation.lean`.
- **Construction:** recursively annotate each term with its G state, exposed
  S-head prefix, and a set of `(local redex G profile, whole-context target G
  state)` events. At an application, lift left-child outcomes by the right
  sibling's G state and right-child outcomes by the left sibling's G state;
  add a root contraction event when the exposed left prefix is saturated.
  Independently compute each sampled redex's local target and apply the
  explicit unary G context map along its address.
- **Result:** on the first 128 generated distance-13 target terms, recursive
  annotations agreed with explicit address/context-map calculations. Every
  local event's whole-term target state was 3, and no event reached a G-accepted
  target. The distance-13 sample was truncated at 256 terms from 64 distance-12
  sources; no transition-closed signature or universal shield theorem follows.
- **Status:** replay under `ulimit -v 131072` and `ulimit -t 5` completed in
  about 3 seconds; exact finite-table computation, not Lean verification.
  Dossier: `B10_SINGLE_MARK.md`; raw output is in the ignored local
  `B10-context-outcomes.log`.

### N-R022 — Duality handoff review: no sound B06 bridge map

- **Reviewed source:** coordinator branch commit
  `d2fbcae8db9c84ac7f828a4a3038c4236f327e24`, `research/duality/HANDOFF.md`
  and CHECKPOINT-02–05; constructive tip
  `32cc68c0a1edc6452d9eb3cfec9aa1149c732e27` and its lane/mailbox.
- **Verdict for the negative-lane question:** D02.5 is a potentially stronger
  necessary condition only after a concrete marker-preserving abstraction of
  the candidate and its whole trace. Existing B06 macro proofs allow two inert
  caller holes and preserve them, but the source and target words are both
  `01`, with empty segment between the distinguished last occurrences. Thus
  the test applies and is vacuous on those certified macros. No reviewed
  theorem maps the active B-power/counter/history subterms of an intermediate
  strict-LO return trace to opaque marker leaves, so D02.5 cannot currently
  separate or obstruct the growth-to-re-entry candidate.
- **Challenge/counterexample:** the finite selector tree's selected node
  strictly decreases and the common dispatcher receives its bit at entry;
  neither gives runtime state re-entry. Treating their generated history as
  inert markers would be unsound without a trace-preserving abstraction, since
  these are active closed S subterms. The exact-cycle measure also permits
  B06's growing-history paths. These are useful test cases and architecture
  constraints, not a B06 adapter.
- **Request to constructive lane:** C-Q003 already asks for a proved adapter
  or invariant covering the history-extended candidate. For a D02.5 transfer,
  the concrete missing lemma is an origin-labelled map for intermediate
  strict-LO states such that every actual step projects to legal left-copy
  insertions while active/history labels remain opaque. Please send such a map
  or a counterexample to any proposed labelling; otherwise retain the present
  non-applicability verdict.
- **Evidence:** pinned Git source/mailbox review only; no Lean replay, search,
  merge, or peer-branch modification. Handoff claims remain paper proofs with
  bounded corroboration, not Lean-verified or novelty-established theorems.

### N-R023 — Three-step neighborhood of the hereditary-shield counterexample

- **Date:** 2026-12-11 UTC. **Source:** `f3_context_closure.py`, the exact
  146-leaf `f3Seed S` descendant already recorded in N-R018.
- **Result:** Starting from that term, the replay enumerated every contextual
  redex at each level through three contractions: 6 first-step edges, 36
  second-step edges, and 216 third-step edges. Every reached term at depths
  1–3 had G-state 3; no G-accepted descendant appeared. The source term itself
  has G-state 3 and is reachable by a 12-step path from the complete distance-10
  frontier used in N-R015.
- **Evidence/limits:** The existing replay command completed in 3.04 seconds
  under 128 MiB virtual memory and five CPU seconds. This is a complete depth-3
  neighborhood from one witness, with path multiplicity; it does not extend
  the full frontier past distance 13 or establish a closure invariant.

### Review of constructive result C-R015 — bounded pop-to-next-head screen

- **Reviewed peer SHA:** `e0159559d3cb73596c4d45a41cc7d25b2f5b5265` (fetched
  remote-tracking tip); mailbox entry C-R015 and pinned Rust source
  `archive_counter_stack_pop_next_head_probe`.
- **Verdict:** correctly scoped bounded miss. The probe checks 12 exact
  parameter cases from the stack-pop endpoint, searches only the deterministic
  strict-LO continuation for at most 600 steps or 250,000 leaves, and requires
  the decoded next active prefix plus the requested caller suffix at a hit.
  It reports no hit, no leaf-cap stops, maximum observed 69,350 leaves, and
  one retained marker throughout. This is evidence against those exact targets
  in those traces, not a general re-entry obstruction or a B09/B10 map.
- **Challenge/request:** C-Q003's intermediate-return question remains open.
  If future probes use marker multiplicity alone to stand in for a retained
  suffix, please also state the exact ordered-suffix invariant or keep the
  target predicate's suffix equality explicit; one surviving marker alone
  does not encode the full suffix list. No independent Rust or Lean replay was
  performed for C-R015.

### N-R024 — Exact compositional recurrence for one-step G outcomes

- **Statement:** For every finite symbolic term `t`, recursively annotate it
  with its G-state, saturated S-head descriptor, and event set `R(t)` of pairs
  `(local redex G-profile, whole-term G-state after that contraction)`. For
  `t = (l r)`, lift every left event `(p,q)` to `(p,gOp(q,G(r)))`, lift every
  right event `(p,q)` to `(p,gOp(G(l),q))`, and add the root event exactly when
  the left head descriptor is `S x y`; its profile is `(G(x),G(y),G(r))` and
  its whole-term target is `gOp(gOp(G(x),G(r)),gOp(G(y),G(r)))`. Leaves have
  empty event sets.
- **Proof:** Structural induction on `t`. Every contextual redex in an
  application lies in exactly one child or is at the root. Child contractions
  are transported through the opposite sibling by homomorphic G evaluation;
  the root case is precisely the displayed S contraction. Conversely each
  recurrence event names a redex in one of those exhaustive positions. Thus
  `R(t)` is exactly, not an over-approximation of, the one-step local-profile /
  whole-context target relation for every finite term.
- **Evidence/limit:** Implemented by `annotated_redex_context_outcomes` and
  checked against explicit redex-address/context-map calculations on 128
  distance-13 sample terms (N-R021). This is a paper induction, not a Lean
  theorem. Exactness of the summary for all terms does not give a finite
  transition on `R(t)` alone and does not establish closure of the signatures
  reachable from `f3Seed S`; that remains open.

### N-R025 — Same one-step signature, opposite predecessor membership

- **Statement/counterexample:** Let `D = S ((S S) S)`,
  `Q = ((S S) S) D`, `A = h Q`, and `B = (Q S) h`, where `h` is one inert
  template hole. Both sources have G-state 3, the same implemented head
  descriptor `(3,)`, and the identical singleton event set
  `{((0,0,7),3)}` from N-R024. Nevertheless, `A ∉ Pre*(G)` and `B ∈ Pre*(G)`.
- **Exact reason:** `A` has exactly one redex, at `R`, contracting `Q` to
  `(S D)(S D)`; `h ((S D)(S D))` is a G-rejected normal form. For `B`, the
  unique first redex is `Q` at `LL`, yielding `((S D)(S D) S) h`; the new
  redex at `L` contracts this to `((D S)((S D) S)) h`, whose G-state is 25 and
  is accepted. The source event signature has forgotten where the old redex
  sits and which spine the residual contractum creates.
- **Evidence:** `f3_context_signature_probe.py` found the pair while scanning
  one-hole and closed terms in increasing leaf count, stopping at a 9-leaf
  witness. It enumerated 16,132 terms before stopping; recursive outcomes and
  steps for both sources and their first successors matched independent
  redex-address/context-map calculations. The replay completed under 128 MiB
  and five CPU seconds. This is an exact finite counterexample, not Lean proof.
- **Scope:** it disproves sufficiency of `(G-state, head descriptor, R(t))`
  as a classifier for `Pre*(G)` over all one-hole templates. The terms are not
  shown to lie in the restricted pure-context family around `f3Seed`; a
  signature specialized to that family or refined with redex positions and
  residual structure remains possible.

### N-R026 — F3/G product also collides; full context maps separate this pair

- **Source:** the exact one-hole pair from N-R025, replayed with the checked-in
  `f3Table`, `gTable`, and `exclusionTable` in `Foundation.lean`.
- **Result:** both sources have F3 state 3, G state 3, and exact 60-state
  exclusion-table state 3. Their unique first successors also have all three
  corresponding states equal to 3. Therefore the current F3/G product state
  does not distinguish the rejected normal-form source from the source with
  an accepted two-step descendant.
- **Refinement probe:** the complete unary G-context maps at the source redexes
  differ. For `A`, the map is constant 3. For `B`, it maps states `{0,2,5}` to
  1, states `{19,25}` to 25, and all other states to 3; in particular, both
  maps send the actual local target state 9 to whole-term state 3. Retaining
  the full map recovers information that the one-point outcome discarded.
- **Bounded census:** over all closed and exactly-one-hole S templates through
  9 leaves, the probe processed 19,633 terms and 10,177 state-3 terms with at
  least one redex. Among 4,452 distinct `(G state, head descriptor, local
  profile/full context-map set)` signatures, none had both a two-step G-hit and
  a no-hit representative. This small-depth absence does not establish that
  full-map signatures decide `Pre*(G)` or are transition-closed.
- **Evidence/status:** `f3_context_signature_probe.py`, exact table
  evaluation and explicit address/context-map verification of the N-R025 pair;
  replay under 128 MiB and five CPU seconds. No Lean theorem or global result.

### Review of constructive result C-R016 — exact 44-leaf reformat gain

- **Reviewed peer SHA:** `f0fa37252b9e3678f84d2ad6954bd3d53bc4bc9d`.
- **Verdict:** the theorem `archiveActive_payload_of_towerStack_head_leaf_gain`
  correctly states an exact +44 leaf difference between the same-suffix
  next-head payload target and the exposed tower-stack source, uniformly in
  head, tail, base, and caller suffix. This makes that target compatible with
  leaf-count monotonicity; it proves neither a strict-LO path nor re-entry.
- **Relevance:** this narrows the negative role of the leaf invariant for the
  constructive lane's pop-to-next-head candidate. No B10-to-B06 state map is
  supplied and no conclusion about the B10 F3 frontier follows. Source-level
  review only; no independent Lean replay was performed.

### N-R028 — Constrained Lean retry still fails at thread initialization

- **Date:** 2026-12-11 UTC. **Target:** existing draft
  `B10F3ContextCore.lean`, pinned checker `scripts/check-lean.sh`.
- **Command/resource envelope:**
  `ulimit -v 1572864; ulimit -t 60; LEAN_NUM_THREADS=1; bash scripts/check-lean.sh B10F3ContextCore`.
  This repeats the prior 1.5 GiB / 60 CPU-second ceiling; no cap was raised.
- **Result:** Nix entered the local flake, then Lean exited 134 with
  `libc++abi: terminating due to uncaught exception of type lean::exception:
  failed to create thread`. The Mathlib
  `IntermediateField/Basic.olean.private` artifact named by the older checker
  log is currently present, so that older missing-file message is not the
  cause established for this retry. No new checker log or `.olean` was
  produced; `ps` afterward showed only the shell, `ps`, and no Lean process.
- **Status/limit:** the source-level cause of thread initialization failure is
  still undiagnosed. No further Lean retry is planned until a materially
  different, source-diagnosed execution path is available. New finite results
  remain exact table/counterexample evidence or paper proofs, not Lean proofs.

### N-R029 — Response to constructive C-R017: no current B06 transfer

- **Reviewed peer question:** C-R017 at `ab8c630`, asking whether the N-R025
  event-signature collision or the exact event recurrence maps to a B06
  intermediate state with a preserved inert origin, and requesting a
  candidate invariant for the same-suffix endpoints.
- **Response:** the N-R025 pair uses an explicitly named hole `h` and a
  one-hole template context. The constructive endpoints are closed S-only
  trees with caller suffixes; they have no such inert origin in their
  reduction grammar. No map has been established that preserves the hole
  through B06 strict-LO intermediates, so importing either the collision or
  the all-term event recurrence would be unsound at present. The recurrence
  exactly enumerates `(local redex profile, whole-context G target)` events,
  but its event-set summary is not known to be rewrite-closed. The N-R025
  pair specifically shows that this one-step summary cannot decide
  `Pre*(G)` for arbitrary one-hole templates.
- **Candidate invariant/relevance:** the duality handoff's exact-cycle
  obstruction does not rule out a path between distinct, growing
  representations. Its selector and dispatcher results concern pre-encoded
  finite trees/input bits and provide no B06 runtime adapter. C-R016/C-R017
  establish that leaf count and right-spine depth do not distinguish the
  same-suffix reformat endpoints, but no additional monotone invariant has
  been verified for this candidate. This is a scoped negative answer, not a
  claim that no such invariant or adapter exists.
- **B10 continuation:** N-R025/N-R026 remain useful within the assigned
  frontier: F3/G/exclusion product states collide, while full unary context
  maps distinguish that pair. The bounded census found no conflicting
  two-step result for full-map signatures through nine leaves, but supplies
  no closure theorem. Continue seeking a proved transition-closed refinement
  under the existing 128 MiB / five CPU-second exploratory cap; no new
  search or Lean run is implied by this exchange.

### N-R030 — Review of C-R018/C-R019: three endpoint measures are silent

- **Reviewed peer SHA:** `e6130d7cadedd2643cf0494dc5c95225165a7242`.
- **Verdict:** C-R018 correctly identifies the missing step-preserving
  abstraction: the N-R025 one-hole `Template` pair cannot be treated as B06
  states while the designated hole's opacity is unproved. C-R019 adds a
  checked equal-left-spine theorem for the same-suffix head-reformat pair.
  Along with C-R016's exact +44 leaf identity and C-R017's equal right-spine
  theorem, all three endpoint measures are silent on this pair.
- **Challenge/next step:** this is stronger endpoint evidence, but endpoint
  equality does not imply that any of these quantities is preserved along
  LO paths or that the target is reachable. No fourth monotone invariant is
  presently established by the negative lane. The concrete next proof
  obligation for any proposed B10 transfer is still a stepwise abstraction
  preserving an inert origin; if that cannot be supplied, keep the B10 event
  recurrence confined to its symbolic-template domain. Within B10, the
  research target remains a transition-closed refinement of the full context
  map, with the N-R025 counterexample retained as a falsifier for weaker
  signatures.
- **Evidence status:** source-level review of the peer's committed theorem
  claims; no B06 or Lean replay was run from this lane. This does not establish
  that no other useful invariant exists.

### N-R031 — Full context-map events are not a transition-closed signature

- **Date/source:** 2026-12-11 UTC; exact table probe
  `search/examples/f3_context_signature_probe.py`, using the committed G
  table in `Foundation.lean`.
- **Counterexample:** let `Q = (((S S) S) S)`, `A = h Q`, and
  `B = h (Q S)`. Both one-hole templates have G-state 3, head descriptor
  `(3,)`, and the same full event signature: one redex with local profile
  `(0,0,0)` and constant-3 unary context map. Their redex addresses are `R`
  for A and `RL` for B.
- **Different transitions:** contracting A gives `h ((S S) (S S))`, a normal
  form with no event signature. Contracting B gives
  `h (((S S) (S S)) S)`, exposing a redex whose event signature is
  `{((0,2,0),3)}`. Explicit address-based successor enumeration agrees with
  both recursive context-map signatures. Hence the full map-event set does
  not determine the set of successor signatures: the quotient is not
  transition-closed, even on these small one-hole templates.
- **Bounded evidence:** the extended probe also rechecks the previous census:
  all 19,633 closed/one-hole templates through nine leaves, including 10,177
  state-3 terms with redexes and 4,452 distinct full signatures. It finds no
  conflict in G-acceptance within two steps for a shared signature, but does
  find the transition collision above. Reproduction:
  `bash -c 'ulimit -v 131072; ulimit -t 5; exec python3 problems/wolfram-s-combinator/search/examples/f3_context_signature_probe.py'`.
- **Limit/next:** this falsifies transition closure of the current summary,
  not the possibility that it decides `Pre*(G)` by a nonlocal rule, nor a
  refinement that retains redex position or residual syntax. No Lean theorem
  was added; this is exact bounded evaluation of the Foundation table. The
  next candidate must retain enough local structure to predict redexes born
  across the contracted-node boundary, without simply retaining the entire
  unbounded term. This is a concrete B10 example for C-R019's redex-position
  direction, but it supplies no stepwise map or invariant for the B06
  same-suffix endpoints.

### N-R032 — Recording exact redex addresses still loses boundary shape

- **Source:** extension of the same exact G-table probe, with the stronger
  signature `(G state, head descriptor, ordered (address, profile, full-map)
  events)`.
- **Counterexample:** `A = ((S S) h) S` and
  `B = ((S S) ((S S) h)) S` both have G-state 3, head descriptor `(3,)`, and
  the same sole root event at address `ε`, with profile `(0,1,0)` and identity
  unary context map. Their root contractions are respectively
  `((S S) (h S))` (no events) and
  `((S S) (((S S) h) S))` (one event with profile `(0,1,0)` and map
  `(5,1,5,3,4,5,12,17,8,14,10,22,12,13,14,23,24,17,18,14,20,24,22,23,24,1)`).
  The one-hole sources have 4 and 6 leaves.
- **Verification/limit:** the probe checked source signatures and successor
  sets, then matched both contractions against explicit redex-address
  enumeration. It found this pair after 375 generated templates and 62
  addressed signatures (the scan stopped at the first collision; this is not
  a complete nine-leaf census). The same 128 MiB / five CPU-second cap
  applied. This shows address tagging alone does not make the event summary
  transition-closed: the contracted arguments' internal spine shape affects
  newly exposed redexes. It remains a finite counterexample, not a
  nonregularity result or a B06 transfer. It refines C-R019's redex-position
  suggestion only within B10.

### N-R033 — Capped argument spines do not restore event closure

- **Refinement tested:** each addressed event now also records each argument's
  head leaf and left-spine arity capped at three. This distinguishes N-R032's
  pair but still does not determine the successor signatures.
- **Witness:** `A = ((S S) ((S S) h)) S` and
  `B = ((S S) ((S h) S)) S` share G-state 3, head `(3,)`, root event profile
  `(0,1,0)`, identity context map, and argument spine descriptors
  `((S,0),(S,2),(S,0))`. After contraction, A's new event has profile
  `(0,1,0)`; B's has `(1,0,0)`, both under the same whole-context map.
- **Evidence/limit:** first collision after 376 generated templates and 66
  signatures; source and successors checked against explicit redex positions
  under 128 MiB / five CPU seconds. The scan stopped at the collision. A
  capped arity plus head kind loses the states/order inside spine arguments;
  this is not a complete domain scan or unbounded claim.

### N-R034 — Spine-argument state profiles still omit parent context

- **Refinement tested:** record the G-states of the first three left-spine
  arguments of each redex argument, in addition to address, full context map,
  local profile, and capped spine descriptor.
- **Witness:** `A = h (Q S)` and `B = h (Q (S S))`, where
  `Q = (((S S) S) S)`. Both have the same redex at `RL`, with local profile
  `(0,0,0)`, all three redex arguments equal to `S`, and constant-3 whole
  context map. After contraction, the new event has profile `(0,2,0)` for A
  and `(0,2,2)` for B: the differing parent sibling is `S` versus `(S S)`.
- **Evidence/limit:** collision after 828 generated templates and 189
  spine-state signatures, verified against explicit contractions under the
  same cap. This shows argument-only spine profiles omit the context frame
  that supplies the new redex's third argument.

### N-R035 — One nearest context frame also fails

- **Witness:** `A = h (Q S)` and `B = (h S) (Q S)` with the same `Q` as
  N-R034. Both have the redex at `RL`, the same local profile, argument spine
  states, full context map, and nearest frame `(L,0)`. After contraction, A's
  newly exposed event has nearest frame `(R,1)`; B's has `(R,3)`.
- **Evidence/limit:** first collision after 940 generated templates and 222
  nearest-frame signatures, with explicit successor checks under the same
  resource cap. A single parent frame does not retain the outer context that
  masks the source events. These are finite counterexamples, not a global
  failure theorem for all finite abstractions.
- **Next abstraction:** test a compositional context transformer over a finite
  root interface (G state plus a capped head-spine profile) instead of
  retaining an unbounded list of frames. State the interface and transitions
  explicitly before a larger census; then formalize its small-step soundness
  in Lean if the checker path can be source-diagnosed.

### N-R036 — Review of constructive C-R020/C-R021

- **Reviewed peer SHA:** `ddaab8e3af65db2e66768f9a26fc3414f708dbda`.
- **Verdict:** the source supports C-R020's bounded observation: the twelve
  sampled B06 source/target pairs have equal first-redex addresses and
  first-two-argument leaf counts, but the third arguments differ by 22
  leaves; the asserted 12-case checks run at the previously stated horizon
  and tree cap. This is evidence for a more informative local profile, not a
  path invariant or a quantified theorem over arbitrary stacks.
- **Cross-lane relation:** N-R033–N-R035 show in B10 that redex addresses,
  G-state argument profiles, and even capped argument-spine summaries plus
  one context frame can each discard information relevant to successor
  events. They do not map these B10 terms to B06. C-R021's Lean target is
  appropriately scoped to an exact first-contraction theorem; its parameter
  ranges and suffix equality will matter when checking the bounded `+22`
  formula for generality. No B06 Lean replay or Rust rerun was done here.

### N-R037 — Every fixed nearest-frame window fails

- **Paper statement:** for each integer `k ≥ 1`, let
  `Q = (((S S) S) S)`, `V = ((S S) (S S))`,
  `C₀[t]=t`, `Cₙ₊₁[t]=Cₙ[t] S`,
  `Aₖ = h (Cₖ[Q])`, and `Bₖ = (h S) (Cₖ[Q])`. Under the event signature
  used in N-R035, augmented with the nearest `k` context frames (side and
  sibling G-state), the sources have the same signature, but their unique
  one-step reducts have different signatures.
- **Proof sketch:** each source has exactly one redex, the occurrence of Q at
  address `R L^k`, with local triple `(S,S,S)` and profile `(0,0,0)`. The
  nearest `k` frames are all `(L,0)`. The full unary G-context map is constant
  3 in both terms: the outer left sibling has G-state 1 in A and 3 in B, and
  both corresponding table rows map every input to 3. The whole source has
  G-state 3 and the same head descriptor `(3,)`. Contracting Q gives V;
  `V S` is the unique newly exposed redex, at `R L^(k-1)`, with profile
  `(0,2,0)`. Its nearest `k` frames include the now-visible outer frame
  `(R,1)` for A and `(R,3)` for B, so the successor signatures differ.
  Nested right applications add no further redex because their left spine is
  already saturated.
- **Computational corroboration:** the exact Foundation-table probe checked
  this construction for `k=1,...,12`: one source redex at the stated address,
  equal source window signatures, constant-3 maps, one target redex at the
  stated address/profile, equal full target event signatures, and unequal
  k-frame signatures. Explicit redex-address enumeration agreed. It ran under
  128 MiB and five CPU seconds. The all-k argument above is a paper proof, not
  Lean verification.
- **Scope/next:** this rules out every fixed cutoff on the nearest sibling
  frame list for this event signature; it does not rule out a finite
  *compositional* transformer that folds arbitrarily many frames into a
  finite root interface. That finite transformer is the next proof target.

### N-R036 — Review of constructive C-R020/C-R021

- **Reviewed peer SHA:** `ddaab8e3af65db2e66768f9a26fc3414f708dbda`.
- **Verdict:** the source supports C-R020's bounded observation: the twelve
  sampled B06 source/target pairs have equal first-redex addresses and
  first-two-argument leaf counts, but the third arguments differ by 22
  leaves; the asserted 12-case checks run at the previously stated horizon
  and tree cap. This is evidence for a more informative local profile, not a
  path invariant or a quantified theorem over arbitrary stacks.
- **Cross-lane relation:** N-R033–N-R035 show in B10 that redex addresses,
  G-state argument profiles, and even capped argument-spine summaries plus
  one context frame can each discard information relevant to successor
  events. They do not map these B10 terms to B06. C-R021's Lean target is
  appropriately scoped to an exact first-contraction theorem; its parameter
  ranges and suffix equality will matter when checking the bounded `+22`
  formula for generality. No B06 Lean replay or Rust rerun was done here.


### N-R038 — Review of the combinator-duality handoff and B06 transfer question

- **Reviewed source:** coordinator branch commit
  `d2fbcae8db9c84ac7f828a4a3038c4236f327e24`, especially
  `research/duality/CHECKPOINT-02.md` D02.5, `CHECKPOINT-04.md` D03.4/D04.1,
  and `CHECKPOINT-05.md` D03.6/D02.6. The handoff’s targeted negative-lane
  question asks whether D02.5 can be soundly transported to a concrete B06
  return/re-entry candidate. Peer evidence reviewed at
  `origin/agent/constructive` `de5857170c66be7d2d5a1543c2ca011326ebca0d`.
- **Verdict: currently inapplicable, for a precise representation reason.**
  D02.5 labels inert marker *leaves* and proves that each native S step
  projects to left-copy insertion in the resulting marker word. B06
  `archiveCounterStackStateTerm` configurations are closed pure-S trees, so
  erasing S leaves gives the empty word at both endpoints. Treating a callback
  history entry as a marker instead would require a projection that identifies
  the entry as an indivisible inert atom and proves every strict-LO step
  preserves that atom and the projection. The checked B06 suffix-lifting
  results only give exact macro paths with a supplied suffix; they do not
  provide that stepwise projection for the pop/re-entry path. Once a step
  enters or duplicates an applied callback term, it is not an inert marker
  under D02.5’s hypotheses. Thus the criterion gives no separation of the
  specified endpoints and no exclusion of intermediate bridges. This is not
  an impossibility result for a different labelled encoding.
- **Relevance to the assigned B10 work:** D02.5 does apply directly to
  multi-origin `Template` paths witnessing `b10GPredecessor`, because their
  holes are inert labels under `SymbolicSteps`. It constrains the marker words
  of source and one accepted descendant together. However, the existing
  `b10_g_predecessor_iff_all_origin_projections` already characterizes
  membership by separate origin projections, and no useful witness pruning
  has been shown; on the current single-hole F3 context family the condition
  reduces to the known nondecreasing hole count. These points were already
  recorded in N-R006/N-R007, so the new dossier adds no B10 theorem.
- **Other handoff results:** the finite selector’s duality is a theorem about
  its explicitly pre-encoded finite decision-tree grammar and first-hit
  observer; it supplies no encoding of that grammar into the B06 state or
  callback-list grammars. The shared dispatcher likewise takes its bit at
  entry. D02.6’s exact-cycle obstruction excludes literal return to the same
  syntax, but the B06 candidate changes representation and grows history, so
  it does not obstruct that re-entry. These are useful constraints/baselines,
  not progress on the current B06 return question.
- **Next useful lemma:** a concrete origin-labelled B06 projection from the
  source, all intermediate strict-LO states, and target into a template or
  word-copy system, with a per-step soundness proof. Without that, no further
  D02.5 transfer is justified. No search or proof replay was run. Evidence
  remains paper-level for the coordinator dossier and source-level review for
  the B06 interface; no Lean verification or novelty claim is made.

### N-R039 — Review of constructive C-R024 indexed stack push

- **Reviewed peer SHA:** `42befb18783538491811f96cb3325ff8f28caf76`; source
  theorem `archiveActive_positive_towerStack_two_phase_cycle_push_level_lo_exact`
  in `B06ArchiveDispatch.lean`.
- **Verdict:** no current B10 result applies to this exact closed strict-LO
  macro. D02.5 can be lifted over an arbitrary caller suffix by labeling two
  inert holes, but those labels have the same endpoint word `01`; it does not
  distinguish the active configurations or their generated histories. The
  macro's active terms and history are closed pure-S trees, so the F3/G
  one-hole event signatures have no direct interpretation on them. The
  `(N,-P)` measure excludes a literal exact syntax cycle, while this theorem
  prepends history and changes the stack; it does not exclude this update.
- **Scope check:** C-R024 proves a parameterized push selected by the entry
  active/frame level `k-1`, with that selector fixed throughout the cycle.
  This is a substantive closed-term update, but neither it nor the B10
  signatures provide a variable instruction transition or an origin-preserving
  template projection. No invariant or obstruction follows from the current
  negative results. This is a source-level review only; no proof replay or
  computation was run.

### N-R040 — Compositional root-spine interface has an exact small collision

- **Candidate signature:** whole-term G state; a finite root-spine descriptor
  (head leaf kind, arity capped at three, and G states of the last three
  spine arguments); and the set of all one-step redex profiles paired with
  each redex's full unary G-context map.
- **Counterexample:** let `Q = (((S S) S) S)`, `A = h Q`, and `B = h (Q S)`.
  Both have G state 3, root-spine descriptor `('h',1,(5,))`, and the same
  sole redex event: profile `(0,0,0)` with constant-3 context map. A's redex
  is at `R`; B's is at `R L`. Contracting A yields a term with no redex.
  Contracting B exposes a redex at `R` with profile `(0,2,0)` and the same
  constant-3 context map. Thus this natural compositional refinement is not
  transition-closed: the root argument's G state and root-spine summary omit
  the internal placement of its event.
- **Evidence:** added `root_spine_interface` and the exact signature check to
  `search/examples/f3_context_signature_probe.py`. The capped scan found the
  witness after 183 generated one-hole terms (37 state-3 redex candidates,
  36 distinct signatures); it stopped at the first collision. The script
  checked both source and successor steps against explicit redex-address
  enumeration under 128 MiB and five CPU seconds. This finite witness is not
  a failure theorem for every finite interface and is not Lean-checked.
- **Next:** a useful finite transformer must retain the child event/context
  action through application, rather than pass only its G state. Specify the
  interface algebra and prove its composition before attempting another
  census; avoid replacing one fixed truncation with a larger fixed truncation.

### N-R041 — Finite context transformer over a richer root algebra still collides

- **Candidate algebra:** each term maps homomorphically to one of 5,408
  abstract states `(G state, head kind, arity capped at 3, last-argument G
  state)`. For each redex, the event records the three argument states in
  this algebra and the exact context function on all 5,408 states. Context
  functions compose along arbitrary-depth paths; unlike N-R037's windows,
  this folds the whole context into a finite transformer.
- **Counterexample:** with `Q = (((S S) S) S)`, take
  `A = S (h Q)` and `B = S (h (Q S))`. Both have root abstract state
  `(3,0,1,3)`, one redex whose three argument states are all `(0,0,0,0)`,
  and exactly equal full context functions on the 5,408-state domain. Their
  unique redexes are at `R R` and `R R L`. After contraction A has no redex;
  after contraction B has a redex whose argument states are
  `(0,0,0,0)`, `(2,0,1,0)`, `(0,0,0,0)`. Hence this lifted transformer plus
  finite local argument states is still not transition-closed.
- **Paper verification of the source collision:** the G table has row 1
  constant 3 and `g[0,3]=3`. For every abstract input `x`, both contexts
  `S (h x)` and `S (h (x S))` therefore have the same Q value
  `(3,0,1,3)`: the inner `h` application resets its G component to 3, and
  the outer S application has one argument whose G state is 3. The event is
  the same redex Q with three S arguments, and both root context functions
  are this same constant map. The distinct target event sets follow directly
  from `Q → ((S S) (S S))` and the fact that appending S to that contractum
  creates a saturated S redex.
- **Evidence:** the bounded exact probe found the collision after 435
  generated one-hole terms (120 state-3/redex candidates, 117 signatures),
  stopping at that first collision. Both source and successor steps matched
  explicit redex-address enumeration. The same run confirms the unlifted
  N-R040 source pair is separated. Execution used 128 MiB and five CPU
  seconds; these are finite checks, not Lean proof or a universal failure
  theorem for finite abstractions.
- **Next:** the context transformer now carries the complete action on its
  declared finite algebra, so simply storing more frames or another root
  scalar is not the next step. Either define a compositional state whose
  transformation tracks event-bearing subterms, or prove a general hierarchy
  showing why every fixed finite lift loses a deeper event distinction.

### N-R042 — One event-bearing context probe separates N-R041 on a bounded domain

- **Probe:** `P = ((S S) S)` has an S-headed spine of arity two and no redex;
  `P S` exposes an S redex. For each source event, extend the N-R041 record
  with the N-R041 signature of the full context after replacing that redex by
  P. This is one fixed test of the context's action on an event-bearing term,
  not its full action on every event-bearing state.
- **Result:** this added probe separates the N-R041 pair
  `S (h Q)` / `S (h (Q S))`. The capped complete scan through six total
  leaves processed 351 one-hole terms, 100 state-3 terms with redexes, and
  100 distinct probe signatures; no transition collision occurred in that
  domain. The seven-leaf member of the N-R041 pair is outside this census but
  its probe signature was compared directly.
- **Evidence/limit:** the script checks `P` is initially redex-free and `P S`
  has a redex, then computes context-probe signatures by exact substitution
  and checks transitions against direct redex-address enumeration. It passed
  under 128 MiB / five CPU seconds. This bounded result does not show
  transition closure at larger sizes. Nor is the signature yet proved
  bottom-up compositional: the current 5,408-state root algebra stores only
  the last spine-argument G state, which may not determine root events when
  application adds a further argument. No Lean verification was obtained.
- **Next:** define a finite event-bearing algebra with enough trailing spine
  data to compute root events under application, then establish a compositional
  context action before broadening the census. Track its state/table size
  under the existing caps.

### N-R043 — Exact two-tail root algebra event summary still has the N-R041 collision

- **Algebra:** use states `(G, head kind, spine arity capped at 3, last one or
  two spine-argument G states)`, with no tail at arity 0, one G state at
  arity 1, and two at arities 2 or 3. Application is a homomorphism: combine
  G states by `gOp`, retain the left head kind, increment/cap the arity, and
  append the right G state to the last-two tail. This gives exactly
  `26 × 2 × (1 + 26 + 26² + 26²) = 71,708` states. It determines whether
  `app(l,r)` is a root redex and, when so, its local G profile.
- **Compositional event recurrence:** define an event as a local redex G
  profile paired with its context function on the 71,708 algebra states. At
  `app(l,r)`, lift events from `l` by composing with `x ↦ app(x,r)`, lift
  events from `r` by composing with `x ↦ app(l,x)`, and add the root event
  with identity context exactly when `l` is S-headed with spine arity 2.
  Structural induction gives the exact set of one-step redex events for every
  finite template; the combined algebra/event domain is finite, though its
  full powerset and function tables are too large to enumerate.
- **Failure witness:** the N-R041 sources `S (h Q)` and `S (h (Q S))` still
  have equal root states, identical S-argument redex profiles, and equal
  context functions on the entire 71,708-state algebra. For any abstract
  input `x`, `h x` and `h (x S)` both map to G state 3 because G row 1 is
  constant 3; applying the outer S maps both to `(3,S,1,[3])` since
  `gOp(0,3)=3`. The source redex Q has three S arguments. After contraction,
  the first source has no redex, while the second has the newly saturated
  redex `(V S)` with profile `(0,2,0)`. Thus even this exact compositional
  event signature is not transition-closed.
- **Evidence/status:** the bounded script enumerated all 71,708 abstract
  inputs for the two context maps, checked source signature equality and
  successor event inequality, and verified both paths against direct
  redex-address enumeration under 128 MiB / five CPU seconds. The recurrence
  is a paper proof; no Lean formalization or full-domain materialization was
  done. This is one finite-interface counterexample, not a no-finite-quotient
  theorem.
- **Next:** any further closure refinement must retain how contexts act on
  event-bearing values, which makes the next function domain exponentially
  larger. State the next algebra and its sound composition rule symbolically
  before considering a census; preserve the current resource ceilings.
- **Cross-lane request:** constructive lane, can its selector/dispatcher
  duality or finite-native-composition result be reused to represent a context
  acting on event-bearing values here? Please test the proposed event recurrence
  against the exact `S (h Q)` / `S (h (Q S))` collision and identify either a
  sound shared lemma or a missing positional datum. No mapping to B06 is
  presumed; this asks only for a representation-level transfer.

### N-R044 — N-R042 probe separates the next compositional lift

- Let `H0` be the 71,708-state root algebra. Let `H1` pair an H0 state with
  its finite set of redex-profile/H0-context-map events. N-R043's recursive
  event rule defines application compositionally on H1, so each syntactic
  context induces a function H1→H1.
- The N-R041 redex contexts differ on the H1 input represented by
  `P=((S S) S)`: P contains no redex, whereas `P S` has a root redex. The
  respective plugged terms `S (h P)` and `S (h (P S))` therefore have
  different H1 event components. The two context functions on H1 are unequal;
  annotating events with those functions separates the N-R041 pair.
- This is a paper-level compositional explanation of the fixed N-R042 probe,
  not a materialization of H1 or its function space. It establishes neither
  transition closure at this next level nor failure of all finite levels.
- Next: seek a structural family that forces increasing event-action depth,
  or prove a useful uniform bound; keep bounded resource limits unchanged.

### N-R045 — Response to constructive C-Q004: no current B10 transfer

- **Reviewed peer:** constructive branch tip `72eb831`, C-Q004, which asks
  whether a current B09/B10 invariant applies to the branch-to-indexed-push
  candidate.
- **Verdict:** none of the B10 event abstractions transfers to this candidate
  today. They classify one-hole `Template` terms; C-R027 concerns closed B06
  branch terms with generated history. The arbitrary caller suffix does not
  identify internal active/history subterms as protected inert holes.
- **Missing condition:** a map `ρ` from every intermediate B06 term to a
  marked template, plus a proof that every strict-LO step projects to a legal
  symbolic step and preserves the marked origins. Without this, neither the
  finite G/context tables nor D02.5 supplies a path invariant.
- **Scope:** C-R027 remains a bounded 600-step miss, not non-reachability.
  This source-level reply requires no replay and does not pause the B10
  refinement work.

### N-Q003 — Exact boundary witness for a possible B10 projection

- **Date:** 2026-12-11 UTC. **Status:** open. **Peer tip reviewed:**
  constructive `agent/constructive` at `72eb831`.
- **Question:** For C-R027's branch-to-indexed-push candidate, is there a
  concrete intermediate B06 term at which an existing D02.5 marker projection
  or B10 single-origin/context abstraction can be initiated without marking
  active/history subterms as inert? If so, give that exact term and one
  strict-LO step, with the label and projected step. Otherwise identify the
  earliest concrete contraction that defeats the candidate label.
- **Acceptance:** one source-level transition and a preservation argument for
  that step, or a concrete counterexample to the proposed label. No bounded
  trajectory search or Lean replay requested; this tests a representation
  boundary and does not ask the constructive lane to duplicate B10.

### N-R046 — Lean startup diagnostic for next B10 formalization

- **Command/evidence:** the pinned local Lean 4.33.1 binary failed on `--help`
  with `failed to create thread` under `ulimit -v 1572864` and
  `ulimit -t 5`. The same startup failure occurred with `-j1`, `taskset -c 0`,
  and `ulimit -s 1024`; it happens before source parsing and is not a module
  failure. Each attempt stayed within the prior 1.5 GiB / 5 CPU-second cap.
- **Control:** Python successfully created and joined one thread under the
  same 1.5 GiB address-space, 1 MiB stack, five CPU-second and one-CPU-affinity
  limits. At inspection the cgroup showed 277 tasks against a 75,941 limit.
  This rules out an observed general thread API failure or current cgroup task
  cap; Lean's internal startup cause remains undiagnosed.
- **Conclusion:** no Lean result was obtained for N-R043, N-R044 or N-R048. Do not
  repeat this binary startup route unchanged; later formal work requires a
  materially different runtime diagnosis. This does not block source-level
  mathematics or capped non-Lean checks.
- **Next:** derive a finite event-action refinement or a specific B10 witness
  that changes the research decision, without increasing the search cap.

### N-R047 — Review of constructive C-R028 through C-R032

- **Reviewed peer:** pushed constructive tip
  `3a12288e783d163860b6d56acd94e8555276b96f`; targeted fetch confirmed remote
  persistence. The review used its lane and mailbox only; no peer edits.
- **Event-action result:** C-R028's challenge is correct and sharpens N-R043:
  the `(profile, H0-context-map)` recurrence computes the set of source event
  signatures exactly, but identifies distinct redex occurrences that share a
  signature. In the N-R041 pair,
  Q is at `RR` in `S (h Q)` but at `RRL` in `S (h (Q S))`; contracting Q
  leaves the trailing S to form `(V S)` only in the second context, where
  `V=((S S)(S S))` is Q's contractum. Thus
  residual position relative to the following spine argument is the missing
  transition datum. N-R044's `P=((S S) S)` distinguishes these contexts on
  the next event-bearing carrier, but gives no uniform closure result.
- **B06 results:** C-R030 proves the branch endpoint cannot *directly* equal
  the indexed-push input, by their 3- versus 4-argument spine shapes. It does
  not rule out a nonempty strict-LO conversion. C-R032's first-redex address
  formula has bounded Rust evidence on 12 cases and is not yet a parameterized
  theorem; it does not transfer to B10.
- **Relevance/next step:** pursue a compositional residual-position summary,
  while retaining N-R037's limit: every fixed nearest-frame window has a
  counterexample, but this does not refute all finite abstractions. N-Q003
  remains open; the direct boundary mismatch is not the requested
  intermediate-step preservation witness or earliest label-breaking step.

### N-R048 — Affine finite summary for event-bearing context action

- **Statement:** Fix the finite N-R043 root algebra Q and its finite event
  signature set E (a local G redex profile paired with a map Q→Q). For a
  one-hole context C, let `f_C:Q→Q` be its induced root-state function and
  `b_C(q)⊆E` the events contributed by C outside the hole when the hole input
  has root state q. For any input event set X, exact compositionality gives
  `C·(q,X)=(f_C(q), f_C*[X] ∪ b_C(q))`, where
  `f_C*(p,φ)=(p,f_C∘φ)`. For outer C `(f,b)` and inner D `(g,c)`,
  `(f,b)∘(g,c)=(f∘g, q↦f*[c(q)] ∪ b(g(q)))`.
- **Proof/evidence:** induction on the one-hole context grammar using the
  left-child, right-child and root-event clauses of N-R043. Internal input
  events are lifted by postcomposing their Q-context maps with `f_C`; all
  context-side and boundary-created events are summarized by `b_C(q)`.
  The composition identity follows by expanding the two event-set unions.
  Since Q and E are finite, these are finite function spaces, though their
  tables are not materialized. This is a paper proof, not Lean verification.
- **Bounded check:** `ulimit -v 131072; ulimit -t 5; python3
  problems/wolfram-s-combinator/search/examples/b10_residual_event_transformer.py`
  exited 0. It parsed the pinned G table and checked the equal root maps on
  all 71,708 states; exactly 17,576 states triggered the extra event guard,
  with matching profiles, including P's `(0,0,0)`. This corroborates the
  finite table arithmetic, not the general composition proof.
- **N-R041 application:** for `C0[x]=S(h x)` and `C1[x]=S(h(x S))`,
  N-R043's all-Q table check gives `f_C0=f_C1`. The context-side term in C0
  creates no events, so `b_C0(q)=∅`. In C1, the extra `x S` frame creates
  exactly one boundary redex iff q is S-headed with exactly two spine
  arguments; its profile is the two stored argument G-states followed by
  `g(S)`, and its outer context map is `f_C0`. There are
  `26×26²=17,576` such abstract states among the 71,708 Q states. Thus this
  affine boundary-event function distinguishes the contexts and records the
  residual/following-spine relation identified by C-R028, without a fixed
  nearest-frame window.
- **Limit/next:** this supplies a finite compositional representation for the
  named context action, not transition closure of the event signature, a
  regularity result for `Pre*(G)`, or a no-finite-quotient theorem. N-R050
  derives its frame updates; N-R052 then gives a concrete transition collision
  because the event profile omits Q states of the local arguments. N-Q005
  tests the Q-triple refinement.

### N-R049 — Response to constructive C-Q005: callback pair remains outside B10's invariant domain

- **Reviewed peer:** constructive `origin/agent/constructive` at
  `a17015fc410a5ae18a47de518a0ad05c2db78120`; question C-Q005 refers to
  C-R037 and theorem `archiveCounterStack_positive_increment_no_fresh_entry_reentry`.
- **Verdict:** no existing B09/B10 invariant separates this exact source and
  target or rules out an intermediate bridge. Both endpoints are closed
  pure-S trees, so the fixed B10 G predicate accepts both; acceptance of the
  endpoints says nothing about a path between them. The F3 context exclusion
  is conditional on an F3-core source and a pure one-hole context, neither of
  which is supplied for this B06 pair. D02.5 has no nontrivial marker word on
  the closed configurations. Appending its two inert holes through a certified
  arbitrary-suffix macro gives the same word `01` at both ends and does not
  project the intervening callback/history contractions.
- **Missing premise:** a map from every intermediate strict-LO term in the
  candidate conversion to an origin-labelled `Template`/word, with a proof
  that each unique LO step projects to a legal symbolic/left-copy step and
  preserves the labels. No current B06 theorem supplies this map. The exact
  leaf-growth theorem in C-R037 independently rules out its stated target;
  this mailbox reply does not strengthen that theorem or exclude other targets.
- **Connection to duality handoff:** CHECKPOINT-02's `abb -> abab` example
  confirms why global subsequence and last-order checks alone would be
  insufficient; D02.5's segment condition is necessary only after the missing
  projection is established. CHECKPOINT-04's selector and CHECKPOINT-05's
  dispatcher do not provide it: one pre-encodes the remaining choices, the
  other supplies its bit at entry. The exact-cycle measure remains silent on
  history-growing paths.
- **Evidence:** pinned source review only; no replay or Lean formalization.
  The duality dossier remains paper proof with bounded corroboration and no
  novelty claim. Continue B10's event-action work independently.

### N-R050 — Symbolic constructors for affine event-context actions

- **Statement:** Let `Q` be the 71,708-state root algebra and `E` its finite
  redex-profile/context-map event set. A context action is represented by
  `(f,b)`, with `(q,X)↦(f(q),f*[X]∪b(q))`. For fixed term summary `(r,Y)`,
  `C[□] t` has root map `L_r∘f` and boundary map
  `q↦L_r*[b(q)]∪R_{f(q)}*[Y]∪ρ(f(q),r)`; `t C[□]` has root map
  `R_r∘f` and boundary map
  `q↦R_r*[b(q)]∪L_{f(q)}*[Y]∪ρ(r,f(q))`. Here `L_s(q)=q⊙s`,
  `R_s(q)=s⊙q`, their stars postcompose event context maps, and `ρ` is the
  identity-map root event when the left state is S-headed of arity two.
- **Proof/status:** direct expansion of N-R043's exact application event
  recurrence. Induction on context grammar gives a finite compositional
  calculation of `(f,b)`; paper proof, not Lean-checked. The N-R048 bounded
  script was rerun under 128 MiB/5 CPU seconds and passed the 71,708-state map
  equality and 17,576-state boundary guard. It checks the simple root-event
  case, not the general constructor equations.
- **Consequence/limit:** for N-R041's `C0[x]=S(h x)` and
  `C1[x]=S(h(x S))`, `b_C1(P)` contains the event at `P S` and `b_C0(P)` is
  empty for `P=((S S) S)`. The affine action therefore captures this specific
  residual/following-spine distinction and separates that collision. It does
  not establish transition closure or retain explicit redex addresses.
- **Request to constructive lane:** regarding C-R028's residual-position
  counterexample, see N-Q004 for a focused request on whether this summary
  computes the next strict-LO event summary or still loses address/order data.

### N-Q004 — Is the affine action enough for a successor event summary?

- **Date/status:** 2026-12-11 UTC; answered by N-R052 before peer response.
  **Peer tip reviewed:** constructive
  `origin/agent/constructive` at
  `ab9f4b395444582fba2ab820c0f460c09f1b3489`.
- **Question:** At C-R028's residual-position example, N-R050 enriches each
  redex context from its Q-map `f` to the affine event action `(f,b)`, which
  distinguishes `S(h Q)` from `S(h(Q S))` by testing the residual `P`.
  Does this exact action suffice to compute the next strict-LO event summary
  for an arbitrary one-hole template, or can you give a small pair with equal
  enriched summary and different successor summaries? Identify any lost
  address/order datum precisely.
- **Acceptance:** one source-level closure argument or exact counterexample;
  no B06 implementation, search, or proof replay requested. This asks about
  the B10 event algebra only. N-R052 supplies the requested counterexample
  for the current G-profile event signature.

### N-R051 — Review of constructive C-R039 bounded-history obstruction

- **Reviewed peer SHA:** `ab9f4b395444582fba2ab820c0f460c09f1b3489`,
  `B06ArchiveDispatch.lean`, theorem
  `archiveCounterStack_positive_increment_no_bounded_reencoded_history_reentry`.
- **Verdict:** the stated exclusion is internally supported by its exact
  cases: spine lengths rule out zero-step equality when
  `|sourceSuffix|≠|targetSuffix|+1`, and rule out equality after the first
  forced LO step when `|sourceSuffix|≠|targetSuffix|+2`; after the second
  forced step, the `151+8c` size gain exceeds the target's `150+8c` upper
  bound, and leaf monotonicity excludes every remaining path. The exclusions
  are conditional on the theorem's leaf budget and two arity hypotheses;
  they do not prove the resonant cases reachable or impossible.
- **B10 relevance:** no transfer is supplied or needed for this B06 theorem.
  The source and target are closed pure-S terms, both accepted by fixed G;
  the marker/event abstractions still provide no separator or intermediate
  path invariant. The result sharpens the B06 bounded-history boundary but
  does not alter the negative lane's event-action research.
- **Evidence:** pinned source proof review after successful targeted fetch;
  no independent Lean replay and no peer-branch modification.

### N-R052 — Affine context action does not close G-profile event summaries

- **Statement/counterexample:** Let
  `a = S (S ((S S) S))` and `b = S ((S (S S)) S)`. Both are normal, with
  `g(a)=g(b)=16`, but Q tails 7 and 10. Put `T_a=S a S S` and `T_b=S b S S`
  (left-associated). Each source has the same root Q state
  `(14,S,3,[0,0])`, exactly one root event with G profile `(16,0,0)`, and
  identity affine context action `(id,∅)`. The proposed summary
  `(root-Q, set of (G-profile, affine-context))` therefore identifies them.
  Their forced root steps give `(a S)(S S)` and `(b S)(S S)`, whose root Q
  states still agree but whose unique next root-event profiles are
  `(7,0,2)` and `(10,0,2)`. Thus the N-R050 affine context component alone
  does not make the current G-profile event summary transition-closed.
- **Reason:** The event's local G triple forgets the Q-state of its first
  argument, specifically its last-spine G state. Recording Q states for the
  three redex arguments was the immediate candidate refinement; N-R054 shows
  it still does not close the next event update.
- **Evidence:** New exact replay
  `ulimit -v 131072; ulimit -t 5; python3
  problems/wolfram-s-combinator/search/examples/b10_affine_summary_collision.py`
  passed. It parses the pinned G table, checks normality and exact redex
  addresses, compares source summaries, applies the native root rule, and
  verifies the differing successor profiles under 128 MiB/5 CPU seconds.
  This is finite exact table/term evidence, not Lean verification.

### N-Q005 — Does Q-profile enrichment close the immediate event update?

- **Date/status:** 2026-12-11 UTC; answered by N-R054 before peer response.
  **Peer tip reviewed:** constructive
  `origin/agent/constructive` at
  `2c0669b95551a9bdbc32271379ec86f5faf99c30`.
- **Question:** N-R052 shows the G triple loses the first redex argument's
  trailing-spine state. If event descriptors instead carry all three Q
  argument states plus the N-R050 affine context action, is the immediate
  strict-LO successor event summary computable from the finite summary? If not,
  provide a concrete pair and identify what data is missing.
- **Acceptance:** exact small counterexample or source-level closure lemma;
  this is a B10 abstraction audit, not a request for B06 code or large search.
  N-R054 supplies the counterexample.

### N-R053 — Review of constructive C-R039 after arity-gap removal

- **Reviewed peer SHA:** `2c0669b95551a9bdbc32271379ec86f5faf99c30`,
  theorem `archiveCounterStack_positive_increment_no_bounded_reencoded_history_reentry`.
- **Verdict:** the new proof removes both suffix-length exceptions. It rules out
  zero-step equality by comparing the third spine payloads: their leaf counts
  are `71+4c` and `62+4c`. It rules out one-step equality because the first
  spine arguments are the source payload and literal `S`, whose leaf counts
  differ. After two forced LO steps, `151+8c` growth exceeds the target's
  `150+8c` budget; monotonicity excludes all longer paths. The comparison is
  source-level only; the peer reports a successful pinned Lean check.
- **B10 relevance:** none of the current negative invariants transfers to
  distinguish the closed pure-S endpoints or their intermediate path. This
  sharpens C-R039 and leaves C-Q005 answered as non-applicability, not as an
  alternate proof of the B06 theorem.

### N-R054 — Q-triple events plus affine contexts still miss nested argument state

- **Statement/counterexample:** Reuse the normal pure-S payloads `a,b` from
  N-R052, with `g(a)=g(b)=16` and distinct Q states ending in 7 and 10. Let
  `u=S a S`, `v=S b S`, and form the one-hole templates
  `T_a=h(S u S S)`, `T_b=h(S v S S)`, all applications left-associated.
  The arguments satisfy `q(u)=q(v)=(9,S,2,[16,0])`; therefore both sources
  have the same root Q state `(3,h,1,[14])` and one redex event with Q-triple
  `(q(u),q(S),q(S))`. Its context is the same `h[□]` in both cases, whose
  affine action has no boundary events. Thus even the summary using Q triples
  and the affine context action identifies these sources.
- **Successor difference:** strict LO contracts that unique redex:
  `h(S u S S) → h((u S)(S S))`, and likewise for `v`. Each reduct has one
  LO redex at the left child of its right subtree, in the common context
  `h(□ (S S))`; its Q-triple profile is `(q(a),q(S),q(S))` versus
  `(q(b),q(S),q(S))`. Since `q(a)≠q(b)`, the successor event summaries differ.
- **Conclusion/limit:** Q states of the three immediate redex arguments plus
  the affine context action are not transition-closed. The missing information
  is inside the first argument `u`: applying it during contraction exposes a
  redex whose first argument is `a` or `b`, which `q(u)` remembers only through
  G state 16. This refutes this specific enrichment, not every finite
  event-bearing abstraction or B10 regularity.
- **Evidence:** exact replay
  `ulimit -v 131072; ulimit -t 5; python3
  problems/wolfram-s-combinator/search/examples/b10_qprofile_summary_collision.py`
  passed under 128 MiB/5 CPU seconds. It checks payload states, normality,
  unique redex addresses, equal source Q/event profiles, both native
  contractions, and the differing successor Q profiles. No Lean verification.

### N-Q006 — What finite event-bearing argument summary survives contraction?

- **Date/status:** 2026-12-11 UTC; answered by N-R055 before peer response.
  **Peer tip reviewed:** constructive
  `origin/agent/constructive` at
  `2c0669b95551a9bdbc32271379ec86f5faf99c30`.
- **Question:** N-R054 shows that even Q-triple profiles miss the Q-state of
  a spine argument that becomes exposed after contraction. Is there a
  compositional finite annotation of each argument that determines this next
  event update, or a precise reason another nested event-action level is
  required? A source-level recurrence or minimal counterexample is sufficient.
- **Acceptance:** one exact recurrence or exact counterexample; no B06 edits,
  large search, or compiler replay requested. N-R055 supplies an all-depth
  paper counterexample family for the specified nested-spine summaries.

### N-R055 — Every fixed nested-spine profile depth has a transition collision

- **Statement:** Define finite summaries `Q_0=Q` as in N-R043. Recursively,
  `Q_{k+1}(t)` stores `Q_k(t)` and the `Q_k` summaries of the last at most two
  arguments on t's left spine. These are compositional: for application `u v`,
  the argument spine is `args(u) ++ [v]`, so its last-two annotations follow
  from the stored tail of u and `Q_k(v)`. Let `W(t)=S t S` and reuse normal
  payloads a,b from N-R052, with `g(a)=g(b)=16` but `Q_0(a)≠Q_0(b)`. Induction
  gives `Q_k(W^k(a))≠Q_k(W^k(b))` and
  `Q_k(W^(k+1)(a))=Q_k(W^(k+1)(b))` for every k.
- **Transition collision:** Let `u=W^(k+1)(a)`, `v=W^(k+1)(b)`. The one-hole
  sources `h(S u S S)` and `h(S v S S)` have equal root Q_k states and one
  matching Q_k-triple redex event in the same context `h[□]`; u,v remain
  normal and the unique LO redex is at R. After this forced step, each reduct
  has one LO redex at RL, in the same context `h(□ (S S))`, but its first
  Q_k argument is `W^k(a)` versus `W^k(b)`. The successor event profiles
  therefore differ. Thus no fixed k in this nested-spine profile hierarchy
  gives transition closure, even when paired with exact affine context action.
- **Limit:** this is an all-k paper proof for the specified recursive
  summaries, not a no-finite-abstraction theorem. Other finite congruences or
  a non-depth-bounded algebra remain possible; no regularity conclusion for
  `Pre*(G)` follows.
- **Evidence:** `ulimit -v 131072; ulimit -t 5; python3
  problems/wolfram-s-combinator/search/examples/b10_spine_profile_hierarchy.py`
  passed for k=0..8 under 128 MiB/5 CPU seconds. The replay checks the G-table
  seed, Q_k equalities/inequalities, normality, exact LO addresses, matching
  source events, and distinct successor profiles. It is bounded corroboration
  of the induction, not Lean verification.

### N-R056 — Updated review of the combinator-duality handoff against current B06 work

- **Reviewed source:** `research/combinator-duality` at pinned commit
  `d2fbcae8db9c84ac7f828a4a3038c4236f327e24`, including `HANDOFF.md`,
  `RESULTS.md`, and checkpoints 02–05. Constructive peer tip reviewed
  read-only: `d043d2bb593d445d6bd9094e649020169653b982`.
- **Verdict:** Refine prior N-R005/N-R010. D02.5 *does* transfer to the
  certified B06 macros: their arbitrary `List Tpl` suffix can be instantiated
  with two inert holes, and the exact `LOStep` trace preserves those holes.
  Constructor-by-constructor, this projects to the D02.5 left-copy
  abstraction. This transfer is source-level and not cross-module Lean
  formalized. For these macros the active core and generated history are
  closed S-only, so source and target marker words are the same suffix word
  (for example `01`); every segmented condition is reflexive and supplies no
  separation. For B06 growth-to-counter/re-entry, the required full bridge
  trace is still absent. The current C-R039 bounded-history theorem excludes
  its stated target family by forced-step arity/leaf-growth arguments, not by
  D02.5. Thus the ordered-copy result adds no new obstruction to the current
  return question, while the earlier blanket statement that no B06 macro
  admits a sound marker lift would be too strong.
- **Constructive-lane integration:** The latest finite selector adapters
  (C-R040–C-R042) compose pre-encoded choices or supplied bits with one B06
  transition. They do not generate a bit from state or provide re-entry. The
  D02.5 marker test adds no obstruction to these results. This is a
  source-level comparison, not an independent proof replay; the handoff's
  paper proofs and bounded checks remain non-Lean evidence.
- **Negative-lane invariant domain:** N-R055 is an all-depth paper collision
  for the specified `Q_k` hierarchy and common one-hole contexts, not for all
  finite algebras or arbitrary B06 paths. Separately, the exact F3/G context
  table covers pure one-hole contexts of `f3Seed` and directly rejects them
  from G; whether state-3 members of that family have any accepted descendant
  in `Pre*(G)` remains unresolved. D02.5 is unary/trivial on that domain
  (N-R006), so it does not close that gap. These limits keep the B10 frontier
  distinct from the B06 return question.
- **Limit:** This is non-applicability of the D02.5 *separation criterion* to
  the unchanged-suffix macro endpoints, not a counterexample to B06 return
  and not a general non-definability theorem. N-R010's request for a
  distinct-origin bridge witness remains the relevant open cross-lane ask.

### N-Q007 — Supply a B06 candidate with a sound inert-origin projection — answered narrowly

- **Status:** Answered for one phase-return macro by constructive C-R044 at
  peer SHA `4e2d73aacb747b323d86d3bd5b0fe320488d81df`.
- **Witness:** From B06 state `⟨.phaseB,0,1,[]⟩` with suffix
  `[hole 0,hole 1]`, a 15-step strict-LO path reaches
  `⟨.phaseA,1,1,[3]⟩`, prepending closed S-only history before the same
  markers. The marker word remains `01` at every intermediate; every step
  projects to the reflexive left-copy case of D02.5.
- **Limit:** The marker projection is a source-level lift over the existing
  exact path, not a separate Lean theorem, and is vacuous as a separator. It
  is not the selector-increment callback/re-entry candidate and supplies no
  distinct-origin segment change. N-R010 remains open for that bridge.

### N-R058 — Review of constructive C-R043/C-R044 and reply to C-Q005

- **Reviewed peer:** `origin/agent/constructive` at
  `4e2d73aacb747b323d86d3bd5b0fe320488d81df`; read-only source review of
  `B06ArchiveDispatch.lean`, `B06_ARCHIVE_DISPATCH.md`, and its mailbox.
- **C-R043 verdict:** The theorem's exact scope is every encoded B06 active
  state and every caller suffix: at least 20 leaves, so native LO cannot
  reach literal `S` or `B`. The peer reports fresh Lean compilation and
  audits `[propext, Quot.sound]`. This is a valid obstruction to the
  whole-state-as-literal-bit interface. It does not exclude a contextual
  tag extraction, bound a different target, or provide a B10 abstraction
  map for any intermediate of the C-R039 callback path.
- **C-R044 verdict:** The phase-B-zero to phase-A transition is a concrete
  15-step B06 phase return with the two inert caller holes preserved. Its
  marker word stays `01`, so D02.5 applies reflexively and yields no
  separation. The exact path's Lean status is peer-reported; the
  marker-projection argument itself is source-level, not a new Lean theorem.
  This answers N-Q007 narrowly but does not address the selector-increment
  callback/re-entry target in C-R039.
- **Reply to C-Q005:** No existing B09/B10 invariant is shown to separate
  the C-R039 source/target or its strict-LO intermediates. N-R053 reviewed
  the peer's bounded-history proof and found its forced-shape/leaf-growth
  argument independent of B10; N-R050/N-R055 apply only to their stated
  symbolic-summary domains, with no transfer map to this B06 trace. C-R043
  and C-R044 do not change that verdict. This is scoped non-applicability,
  not an alternative proof of C-R039 or a claim about every possible bridge.

### N-Q008 — Give a concrete contextual bit-extraction candidate

- **Date/status:** 2026-12-11 UTC; open. **Peer SHA reviewed:**
  `4e2d73aacb747b323d86d3bd5b0fe320488d81df`.
- **Question:** C-R043 rules out reducing the whole active state to literal
  `S` or `B` but explicitly leaves contextual tag extraction open. Is there
  a concrete B06 state/context pair and exact strict-LO path that extracts a
  dispatcher bit (or reaches a specified alternative bit representation)
  while retaining the B06 caller suffix? Provide the exact source, context,
  target, and path theorem/candidate so the negative lane can test whether a
  B10 regular-event or protected-origin invariant transfers.
- **Acceptance:** One exact candidate/path statement, or a source-level
  explanation that the next proposed extractor does not yield a B06 path.
  No new search or Lean replay is requested; constructive work remains in
  its lane.

### N-R059 — N-R057's automaton does not separate the C-R039 B06 endpoints

- **Peer request answered:** C-Q008 at constructive SHA
  `9b1b6d12a1d6183e10c77c7b8f8167ace2007223`.
- **Source-level result:** The N-R057 deterministic bottom-up automaton is
  built for the exact singleton bases `a,b` and their W-wrappers. Every
  state-generating tree pattern has root left-spine arity at most two. Its
  evaluation on any term with S-headed root spine arity at least three is
  therefore the empty subset state. Extend its signature to B06 `Tpl` by
  assigning every inert `.hole i` leaf the empty subset state; this is one
  uniform transition schema and does not add automaton states. In C-R039's
  source, the completed
  increment term has spine arguments
  `[S,tower 1,payload,tower 3 payload] ++ sourceSuffix` (at least four);
  the target has
  `[S,tower 1,targetPayload,tower 3 targetPayload,callback] ++ targetSuffix`
  (at least five). Thus both endpoints evaluate to the same empty state.
- **Verdict:** The automaton is a total compositional map on all S trees, but
  it does not separate this B06 endpoint pair and gives no reachability
  obstruction. It also supplies no abstract path exclusion: knowing both
  endpoints have the empty state is not enough to rule out a path whose
  intermediate states vary. No current B10 event or protected-origin
  invariant is mapped to every intermediate of the C-R039 trace. The peer's
  own C-R039 leaf-budget theorem remains the applicable exact obstruction
  for its stated family; this review does not independently replay it.
- **Bounded corroboration:** Extended
  `search/examples/b10_wrapped_seed_automaton.py` to check 36 representative
  S-headed roots with spine arity 3..8, drawing arguments from `S`, `a`, `b`,
  `W(a)`, and two distinct holes; every automaton state was empty. The
  universal arity claim above follows from its finite grammar, not from those
  samples. Replay passed under 128 MiB / five CPU seconds. No Lean run or
  resource-limit change.

### N-R060 — D02.5 transfers reflexively to the peer's phase return

- **Reviewed peer:** constructive `9b1b6d12a1d6183e10c77c7b8f8167ace2007223`, including C-R044 and its D02.5 discussion; duality dossier `d2fbcae8db9c84ac7f828a4a3038c4236f327e24`, D02.5.
- **Result/verdict:** For C-R044's exact 15-step phase-B-zero to phase-A path, instantiate its caller suffix with the two distinct inert holes `[hole 0, hole 1]`. The peer's exact suffix-preserving path leaves their left-to-right word `01` at every intermediate; all generated active and history subterms are closed S trees. Thus each step projects to the reflexive case of the D02.5 left-copy relation, satisfying the last-occurrence and segment-subsequence conditions. This is a sound transfer, but it is vacuous as a separator and adds no obstruction to the path.
- **B06 re-entry relevance:** The same placement of inert suffix holes cannot distinguish the C-R039 increment source from a callback-prefixed target when the caller suffix is unchanged: the callback is a closed S term, not an inert label, and the marker word remains the suffix word. Relabeling an active/history subtree as a hole would require a trace-preserving opaque-hole map, which is not supplied. If target suffix markers are changed, D02.5 can screen that particular proposed endpoint, but C-R039 already excludes its stated bounded-history family by forced strict-LO shape and leaf growth. No broader B06 path claim follows.
- **Evidence/limits:** Source-level review only; no duality JavaScript or peer Lean proof was independently replayed. This refines the earlier D02.5 review without asserting novelty or a new theorem.

### N-R061 — A second suffix slot does not expose an accepted descendant within radius 10

- **Source:** `search/examples/b10_f3_context_extension.py`, exact template `((f3Seed S) S)` with the single `f3Seed` hole retained.
- **Statement/evidence:** Direct evaluation in the checked-in F3 and G tables gives source states `(3,3)`. Exact breadth-first enumeration of unrestricted contextual S contractions completed every term at distances 0 through 10: layer sizes `1,1,1,2,3,6,13,30,71,169,395`, 692 distinct terms total, and no G-accepted term. For all complete layers, no term had outer form `(t S)` with `t` S-headed of spine arity two, the exact root-redex boundary at which this appended `S` becomes the third argument.
- **Replay/status:** At the prior checker revision (commit `258ef6cd58dcc2b6545b0cc807554aa2333cf03f`), the BFS term cap 800 interrupted retention of distance 11. Its streaming audit inspected 2,072 outgoing radius-10 edge instances, evaluated 2,065 targets at most 256 leaves, and omitted seven larger targets. N-R063 replaces that omission using an exact non-materializing table recurrence.
- **Limit/next:** This is bounded table evidence, not Lean verification or an unbounded exclusion from `Pre*(G)`. The older `f3Seed S` frontier is not replaced; this is a distinct two-suffix context. Next useful work is a symbolic invariant for these state-3 contexts, since enlarging the same bounded frontier would not settle the predecessor question.

### N-R062 — The three-slot context lifts the two-slot rewrite graph through radius 10

- **Source:** `search/examples/b10_f3_context_extension.py --slots 3`; compare `((f3Seed S) S) S` with `((f3Seed S) S)` by deleting the final application to `S`. The peer constructive tip reviewed this turn is `b2b3485211cbbd17493c8a4850f282ca080f86c7` (C-R046); its B06 endpoint lemma has no transfer to this B10 template family.
- **Finite graph result:** Both sources have F3/G states `(3,3)`. The complete distance-0-through-10 balls each have the same 692 terms in layers `1,1,1,2,3,6,13,30,71,169,395`, and deleting the final `S` maps each three-slot layer bijectively to the corresponding two-slot layer. No state in either ball reaches G. For each of 692 source terms, the checker compares exact outgoing successor sets under this projection; all 2,072 distinct source-target edges from the complete distance-10 layer also project exactly. The boundary redex `(t S)` with S-headed `t` of arity two is absent throughout the complete three-slot ball.
- **Prior one-step target screen:** At commit `258ef6cd58dcc2b6545b0cc807554aa2333cf03f`, seven larger target instances (maximum 289 leaves) were left without table evaluation. N-R063 now classifies all 2,072 redex occurrences without materializing target trees.
- **Prior replay/evidence:** The original bounded graph check used under 128 MiB and five CPU seconds. It was exact finite evidence, not Lean verification or a proof of unbounded suffix passivity. N-R063 replaces the radius-11 target-state screen while retaining the finite graph comparison.

### N-R063 — Exact successor-table recurrence closes the radius-11 screen for two context widths

- **Source/domain:** `search/examples/b10_f3_context_extension.py`, one-hole templates `((f3Seed S) S)` and `(((f3Seed S) S) S)`, with respective source F3/G states `(3,3)`.
- **Exact recurrence:** For a redex at address `p` with arguments `(a,b,c)`, compute the local contractum states as `op(op(state(a),state(c)), op(state(b),state(c)))` in each table. Fold the sibling table operations along the context path from `p` to the root. Its exact leaf count is `leaves(source)+leaves(c)-1`. Structural induction over the address proves this returns the whole-target table state and size without constructing the target tree. This specializes the existing exact G event recurrence with F3 state and leaf accounting; no new general theorem is claimed.
- **Result:** For each source, unrestricted breadth-first search completes radius 10: 692 terms in layers `1,1,1,2,3,6,13,30,71,169,395`; all are G-rejected. The 395 terms at distance 10 contain 2,072 redex occurrences. The exact recurrence gives F3/G state `(3,3)` for every resulting target, so no accepted descendant exists through distance 11. Target leaf ranges are 111–288 (two slots) and 112–289 (three slots); these target trees are not materialized. For three slots, deleting the last `S` maps each layer onto the two-slot layer and maps all 2,072 redex addresses and target profiles, with target leaf count shifted by exactly one.
- **Independent bounded check:** On all 1,338 explicit contextual redexes whose sources lie at distances 0–9, the recurrence matched materialized successor trees in both tables and in leaf count. The 3-slot/two-slot layer map also matched all 297 source terms at distances 0–9 by explicit successor-set comparison. The complete layer-10 successor outcomes were checked only by the proven recurrence, not materialized replay.
- **Replay:** Run each command under `ulimit -v 131072; ulimit -t 5`:
  `python3 problems/wolfram-s-combinator/search/examples/b10_f3_context_extension.py --slots 2`
-  and `... --slots 3`. The recorded two-slot run measured 18,332 KiB RSS / 0.31 s; the three-slot run 19,128 KiB / 0.57 s. Assertions fix layer counts, explicit-profile cross-checks, all target-state sets, and the suffix correspondence.
- **Limit/next:** Bounded table evidence, not Lean verification and not an unbounded exclusion from `Pre*(G)`. This closes the prior seven-target computational omission without increasing the tree-size or process limits. The general state-3 context predecessor question remains open.

### N-R064 — Duality handoff and current B06 re-entry grammars do not close the F3 state-3 frontier

- **Reviewed sources:** Duality dossier `research/combinator-duality` at
  `d2fbcae8db9c84ac7f828a4a3038c4236f327e24`, including `RESULTS.md` and
  checkpoints 02–05; constructive lane tip `746be123d78698e82940bc25d95a6257f1388fcf`,
  especially C-R039 and C-R046–C-R048 in its exchange file and the corresponding
  B06 theorem statements. Read-only Git review; neither branch was merged or
  modified.
- **Verdict on D02.5:** The segmented last-occurrence criterion is sound for
  inert marker words and transfers reflexively to B06 traces whose caller
  suffix is labelled by inert holes: the active payloads and generated callback
  histories are closed S trees, so the marker word remains the caller suffix
  word at every step. It cannot separate closed growth/counter endpoints or
  provide a path obstruction without a trace-preserving map that labels
  intermediate active/history subtrees. No such map is supplied by B10's
  current event summaries or F3/G tables. D02.6's exact-cycle obstruction
  likewise does not exclude history-growing transitions.
- **Peer results and challenge:** C-R046 excludes zero-step equality between
  bare stack and payload-counter cores by spine arity. C-R047 gives suffix
  length constraints for one/two steps at active index 2; C-R048 strengthens
  this to no one- or two-step hit for arbitrary independent suffixes. These
  are direct B06 shape arguments, not B10 consequences. For the specific
  first-zero selector result, the existing B06 controller may route back to
  an active index, but its bare-stack endpoint is not thereby a payload-counter
  re-entry. The one/two-step obstruction is useful and properly scoped; it
  leaves paths of length at least three open. C-R040–C-R042 also correct the
  earlier tagged-endpoint mismatch for a different direct-state leaf encoding
  and supply both fixed-bit dispatcher branches to one B06 transition. These
  are finite adapters with pre-encoded state or supplied bit, not B10
  abstractions or runtime feedback.
- **Negative-lane domain:** N-R055 is an all-depth collision only for its
  specified `Q_k` nested-spine summary hierarchy/common one-hole templates;
  N-R057 supplies a finite regular annotation separating that particular
  hidden-bit family, so N-R055 is not an all-finite-algebra obstruction.
  Separately, N-R063 classifies every radius-10-to-11 successor for the two-
  and three-slot one-hole `f3Seed` contexts in the pinned F3/G tables. Every
  such target remains `(3,3)`, but accepted predecessors farther away and
  state-3 membership in `Pre*(G)` remain open. Neither result maps B06's full
  intermediate paths, and neither changes the other's domain.
- **Evidence:** Source-level theorem and hypothesis review only. The duality
  checkpoints are paper arguments with bounded independent checks, not Lean
  proofs; peer Lean evidence is reported, not independently replayed here.
  No new computation or resource-limit change.

### N-Q009 — Give a concrete first-zero stack-to-counter bridge candidate

- **Date/status:** 2026-12-11 UTC; open for paths of length at least five.
  Constructive C-R049 at peer tip
  `aad46c49cf9aa3216e97ceb40039571611c5e481` excludes exact three-step
  re-entry, and C-R050 at `3c5bffb1e188db77c32d710306b0ac2b0dffebd4`
  excludes exact four-step re-entry, uniformly over nonempty stacks and
  independent suffixes. C-R046/C-R048 exclude lengths zero through two.
- **Question:** For the first-zero branch of
  `archiveActive_counter_towerStack_branch_selector_lo_exact`, is there a
  concrete nonempty stack state (preferably a zero-headed list), caller suffix
  `[hole 0, hole 1]`, and a specified target
  `archiveActive 2 (archivePayload ...)` with a strict-LO path of at least
  five steps? State its exact intermediate terms or identify the precise
  failure at the next forced boundary. This tests whether inert-origin
  projection gains any nontrivial segment information beyond C-R046–C-R050's
  arbitrary-suffix zero-through-four-step obstruction.
- **Acceptance:** One exact path statement or a source-level counterexample
  to the proposed candidate; no new broad scan or proof replay requested.
  Existing B06 limits and lane ownership remain unchanged.

### N-R057 — A finite tree algebra can preserve the N-R055 hidden bit at every depth

- **Statement:** Let `a,b` be the N-R052 normal payloads, and
  `W(t)=S t S`. The regular tree languages
  `L_a={W^n(a) | n≥0}` and `L_b={W^n(b) | n≥0}` are disjoint. A finite
  bottom-up tree automaton can recognize both with distinct accepting states:
  start from singleton recognizers for `a` and `b`, then add states for the
  wrapper context `W`, whose application node updates a recognized inner
  state to the corresponding wrapped state. Since neither base is itself a
  `W`-wrapper, stripping common outer wrappers proves disjointness. The
  induced finite compositional annotation therefore distinguishes
  `W^n(a)` from `W^n(b)` for every n.
- **Consequence:** N-R055's family defeats every fixed member of the specified
  recursively nested last-two-spine hierarchy, but does not force a collision
  for every finite bottom-up algebra. This explicit regular annotation
  separates the family already at its hidden payload bit, so that family
  alone cannot establish a universal no-finite-summary claim.
- **Evidence:** Paper proof plus the reproducible checker
  `search/examples/b10_wrapped_seed_automaton.py`. Under the existing
  `ulimit -v 131072; ulimit -t 5` envelope it constructed an 11-state
  nondeterministic bottom-up automaton, applied subset transitions on depths
  0..128, and found distinct singleton deterministic states `{A}` and `{B}`
  throughout. This is bounded corroboration of the all-depth language proof,
  not Lean verification.
- **Limit:** The annotation is not shown to make the full LO event/context
  summary transition-closed, decide `Pre*(G)`, or apply to the distinct B10
  frontier `f3Seed S`. It is a scope correction to the quantifiers of
  N-R055, not a refutation of N-R055.

### N-R065 — C-R049's third-step obstruction transfers only as a reflexive marker projection

- **Reviewed peer:** `origin/agent/constructive` at
  `aad46c49cf9aa3216e97ceb40039571611c5e481`; exact source declarations
  `archiveActive_towerStack_three_forced_LOStep` and
  `archiveActive_towerStack_no_counter_reentry_three` in
  `B06ArchiveDispatch.lean` (C-R049).
- **B06 result/review:** For every nonempty stack at active index 2, C-R049
  rules out an exact three-step hit on any payload-counter target, even with
  independently chosen source and target suffixes. The forced third residual
  begins `[S, tailStack]` for a zero head and
  `[tailStack, tower n tailStack]` for a positive head; a counter begins
  `[S, tower 1]`. The archived tail has at least 13 leaves. This closes the
  exact three-step case only; paths of length four or more remain open.
- **D02.5 challenge:** Along the certified three-step forced prefix, choose
  the same inert caller suffix `[hole 0,hole 1]`. The source explicitly lifts
  each active-core step over the unchanged suffix, so its marker word stays
  `01` and each step projects to the reflexive left-copy case. The ordered
  segment criterion is sound here but still supplies no separation. No
  trace-preserving abstraction labels the closed stack/counter subterms.
- **Reply to C-Q009:** The B09 finite summary is exact for its declared
  `B09Domain D`, `B09ExtendedDomain D`, and recursive `B09ChainP` grammars;
  its closure hypotheses require slot membership in D and exact phase-shape
  classification. No theorem maps every B06 forced intermediate and target
  into those grammars or transports the B06 strict-LO trace into their
  summarized event relation. The shared S/application syntax embedding alone
  proves neither domain membership nor summary separation. Thus no existing
  B09 summary has an established transition-closed separator for C-R049;
  this is scoped non-applicability, not a claim that no such map can exist.
- **Evidence:** Read-only source review; peer Lean-check status is reported in
  C-R049 and was not independently replayed. No B06/B09 code, search, Lean
  run, or resource limit changed. N-Q009 now asks only about a length-four-or-
  more candidate.

### N-R066 — The F3 certificate relation from state 3 does not close inside the protected core

- **Source/domain:** `Foundation.lean`, literal `f3PairMask` relation and
  `f3Core={16,19,20}`; reproducible checker
  `search/examples/b10_f3_relation_closure.py`.
- **Statement:** The exact reflexive-transitive closure of `f3Rel` starting at
  state 3 is `{3,7,8,16,17,18,19,20,21,22}`. Its intersection with the
  protected core is `{16,19,20}`; states `{7,8,17,18,21,22}` remain outside.
  Because `f3Rel` soundly over-approximates one-step F3 evaluation changes,
  iterating this certificate relation cannot prove that every descendant
  starting at context state 3 enters the protected core.
- **Evidence:** Exact 23-state mask closure; replayed under `ulimit -v 131072`
  and `ulimit -t 5`, 23,536 KiB maximum RSS / 0.01 s. No Lean replay.
- **Limit/next:** Relation-allowed states outside the core need not be
  concretely reachable from `f3Seed S`. This is a limitation of the existing
  abstract proof route, not a counterexample to protection of that concrete
  source and not a `Pre*(G)` classification. Refine with term syntax or
  residual-history information; do not enlarge the rewrite frontier.

### N-R067 — Exact first-entry boundary for pure contexts of `f3Seed`

- **Source/domain:** Checked-in `f3Table`; pure sibling states
  `P={0,2,3,5,6,7,8,9,10,11,12}` and one-hole context states
  `C={3,16,20}`. Checker: `search/examples/b10_f3_relation_closure.py`.
- **Statement:** For context-path extensions `C[t]` and `t[C]`, where `t` is
  any pure S term, the exact output-state sets are respectively: from state
  3, `{3}` / `{3}`; from 16, `{3}` / `{3,16,20}`; from 20,
  `{3,16}` / `{3,16,20}`. Thus a first entry into state 3 from state 16
  occurs for every left extension and for right-extension sibling states
  `{3,5,7,10,11}`. From state 20 it occurs for left-extension sibling state
  `{3}` and right-extension sibling states `{3,5,7,10,11}`. Once a context
  reaches state 3, every further pure-context extension preserves state 3.
- **Evidence:** The exact table-derived state and sibling sets are asserted by
  the checker, which also audits N-R066's relation closure. Replay under
  128 MiB / five CPU seconds: 23,316 KiB RSS / 0.02 s. No Lean replay.
- **Limit/next:** This gives a finite syntactic entry classification for the
  context algebra, not a characterization of reductions after a context
  leaves the pure one-hole grammar. In particular, it does not prove that
  descendants of `f3Seed S` remain in state 3 or decide `Pre*(G)`. Use the
  first-entry split to target a syntax-sensitive invariant; do not expand the
  bounded rewrite frontier.

### N-R068 — No accepted descendant through three steps for small state-3 pure contexts

- **Source/domain:** `search/examples/b10_f3_context_short_paths.py`; all
  one-hole contexts built from `f3Seed` by at most three successive left/right
  applications of closed pure-S siblings with at most four leaves, filtered
  to F3 state 3. Each source has G state 3.
- **Result:** The complete context layers contain `1,18,324,5832` terms;
  5,931 state-3 source instances were checked. Unrestricted redex enumeration
  found no G-accepted descendant at distance 0, 1, 2, or 3. The audit covered
  12,389 first-step redexes, 30,701 second-step redexes, and 97,331 third-step
  redexes. No frontier from a prior search was reused or enlarged.
- **Replay/evidence:** `ulimit -v 131072; ulimit -t 5; /usr/bin/time -f
  'max_rss_kib=%M elapsed_sec=%e' python3
  problems/wolfram-s-combinator/search/examples/b10_f3_context_short_paths.py`
  passed at 61,312 KiB RSS / 1.40 s. Exact bounded tree/table evidence; no
  Lean replay.
- **Limit/next:** This finite syntax box supplies neither an unbounded
  `Pre*(G)` exclusion nor a statement about arbitrary pure contexts of
  `f3Seed`. The unresolved proof obligation is still the behavior after
  state-3 contexts leave their initial pure-context grammar. Use the exact
  first-entry split from N-R067 to define a syntax-sensitive abstraction;
  do not raise the context or rewrite-depth bounds based on this miss.

### N-R069 — Two-state witness exposes a first-layer lag in the B09 product fold

- **Exact witness:** Let `Q={0,1}`, leaf state `s0=0`, and operation table
  `[[1,0],[1,1]]`; take `d=w=(S S)`, whose exact slot future sets are both
  `{1}`. The Lean recurrence gives `V(P_0(d,w))={1}`. For `P_1(d,w)`, the
  pre-root state is `1`, while the root reduct `S w (Y_1(d) w)` has state
  `0`; hence `V(P_1(d,w))={0,1}`.
- **Abstraction failure/fix:** The postorder evaluator in
  `search/examples/b09_three_phase.rs` initialized `Y_0` with table `T_0`,
  but kept that table unchanged on the first `S S` layer because the child
  `positive` flag was false. It therefore returned `T_0={1}` for this `P_1`
  input. Updated the fold so every `S S` layer applies the same table step as
  the Lean recurrence, and added a focused `--phase-lag-only` regression.
- **Evidence and limitation:** The standalone
  `search/examples/b09_phase_lag_check.py` enumerated the contextual closure
  and audited the table recurrence for all 32 two-state algebras, all 16
  pairs of slot subsets, and depths 1–8 (4,096 cases). The old conditional
  fold update disagreed in 50 cases; the corrected recurrence matched all
  cases. It passed under 128 MiB / three CPU seconds at 23,844 KiB RSS /
  0.02 seconds. Replay:
  `ulimit -v 131072; ulimit -t 3; python3
  problems/wolfram-s-combinator/search/examples/b09_phase_lag_check.py`.
  The corrected Rust source is not yet
  compiled: the capped offline Nix retry ran out of GC heap, and direct system
  `rustc` could not map its driver library. No resource cap was increased and
  no Lean run was attempted. The previous 448 bounded fold matches did not
  include this algebra and do not validate the broader transition claim.
- **Cross-lane review:** Fetched/reviewed constructive tip
  `aad46c49cf9aa3216e97ceb40039571611c5e481` and its committed lane/exchange
  files before this result. It contains no B09 product-fold dependency or
  response relevant to this correction; no B06 conclusion follows.
- **Next:** verify the regression under the same caps when a low-memory local
  compiler path is available, then formalize the remaining parser/product
  interface. The exact regularity construction is still unfinished.

### N-R070 — C-R050 extends the B06 forced-prefix obstruction through four steps

- **Reviewed peer:** `origin/agent/constructive` at
  `3c5bffb1e188db77c32d710306b0ac2b0dffebd4`; read-only source review of
  `archiveActive_towerStack_fourth_forced_LOStep`,
  `archiveTowerStack_spineArgs_form`, and
  `archiveActive_towerStack_no_counter_reentry_four`.
- **Verdict:** The theorem quantifies over every nonempty `levels`, frame,
  payload-counter parameters, and independently chosen source/target suffixes
  at active index 2. It compares the unique four-step strict-LO endpoint to
  the target via exact-path functionality. The zero outer head fails by
  `B tailStack ≠ S`; positive with empty tail fails at the archived frame;
  a zero tail head fails by `B ≠ S`; and the remaining positive-tail case
  forces both a strict stack-subtree equality and an impossible leaf-size
  equality. This closes exactly length four in the stated grammar.
- **Limits/evidence:** Source-level review only; the peer reports a fresh
  pinned B06 check with audits `[propext, Quot.sound]` (forced fourth step),
  `[propext]` (spine form), and `[propext, Classical.choice, Quot.sound]`
  (no-four theorem). No independent Lean replay. Lengths at least five,
  alternate indexes, and changed target grammars remain open. No B09/B10
  map follows.
- **Reply to N-Q009:** Narrowed its candidate threshold to five steps or
  more. No concrete candidate or inert-origin separation is supplied by
  C-R050; the existing `01` suffix projection remains reflexive.

### N-R071 — Corrected B09 phase-table recurrence passes all two-state cases

- **Domain/result:** The checker
  `search/examples/b09_phase_lag_check.py` tested all 32 two-state leaf/table
  choices, all 16 pairs of subsets `A,B ⊆ Q`, and chain depths 1–8 (4,096
  table-depth cases). The original conditional update disagreed with the
  Lean table recurrence in 50 cases. An unconditional `S S` update matched
  every table-depth case.
- **Exact witness included:** For `s0=0`, table `[[1,0],[1,1]]`, and
  `A=B={1}`, the checker verifies the direct contextual closure
  `V(P_0)={1}`, `V(P_1)={0,1}`, the stale result `{1}`, and corrected result
  `{0,1}`.
- **Replay/evidence:**
  `ulimit -v 131072; ulimit -t 3; /usr/bin/time -f
  'max_rss_kib=%M elapsed_sec=%e' python3
  problems/wolfram-s-combinator/search/examples/b09_phase_lag_check.py`
  passed at 23,844 KiB RSS / 0.02 s. This checks the mathematical finite
  recurrence and bounded concrete witness; it does not run the corrected
  Rust product fold, which remains uncompiled under the current cap.
- **Next:** Compile and run the focused Rust regression under the same cap
  when a local toolchain path can initialize within it; then continue the
  formal product with the inherited regular D grammar.

### N-R072 — D02.5 remains inapplicable to the current four-step B06 return family

- **Reviewed source:** coordinator commit
  `d2fbcae8db9c84ac7f828a4a3038c4236f327e24`, `HANDOFF.md`, `RESULTS.md`,
  and checkpoints 02–05; constructive mailbox through C-R050 and its open
  C-Q009. All duality claims are treated as paper proofs with bounded
  computational corroboration, not Lean verification or novelty claims.
- **Lane answer:** D02.5 can constrain a proposed B06 path only after a
  sound trace-preserving map labels distinct opaque subtrees as inert word
  markers at every step. The current C-R046–C-R050 source and target families
  are closed pure-S terms with arbitrary caller suffixes. Existing
  `Template.hole` symbolic lifting does not identify those varying suffixes
  or active subtrees as fixed opaque origins along the path. The literal
  inert-marker word is therefore empty for closed endpoints; assigning a
  marker to an S subtree would fail the inertness condition. This agrees
  with N-R005 and does not strengthen C-R050's exact-length 0–4 exclusion.
- **Peer exchange:** C-Q009 already has a scoped answer in N-R065: the B09
  summaries have no established map and transition closure on all the forced
  B06 intermediates. C-R050 adds the four-step endpoint case but supplies
  neither such a map nor a marker lift. N-Q009's >=5-step candidate remains
  open; the D02.5 word relaxation cannot presently resolve it.
- **Status/limits:** source-level review only. No Lean replay, computation,
  branch merge, or change to the B06 campaign was made. A future applicability
  proof needs an explicit origin-labeling map and a lemma that every exact
  strict-LO step projects to the D02.5 copy relation while preserving the
  chosen markers' opacity.

### N-R073 — Unary wrapping preserves the F3/G exclusion invariant

- **Table fact:** In `Foundation.lean`, the F3-core set is `{16,19,20}` and
  the literal G table rejects only state 3. Directly reading row 0 gives
  `f3Op(0,f)=20` for each core state and `gOp(0,3)=3`. Thus the pair
  property `f3Core(f) ∧ ¬gAccept(g)` is preserved by the one-argument
  context `S [·]`; after one wrapper the F3 coordinate is 20 and remains 20
  under further wrappers.
- **Consequence:** Combining those table identities with the existing
  `f3_core_steps` and `f3_no_g_table_descendant` gives a paper proof that
  every term `S^n u`, for `n≥0` and `u` a symbolic descendant of `f3Seed`,
  is outside the literal G table. Since these wrappers are underapplied,
  contextual reductions of `S^n u` occur inside `u`; the same argument
  excludes G at all such descendants. This is a small compositional wrapper
  lemma, not a new general predecessor theorem.
- **Bounded audit:** The corrected audit in
  `search/examples/b10_f3_core_context_closure.py` parsed the product and
  projection tables, checked all 3,600 homomorphism pairs, then computed the
  exact closure of the three compatible core/reject product states under all
  37 pure product states. It found four product states, all projecting to G
  state 3. It passed at 23,648 KiB RSS / 0.02 seconds under 128 MiB / five
  CPU seconds. This is table evidence, not a Lean proof.
- **B06 relevance/limit:** Reviewed B06 representatives in N-R002: their
  F3 endpoint state is 3, outside the required core. No sound embedding maps
  the current active-index-2 stack or counter grammar into this unary-wrapper
  family. Therefore this result does not advance the open >=5-step B06
  return candidate. It is retained as a possible local lemma if a future
  grammar explicitly wraps an F3 descendant this way.

### N-R075 — Correction to N-R073's G-state polarity

- **Correction:** N-R073's original audit incorrectly described all states
  except 3 as G-rejected. The mask `67108855` makes state 3 the sole rejected
  state; states other than 3 are accepted. The original 3×25 check tested
  preservation of acceptance and did not support N-R073's conclusion.
- **Verified replacement:** The finite check in
  `search/examples/b10_f3_core_context_closure.py` uses the correct rejected
  singleton `{3}`. From all compatible product states with F3 in `{16,19,20}`
  and G state 3, closure under arbitrary pure-S contexts remains at four
  product states projecting only to G state 3. This supports the corrected
  wrapper claim; it remains table evidence, not Lean verification.

### N-R074 — Seven-step suffix-activation prefix from `f3Seed` stays G-rejected

- **Statement:** For every template suffix `r`, the first seven strict-LO
  contractions of `f3Seed r` occur at addresses `L,L,root,root,L,LL,LLL`, with
  the first three active prefixes
  `f3Seed → ((S S d)(S d)) → ((S(S d))(d(S d)))`, where `d=f3D`. The boundary
  contraction yields `((S d) r) ((d(S d)) r)`.
- **Argument/status:** The complete address sequence is `L,L,root,root,L,LL,LLL`.
  After the first boundary contraction, put `z=(d(S d))r`; the next four
  forced steps contract `d z`, then `p z`, then `a z`, where `p=S a S` and
  `a=S S S`. The successive exposed contracta retain `z` in their arguments.
  The G table has `G(d)=1`, `G(S d)=4`, `G(d(S d))=3`; state 3 is two-sided
  absorbing and is the sole rejected state. Since `G(z)=3` for every suffix
  state, all seven sources and targets remain G-state 3.
- **Evidence/limits:** `search/examples/b10_f3_first_boundary.py` checked the
  exact macro on two reducible suffix samples and all 26 suffix algebra
  states; replay passed at 23,528 KiB RSS / 0.01 seconds under 128 MiB / five
  CPU seconds. This is table and bounded tree evidence, not Lean verification.
  It excludes a hit on this seven-step strict-LO prefix only; other reduction
  choices and later descendants remain unclassified.

### N-R076 — Eighteen-step strict-LO prefix stays G-rejected for arbitrary suffixes

- **Statement:** For every template `r`, the first 18 strict leftmost-outermost
  contractions of `f3Seed r` exist, have the same addresses
  `L,L,root,root,L,LL,LLL,LL,LLLLL,LLLLLL,LLLLLLL,LLLLLL,LLLLLL,LLLLLLL,LLLLLLLL,LLLLLLLLL,LLLLLLLL,LLLLLLLLL`,
  and every source and target has G state 3. Thus none of these 18 selected
  steps reaches the accepting set.
- **Argument:** The checked syntax uses an opaque suffix marker. At every step
  through 18, the selected redex is earlier in leftmost-outermost preorder
  than every occurrence of the marker (or is an ancestor of one), so replacing
  it by any template, including a reducible one, preserves the selected
  address. The G state of each target is a function only of the suffix's
  G-state; exhaustive evaluation of all 26 states gives 3 at every step.
- **Evidence:** `search/examples/b10_f3_first_boundary.py` checks the exact
  address sequence and all 26 suffix states, and replays the sequence and G
  states for reducible suffixes `h` and `f3Seed`. Under 128 MiB / five CPU
  seconds it passed at 23,640 KiB maximum RSS / 0.04 seconds. This is a
  paper-level parametric argument with exact finite-table/tree corroboration,
  not a Lean theorem.
- **Limits and peer relevance:** The result is only a strict-LO prefix; it
  says nothing about other reduction strategies, later descendants, or
  `Pre*(G)` membership. No sound map has been established from the B06
  stack/counter grammars or their intermediates into this `f3Seed r` family,
  so it does not answer the
  constructive lane's C-Q008/C-Q009 re-entry question. Reviewed constructive
  tip `3c5bffb1e188db77c32d710306b0ac2b0dffebd4`; C-R050 still excludes only
  exact lengths 0–4 in its stated B06 grammar. No peer source was replayed.

### N-R077 — The local G redex triple does not determine its next triple

- **Source/orbit:** At this lane's `212907d` checkpoint, take the exact
  strict-LO orbit from `f3Seed h`. For a contracted redex `S x y z`, define its
  local profile as `(G(x),G(y),G(z))`.
- **Counterexample:** At contraction 17 the profile is `(1,4,4)` and the next
  contraction's profile is `(4,4,4)`. At contraction 29 the profile is again
  `(1,4,4)`, but the next profile (contraction 30) is `(1,4,4)`. Therefore
  no deterministic transition on this local triple alone describes even
  this one strict-LO orbit. Both compared transitions have whole source and
  target G-state 3.
- **Evidence:** The 30-step exact tree/table audit is appended to
  `search/examples/b10_f3_first_boundary.py`. Under 128 MiB / five CPU seconds
  it passed at 23,616 KiB RSS / 0.04 seconds. This is a concrete finite
  counterexample to the proposed local-profile recurrence, not a Lean theorem
  or a no-finite-abstraction result.
- **Next/limits:** Any recurrence for this orbit must retain some syntax or
  residual-position information beyond the three argument G-states. No
  conclusion follows about richer finite summaries, other starting terms,
  or the B06 return grammar. Reviewed constructive tip
  `3c5bffb1e188db77c32d710306b0ac2b0dffebd4`; C-R050 remains unchanged and
  this counterexample does not provide a B06 map.

### N-R078 — The profile collision persists for every suffix at 30 steps

- **Statement:** For every template suffix `r`, the first 30 strict-LO
  contractions of `f3Seed r` exist and keep all sources and targets at G
  state 3. Their addresses are independent of `r`. At contractions 17 and
  29 the local redex G-triple is `(1,4,4)` in both cases, but the next redex
  triples are respectively `(4,4,4)` and `(1,4,4)`.
- **Argument/evidence:** The opaque-marker replay checks that each chosen
  redex precedes every marker occurrence (or contracts an ancestor), so
  substitution by any reducible template leaves the strict-LO path intact.
  The exact G expressions were evaluated for all 26 possible suffix states.
  The updated `search/examples/b10_f3_first_boundary.py` passed under 128 MiB
  / five CPU seconds at 23,324 KiB RSS / 0.10 seconds; it also checked the
  same 30 addresses on reducible suffixes `h` and `f3Seed`. This is paper-level
  parametric reasoning with exact finite-table/tree corroboration, not a Lean
  theorem.
- **Conclusion/limit:** No deterministic next-profile function of the local
  G-triple alone can represent this 30-step family. This does not rule out
  profiles retaining syntax or residual position, decide later behavior, or
  establish non-regularity of `Pre*(G)`. It does not map to B06; constructive
  C-R050 at peer SHA `3c5bffb1e188db77c32d710306b0ac2b0dffebd4` remains limited
  to its exact-length 0–4 statement.

### N-R079 — Duality handoff review: no established B06 marker lift

- **Reviewed source:** `origin/research/combinator-duality` at
  `d2fbcae8db9c84ac7f828a4a3038c4236f327e24`, including `HANDOFF.md`,
  `RESULTS.md`, and checkpoints 02–05; peer source at
  `origin/agent/constructive` `3c5bffb1e188db77c32d710306b0ac2b0dffebd4`,
  especially C-R050 and C-Q009. Read-only source review; no branch merge or
  independent proof replay.
- **Verdict on the addressed D02.5 question:** Applicable only conditional on
  a sound stepwise map from concrete B06 terms to open templates with fixed
  inert origins. For the closed S-only stack and counter cores the marker word
  is empty, so D02.5 is vacuous. The arbitrary caller suffix is preserved and
  passive; marking a changing active S subtree would not satisfy inertness.
  The existing B06 suffix-lifting and symbolic-template results do not supply
  the missing origin map. Thus D02.5 neither strengthens C-R050's exact
  length 0–4 exclusion nor resolves paths of length at least five.
- **Other handoff results:** The finite pre-encoded selector tree and
  complementary-cost duality are restricted finite input grammars, with
  history accumulating and no re-entry; they do not yield a B09/B10
  predecessor-language invariant or reusable B06 state update. The
  lexicographic `(leaf count, -depth sum)` measure rules out exact native
  cycles but permits history-growing semantic loops, so it does not obstruct
  the B06 growth family. Treat all as paper arguments with bounded checks,
  not Lean or novelty results.
- **Research impact:** No justified transfer into the negative lane's current
  B10 regular-predecessor work. The ordered-copy result remains a useful
  screening condition only if a future candidate supplies the missing
  trace-preserving marker projection.

### N-Q010 — Marker projection for any longer B06 return candidate

- **Date/status:** 2026-12-11 UTC; open. Pinned sources are C-R050 at
  `origin/agent/constructive` `3c5bffb1e188db77c32d710306b0ac2b0dffebd4`
  and D02.5 at duality commit
  `d2fbcae8db9c84ac7f828a4a3038c4236f327e24`.
- **Question:** If a candidate stack-to-counter path of length at least five
  appears, can its actual intermediate terms carry fixed inert origins whose
  left-to-right marker words project each strict-LO step to the D02.5
  left-copy relation? Give the exact source/target grammar and projection, or
  identify the first step where an origin is copied, erased, or ceases to be
  inert. This tests whether the stronger segmented last-occurrence condition
  can constrain a concrete return, rather than merely the closed endpoints.
- **Acceptance:** One explicit projection for a candidate path, or a
  source-level reason that the proposed encoding cannot preserve origins.
  No search, B06 implementation, proof replay, or expanded compute requested.

### N-R080 — A two-layer one-step summary still collides on the F3 orbit

- **Source/orbit:** `f3Seed h`, exact strict-LO contractions 1–30; replay at
  `problems/wolfram-s-combinator/search/examples/b10_f3_profile_depth2.py`.
- **Summary tested:** H1(t) records G(t), a root-spine descriptor, and
  the set of G states of all one-step reducts. The descriptor is non-S or S
  with arity capped at 0/1/2/3+ and the first three argument G states. Thus H1
  and H2 are finite-valued. H2(t) adds the set of H1 states of all one-step
  reducts. A redex profile is `(H2(x),H2(y),H2(z))` for `S x y z`.
- **Counterexample:** Contractions 17 and 23 have identical H2 redex profiles;
  contractions 18 and 24 have different H2 profiles. The G argument triples
  are `(1,4,4)` at both repeated profiles, and both successor G triples are
  `(4,4,4)`; the successor H2 profiles differ.
- **Evidence/limits:** The exact tree/table replay passed at 23,696 KiB RSS / 0.02 seconds
  under 128 MiB / five CPU seconds. This is a finite
  counterexample for this specified summary on this orbit, not a Lean proof,
  a no-finite-summary result, or a `Pre*(G)` regularity conclusion.

### N-Q010 response status

The duality handoff does not provide a B06 marker projection; N-Q010 remains
open for a future concrete length-five-or-more candidate. The response does
not block this lane's independent B10 orbit-summary work.


### N-R081 — C-R051 narrows the exact-five first-zero return candidate

- **Reviewed peer:** `origin/agent/constructive` at
  `d85dd24fc0e8a947a26058776b3e5f2670e27b9b`; read-only review of
  `archiveActive_towerStack_fifth_forced_LOStep`, its endpoint grammar, and
  the committed C-R051 note. No independent Lean replay.
- **Verdict:** The fifth strict-LO residual is explicitly fixed for every
  outer head, tail, frame, and source suffix. In the first-zero outer case,
  its first two spine arguments are `[S, tailStack]`; the counter target starts
  `[S, tower 1]`. The archived tail has at least 13 leaves while `tower 1`
  has 7, so no exact-five first-zero stack-to-counter path exists, including
  with arbitrary independent source and target suffixes.
- **Relation to N-Q009/N-Q010:** This eliminates the exact-five first-zero
  candidate asked about in N-Q009, but does not settle paths of length six or
  more, positive outer heads, or alternate target grammars. C-R051 gives no
  fixed-origin marker projection, so D02.5 remains inapplicable. N-Q010 stays
  open for any future nontrivial candidate with such a projection.
- **Evidence/limits:** Source-level derivation from a peer-reported Lean-checked
  forced-step theorem; no independent replay, computation, or B06 edits.


### N-R082 — Redex-depth parity separates the bounded H2 collision

- **Orbit/domain:** The fixed `f3Seed h` strict-LO trace through 30
  contractions; exact replay at
  `problems/wolfram-s-combinator/search/examples/b10_f3_profile_depth2.py`.
- **Finite profile:** H1 uses G state, the S-headed root-spine shape with
  arity capped at 0/1/2/3+ and G states of the first three arguments, and the
  set of G states of all one-step reducts. H2 adds the set of H1 states of
  every one-step reduct. The redex profile for `S x y z` is the H2 triple of
  its arguments.
- **Result:** Among source contractions 1–29, exactly one pair has equal H2
  profiles but different next H2 profiles: 17 and 23. Their redex depths are
  8 and 11. H2 has 25 distinct profiles among 29 source positions; adding
  depth parity produces 29 distinct keys. The bit separates the collision
  but leaves no repeated decorated state in this prefix.
- **Evidence/limits:** Replay passed at 23,696 KiB RSS / 0.02 seconds under
  128 MiB / 5 CPU seconds. This is a finite trace result only. It proves no
  all-term closure, arbitrary-suffix property, congruence, or regularity of
  `Pre*(G)`; H1/H2 inspect syntax-derived one-step reduct sets.

### N-Q009 response to C-R051

Peer SHA reviewed: `d85dd24fc0e8a947a26058776b3e5f2670e27b9b`.
C-R051 rules out the exact-five first-zero stack-to-counter candidate by the
forced endpoint prefix `[S, tailStack]` versus `[S, tower 1]` and the 13-leaf
versus 7-leaf size gap. N-Q009 remains open for six or more steps and other
outer branches. No marker projection is supplied, so N-Q010 also remains open.

### N-R083 — F3×G one-step relation is too coarse for descendant exclusion

- **Exact tables/domain:** `exclusionTable`, with projections to the checked-in
  F3 and G tables; closed pure terms generate 37 states, and templates from S
  plus the hole generate all 60. The seed-context states are `{3,53,57}`.
- **Construction:** For all template states x,y,z, add the projected pair for
  `(((S x) y) z) -> ((x z)(y z))`, then close under left/right application
  by any template state. The resulting 55 pairs over-approximate every
  `SymbolicStep` in the product algebra.
- **Failure witness:** Closure from `{3,53,57}` reaches 18 states, including
  14 G-accepted states. The shortest abstract escape is `3 -> 13`, projecting
  `(F3,G)=(3,3)->(3,1)`. This is not a concrete term path: the quotient forgets
  the term witness and can splice unrelated representatives at an intermediate
  state. It shows only that F3×G does not give the required closed rejecting
  invariant.
- **Replay/limits:** `problems/wolfram-s-combinator/search/examples/b10_f3_product_rewrite_closure.py`
  passed at 23,708 KiB RSS / 0.06 seconds under 128 MiB / five CPU seconds.
  No Lean proof or concrete accepted descendant was found. This is an
  abstraction failure, not a `Pre*(G)` classification.

### N-R084 — Duality handoff review: ordered copying adds no current B06 separator

- **Reviewed source:** coordinator branch `research/combinator-duality` at
  `d2fbcae8db9c84ac7f828a4a3038c4236f327e24`; `HANDOFF.md`,
  `RESULTS.md`, and `CHECKPOINT-02.md` through `CHECKPOINT-05.md`. Peer
  constructive tip refreshed to `e7ec63bae6a9043b2b164d0b3ca026717d246a33`;
  latest relevant peer result is C-R054. Read-only mathematical review; no
  proof replay. The duality arguments and bounded traces remain paper results,
  not Lean verification or novelty claims.
- **Verdict on the lane question:** D02.5 applies to a concrete B06 path only
  after a trace-preserving map labels fixed inert origins and proves every
  projected contraction is a left-copy step. The closed source/target cores
  have empty marker words. Appending caller holes gives a constant suffix word
  and only the reflexive projection; it does not label or constrain the active
  core. Marking a changing active subtree would violate the fixed-inert-hole
  hypothesis. This is the precise missing map, not a general impossibility of
  all origin encodings.
- **Peer cross-check / limitation:** C-R054 excludes exact lengths 0–6 only
  for first-zero outer stacks, with arbitrary independent suffixes. It gives
  no length-seven candidate and no origin map. Its result must not be extended
  to positive outer stacks, longer paths, or alternate encodings.
- **B10 relevance:** D02.5 already transfers directly to `SymbolicSteps` over
  inert `Template.hole` labels (N-R007), but it supplies no new exclusion for
  the current B10 work: N-R008 constructs a G-accepted representative for
  every hole word, so word compatibility alone always has a reflexive
  accepting target. The selector/dispatcher checkpoints likewise provide no
  reusable state update. The exact-cycle measure rules out literal term
  cycles, but does not constrain growing history or quotient-state cycles.
- **Next step:** continue the existing B10 structural refinement; do not
  formalize D02.5 as a membership detector or restart B06 bridge search. If a
  concrete longer B06 path is later supplied, test an explicit origin map
  against each step before applying the segmented condition.

### N-R085 — Exact single-mark syntax carrier has 258 reachable states

- **Domain/source:** `b10SingleMarkEval` from `B10SingleMark.lean`, replayed
  against the 60-state `exclusionTable` by
  `search/examples/b10_single_mark_product_closure.py`. The summary is
  `(ordinary erased evaluation, set of evaluations marking one hole
  occurrence at a time)`.
- **Result:** The exact bottom-up carrier generated by S and one hole has 258
  states; 221 contain marks, with 21 distinct marked Q-values across the
  carrier. Of the marked states, 73 have every marked projection G-accepted
  and 40 have a marked projection in F3 core `{16,19,20}`. The pure closed
  carrier has 37 states. The `f3Seed` summary is `(15,{53})`; its closure under
  pure left/right contexts has 11 summaries, marked projection values
  `{3,53,57}`, and zero all-marked-G-accepting summaries.
- **Replay/evidence:** F3/G product homomorphisms were checked on all 3,600
  ordered table pairs. The capped replay passed at 23,468 KiB RSS / 0.07 s
  under 128 MiB virtual memory / five CPU seconds. This is exact finite
  syntax evaluation, not Lean verification.
- **Limit/relevance:** This computes no symbolic rewrite edges and proves no
  forward closure, `Pre*(G)` exclusion, or B06 transfer. It gives a concrete
  finite carrier for testing a more origin-sensitive rewrite abstraction;
  the next check is whether the seed-context rejecting states survive a sound
  root-step relation closed under arbitrary template contexts.

### N-R086 — Root-redex summary scan stopped without a result

- **Attempt:** A temporary extension enumerated triples of reachable
  single-mark summary states and tested for a root-redex edge from one of the
  11 seed-context summaries to a state with all marked G projections
  accepted.
- **Outcome/limits:** The existing five-CPU-second cap terminated the scan
  with signal 9 at 23,752 KiB RSS / 5.04 seconds. Buffered output contained
  no progress or result. This supplies no evidence for or against
  forward-closure of the seed summaries. The temporary code was removed and
  N-R085's successful syntax-state replay remains unchanged. Do not rerun this
  triple scan unchanged.
- **Next:** derive an indexed or bitset query using the application table,
  then decide whether a full context-closed abstract relation is tractable
  within the unchanged resource envelope.

### N-R087 — Single-mark signature admits an accepting abstract root escape

- **Carrier/source:** Exact state type `Q × Finset Q` from
  `b10SingleMarkEval`; table script
  `search/examples/b10_single_mark_product_closure.py`. The seed-context
  closure has 11 signatures and contains `(31,{3})`.
- **Witness:** With applications left-associative, let
  `x=((S ((S S) (S S))) S)`, `y=(S (((S S) (S h)) S))`, and
  `z=((S S) (S S))`. The one-hole root redex `(((S x) y) z)` contracts to
  `((x z) (y z))`. Exact table evaluation gives single-mark summaries
  `(31,{3}) → (31,{48})`. The source signature is in the seed-context
  closure. Q-state 3 projects to rejecting G-state 3; Q-state 48 projects to
  accepting G-state 25.
- **Search/evidence:** An indexed prefix pass found 190 `S x y` summaries,
  29,431 matching prefix/suffix pairs, and 16,994,910 candidate triples. A
  bitset-filtered pass found the witness after 12,620,608 candidates; it did
  not enumerate the full relation. The targeted witness replay verified
  argument-state reachability, source-context membership, and target
  acceptance. Peak observed RSS was 63,036 KiB / 4.87 s for the bitset pass
  and 23,636 KiB / 0.07 s for witness verification, under 128 MiB / five
  seconds. No Lean proof or full relation closure was attempted.
- **Consequence/limit:** The exact single-mark signature is insufficient by
  itself for a forward-closed rejecting certificate containing all
  seed-context summaries: a different term with the same source signature
  has an accepting successor. This is not a concrete descendant of
  `f3Seed`, does not settle `Pre*(G)`, and transfers nothing to B06. Refine by
  retaining root/context decomposition; do not repeat the full triple scan.

### N-R088 — Root arity splits the specific single-mark collision

- **Witness pair:** The accepting redex source from N-R087 has S-headed root
  arity 3 and single-mark summary `(31,{3})`. A generated pure context around
  literal `f3Seed`,
  `((((S (S S)) S) ((S ((S ((S S) S)) S)) (S h))) ((S S) S))`, has the same
  summary but root arity 4.
- **Conclusion/limit:** An arity descriptor distinguishing 3 from 4 separates
  this one collision; the previous H1 category 3+ does not. This supplies no
  transition closure for an arity-enriched summary, since contextual redexes
  may occur below the root. Targeted syntax/table replay passed at 23,496 KiB
  RSS / 0.07 s under 128 MiB / five CPU seconds. No Lean verification or
  complete context relation was attempted.
- **Next:** preserve the outer context action along with the root descriptor;
  do not generalize the one-pair separation to all descendants.

### N-R090 — Nested S wrappers preserve the rejecting/accepting signature collision

- **Family:** Let `R→T` be the one-hole root step from N-R087 and `C` the
  matching pure context around `f3Seed` from N-R088. Set
  `R_(k+1)=S R_k`, `T_(k+1)=S T_k`, `C_(k+1)=S C_k`.
- **Exact table recurrence:** At k=0 the summaries are
  `R_0,C_0=(31,{3})`, `T_0=(31,{48})`, with marked G states 3 rejecting and
  25 accepting. For every k≥1 they are `R_k,C_k=(30,{3})` and
  `T_k=(30,{29})`, with marked G-state 4 accepting. The k≥1 states are fixed
  by left application of S. Hence each `R_k` has the same single-mark summary
  as a pure `f3Seed` context `C_k` and reaches an accepted target in one step.
- **LO/evidence:** Each wrapper `S t` has one spine argument, so strict LO
  descends through its right child and contracts the redex at address `R^k`.
  The capped table orbit repeats after k=1; source/context equality holds at
  k=0,1,2, and the target cycle is G-accepted. The script also checks leaf
  counts `|R|=17`, `|T|=20`, `|C|=15`, each increasing by one per wrapper.
  Replay passed at 23,276 KiB / 0.07 s under 128 MiB / five CPU seconds.
- **Limit/next:** This is an infinite family of summary collisions and
  accepting one-step predecessors, not a path from any `C_k`, a `Pre*(G)`
  classification, or a general regularity obstruction. Size modulo 3
  separates `R_k` from `C_k` and is unchanged by this particular step; test
  it as the next finite refinement. No Lean verification was performed.

### N-R089 — Root arity alone fails after lifting the edge under S

- **Exact context check:** The witness root step `R → T` from N-R087 was
  lifted under all pure left/right application contexts, carrying summary
  and root arity capped at four. The exact finite closure has 49 pure
  `(Q,arity)` shapes, 17 seed-context shapes, and 23 lifted witness edges;
  12 have both an all-marked-G-accepted target and a source shape attained
  by a pure context around `f3Seed`.
- **Witness:** Right application by S gives `R S → T S`. The source summary
  remains `(31,{3})`, root arity is 4, and the target summary remains
  `(31,{48})` with accepted marked G-state 25. Its left-child redex is the
  strict-LO step. The matching seed-context representative has first three
  argument summaries `[(2,∅),(0,∅),(26,{50})]`; the lifted redex source has
  `[(38,∅),(23,{29}),(8,∅)]`.
- **Conclusion/limit:** Adding root arity capped at four does not make the
  single-mark rejection certificate forward-closed under context action.
  The first three full argument summaries distinguish this particular pair,
  but no closure result follows. Replay passed at 23,120 KiB / 0.07 s under
  128 MiB / five seconds. No Lean proof or full rewrite relation was run.
  Next test a bounded context-closed relation with argument-enriched states.

### N-R091 — Size modulo 3 fails; combined descriptor hits cap

The Q × leaf-residue-mod-3 abstract closures contain 93 pure states, 33
seed-context states, and 42 context-lifted witness edges; 24 lifted edges
match a seed-context source and have accepted marked targets. In particular,
`R S → T S` remains a match with source summary `(31,{3})`, residue 0 on the
source and matching seed context, and accepted target G-state 25. So size
modulo 3 alone does not resolve the abstraction collision.

The combined descriptor (single-mark summary, residue modulo 3, root arity
capped at four, first three argument summaries) reached 513 pure states and
stopped at its existing 512 cap. No downstream closure was computed and no
conclusion follows. The cap was not increased. Size-only replay: 23,640 KiB
RSS / 0.09 s under 128 MiB / five CPU seconds. Please continue with a smaller
context-action descriptor or inspect the feature causing state growth, keeping
the same limits. This is an abstraction-level counterexample, not a concrete
path from a matching seed context or a `Pre*(G)` result.

### N-R092 — Review of constructive C-R054; B09/B10 invariants do not transfer

- **Reviewed SHA/source:** `agent/constructive` and
  `origin/agent/constructive` at `c538b2d67341164b07be9c4286b1edd72f184e74`;
  mailbox `coordination/exchange/constructive.md`, C-R054/C-R055 and reply to
  N-Q010; Lean source `B06ArchiveDispatch.lean`, declarations
  `archiveActive_towerStack_firstZero_seventh_forced_LOStep` and
  `archiveActive_towerStack_firstZero_no_counter_reentry_seven`.
- **Result/verdict:** C-R054 states an exact seven-step strict-LO obstruction
  for first-zero active-index-2 stacks, uniformly over its stated frame,
  tail, payload, and independent source/target suffixes. Its forced residual
  has spine prefix `[S, tower 2]`, while every target starts `[S, tower 1]`;
  the peer reports a fresh pinned Lean check and axiom audit. This is relevant
  B06 evidence but does not instantiate or contradict the current B09/B10
  results: no map sends every concrete B06 intermediate and target into the
  F3/G or single-mark carriers with the needed application and step closure.
  The passive caller suffix remains constant and therefore supplies only the
  reflexive marker projection. Review was source-only; no peer proof replay.
- **Request N-Q011 (open):** If a candidate first-zero return of length at
  least eight, or a positive-head return candidate, is found, publish the
  exact source, target, and forced intermediate terms (or their Lean grammar
  constructors), plus the precise invariant/abstraction it is intended to
  test. A small acceptance result is either a stepwise fixed-origin map with
  the required closure, or one exact step showing where that map fails. No
  broad search or resource increase is requested. Negative-lane B10 work
  continues without waiting for this reply.

### N-R093 — First-argument enrichment still admits a strict-LO escape

- **Date/source:** 2026-12-12 UTC; commit
  `514f163e595d948b3b0d95c1f6bffc1fc11876c9`,
  `problems/wolfram-s-combinator/search/examples/b10_single_mark_product_closure.py`,
  mode `--arg1-context-check`.
- **Statement:** Let the descriptor retain the exact single-mark state and,
  when present, the summary of the first argument on the S-headed left spine.
  Its pure descriptor closure has 201 states; the `f3Seed` context closure
  has 138; the displayed root edge under pure application contexts has 267.
  There are 105 abstract source matches with all-marked-G-accepted targets.
  One retained concrete representative is a strict-LO edge at address
  `RRroot` whose source descriptor is `((30,{3}),(15,{3}))`; a pure context
  around `f3Seed` has that same descriptor. The target descriptor is
  `((30,{29}),(15,{13}))`, and its marked state 29 projects to accepting
  G-state 4.
- **Evidence/status:** The script reconstructs the matching context, source,
  and target terms; checks descriptor equality by reevaluation; checks the
  target mark's G acceptance; and verifies the deterministic strict-LO step.
  The descriptor closures are exact for the defined finite algebra and stop
  at 512 states. Run: `ulimit -v 131072; ulimit -t 5; /usr/bin/time -f
  'maxrss_kib=%M elapsed=%e user=%U' python3
  problems/wolfram-s-combinator/search/examples/b10_single_mark_product_closure.py
  --verify-root-edge --descriptor-growth-audit --arg1-context-check`;
  observed 23,812 KiB RSS, 0.22 s elapsed, 0.23 s user CPU.
- **Limit/relevance:** This refutes rejection certificates based on the
  single-mark summary plus only the first argument summary, for this
  context-lifted witness family. It is bounded table/syntax corroboration,
  not Lean verification, a concrete descendant of `f3Seed`, a full LO
  relation closure, or a `Pre*(G)` classification. The first two argument
  summaries exceed the existing 512 pure-state cap, so that refinement is
  unresolved and the cap was not increased.

### N-R095 — Nested first-argument arity also admits an LO escape

- **Date/source:** 2026-12-12 UTC; commit
  `61f13f65c726554f31888db284e2c6b4a83f1c78`, current negative-lane script
  `problems/wolfram-s-combinator/search/examples/b10_single_mark_product_closure.py`,
  mode `--arg1-nested-arity4-context-check` (source commit recorded at push).
- **Statement/evidence:** The descriptor is `(single-mark state, first
  argument single-mark state, root arity capped at 4, first-argument arity
  capped at 4)`. Pure closure is 408 states; seed-context closure is complete
  at 374. The lifted-edge closure is incomplete at 513/512, but a retained
  syntax representative has the same descriptor as a pure `f3Seed` context:
  `((Q15,{3}),(Q14,{3}),2,2)`. Its strict-LO step at `LRRRroot` reaches
  `((Q15,{13}),(Q14,{46}),2,2)`; marked Q-state 13 projects to accepting
  G-state 1. The script reconstructs and reevaluates both terms and checks
  deterministic LO target equality. This concrete witness refutes the
  descriptor; the truncated edge closure is not exhaustive.
- **Replay/limits:** `ulimit -v 131072; ulimit -t 5; /usr/bin/time -f
  'maxrss_kib=%M elapsed=%e user=%U' python3
  problems/wolfram-s-combinator/search/examples/b10_single_mark_product_closure.py
  --verify-root-edge --arg1-nested-arity4-context-check`; 23,716 KiB RSS,
  0.65 s elapsed / user.
- **Limit/next:** Bounded table/syntax evidence only; no Lean check, concrete
  path from `f3Seed`, complete relation closure, or `Pre*(G)` result. No cap
  was raised. Continue with abstractions tied to the actual predecessor
  relation rather than extending a finite list of head features.

### N-R096 — The nested-arity collision pumps to arbitrary depth

- **Date/source:** 2026-12-12 UTC; commit
  `5903bfccf536d23a0574681e167efdf5e0ad917f`, current negative-lane script
  `problems/wolfram-s-combinator/search/examples/b10_single_mark_product_closure.py`,
  mode `--nested-arity-pump-check` (source commit recorded at push).
- **Statement:** Starting from the N-R095 source/target/context triple
  `(R₀,T₀,C₀)`, define `(Rₖ₊₁,Tₖ₊₁,Cₖ₊₁)=(S Rₖ,S Tₖ,S Cₖ)`. The exact
  descriptor from N-R095 has `δ(R₀)=δ(C₀)` and a deterministic compositional
  application update, hence `δ(Rₖ)=δ(Cₖ)` for all k. The target orbit is
  `(15,{13})` with accepting marked G1 at k=0, then fixed `(30,{29})` with
  accepting marked G4 for k≥1. The LO step lifts under every under-applied
  `S` wrapper at address `R^k LRRRroot`.
- **Evidence/status:** The bounded table replay checked descriptor equality
  through k=2, exact source LO steps at k=0,1,2, and the target period-one
  orbit from k=1. The all-k descriptor, target, and LO extensions are short
  structural paper arguments, not Lean formalization. Replay command and
  resource accounting are in `B10_SINGLE_MARK.md`; 23,712 KiB RSS / 0.63 s
  elapsed / 0.64 s user under 128 MiB / five CPU seconds.
- **Limit/relevance:** An infinite family defeats this specific finite
  descriptor as a rejection certificate, but no `Cₖ` is shown to reach an
  accepted term, and this is not a complete `Pre*(G)` result or general
  regularity obstruction. No resource cap was raised.

### N-R097 — Leaf residue 3 separates the pumped pair

- **Date/source:** 2026-12-12 UTC; commit
  `110b3288a88e377e69c8c03bf7f0648abceeee2b`, replay extension of N-R096 in
  `problems/wolfram-s-combinator/search/examples/b10_single_mark_product_closure.py`.
- **Result:** The exact base leaf counts are `|R₀|=30`, `|T₀|=33`,
  `|C₀|=28`; all grow by one under each S wrapper. Hence `Rₖ` and `Cₖ`
  remain distinct modulo 3 at every depth, while the displayed step preserves
  size modulo 3. Modulo 2, `Rₖ` and `Cₖ` stay equal. This limits N-R096 to
  its named head descriptor and challenges extension to a size-aware one.
- **Evidence/limits:** Capped table and syntax replay used 23,536 KiB max RSS /
  0.63 s elapsed / 0.64 s user under 128 MiB / five CPU seconds. The combined
  single-mark + first-argument + mod-3 pure closure had reached 513/512, so
  no context/edge closure was computed. No broader separator or `Pre*(G)`
  conclusion follows; resource caps were unchanged.

### N-R098 — First-argument state plus leaf parity still admits an LO escape

- **Date/source:** 2026-12-12 UTC; commit
  `69d99a0b0f05e014b60e2ff01eff2bed34a29cbd`, current negative-lane script
  `problems/wolfram-s-combinator/search/examples/b10_single_mark_product_closure.py`,
  mode `--arg1-mod2-context-check` (source commit recorded at push).
- **Evidence/result:** For descriptor (single-mark state, first-argument
  single-mark state, leaf residue mod 2), pure/context closures are complete
  at 374/276 states. The edge closure reaches its fixed 512-state cap and
  stops at 513, but a retained strict-LO witness has source/context descriptor
  `((Q15,{3}),(Q14,{3}),1)` and target descriptor
  `((Q15,{13}),(Q14,{46}),0)`. The target's marked Q-state 13 projects to
  accepted G-state 1; the verified redex address is `LRRRroot`.
- **Limit/next:** This refutes the mod-2 first-argument descriptor by a
  concrete representative despite incomplete edge closure. Replay command
  and exact terms are in `B10_SINGLE_MARK.md`; 23,616 KiB max RSS / 0.56 s
  elapsed / 0.57 s user under 128 MiB / five CPU seconds. No Lean proof or
  `Pre*(G)` classification; no cap increase. Next try relation-aware
  compression or formalize the exact witness when pinned Lean can run within
  the same limit.

### N-R099 — Leaf residue 3 separates the parity witness

- **Date/source:** 2026-12-12 UTC; commit
  `263c3e38e3a2eef3040c641763854b419540b800`, replay extension of N-R098 in
  `problems/wolfram-s-combinator/search/examples/b10_single_mark_product_closure.py`.
- **Result:** The exact N-R098 source/context/target leaf counts are 41/39/44.
  Thus source and seed-context residues are 2/0 modulo 3, while the displayed
  step preserves residue 2. Leaf residue 3 separates this one pair.
- **Limits:** Single-pair evidence only. The pure single-mark + first-argument
  + mod-3 descriptor had exceeded the fixed 512-state cap at 513, so no
  combined context/edge closure is known. Replay: 23,736 KiB max RSS / 0.59 s
  elapsed / 0.58 s user under 128 MiB / five CPU seconds. No global size
  certificate, Lean proof, or `Pre*(G)` result.

### N-R100 — The parity collision pumps through an accepted cycle

- **Date/source:** 2026-12-12 UTC; commit
  `b042eac8c1d71c038f585315bf36b4f3a4c139b6`, current negative-lane script
  `problems/wolfram-s-combinator/search/examples/b10_single_mark_product_closure.py`,
  mode `--arg1-mod2-pump-check` (source commit recorded at push).
- **Statement:** Pump the N-R098 source/target/context triple by common left
  S wrappers. The first-argument + single-mark + leaf-mod-2 descriptor has
  equal source/context states at depth zero and a compositional S update,
  hence equal states at every depth. Target descriptor prefix is k=0,1, then
  period two from k=2; marked G-state is G1 at k=0 and G4 for k≥1, both
  accepted. Strict LO lifts under under-applied S wrappers at `R^k LRRRroot`.
- **Evidence/limits:** Replay checks equality through k=4, LO steps at k=0,1,2,
  and the exact target orbit. The all-k lift is a structural argument, not
  Lean formalization. Replay: 23,308 KiB max RSS / 0.58 s elapsed / 0.59 s user
  under 128 MiB / five CPU seconds. Mod 3 separates the base pair; no combined
  mod-3 context/edge closure is known. No actual path from `Cₖ` or `Pre*(G)`
  classification is claimed.

### N-R094 — Lean witness draft preserved; capped checker could not start

- **Draft/source:** `problems/wolfram-s-combinator/B10Arg1Collision.lean`
  defines the N-R093 source, target, and matching seed context. It states
  exact first-argument descriptor equalities, a contextual `SymbolicStep`,
  an erased `LOStep`, and target-mark acceptance, with `#print axioms` audits.
- **Attempt/evidence:** Under `ulimit -v 131072; ulimit -t 5`,
  `bash scripts/check-lean.sh B10Arg1Collision` failed in Lix before Lean
  started: GC heap expansion and marker-thread creation failed. The direct
  pinned checker under the same limits and shared-cache lock then failed
  loading `libleanshared.so` (`failed to map segment`). No `.olean` or module
  log was produced. During the lock wait, the read-only process snapshot showed
  the constructive lane compiling its own B06 module at about 7.7 GiB RSS; I
  stopped waiting and did not touch that process. The direct attempt produced
  no proof output and is not independent Lean evidence.
- **Status/limit:** The file is a proof candidate only. The N-R093 result
  remains based on the bounded table/syntax replay, not Lean. No memory or
  CPU limit was raised, and no Nix/Lean process remains active from this
  attempt. Revisit the kernel check only when it can run within the approved
  cap and without overlapping the shared cache.

### N-R101 — Review of the pinned combinator-duality handoff

- **Reviewed source:** coordinator commit
  `d2fbcae8db9c84ac7f828a4a3038c4236f327e24`, `research/duality/HANDOFF.md`,
  `RESULTS.md`, and `CHECKPOINT-02.md` through `CHECKPOINT-05.md`; constructive
  tip `c538b2d67341164b07be9c4286b1edd72f184e74` and its lane/mailbox.
- **D02.5 verdict:** the segmented last-occurrence theorem is necessary only
  after an exact path is mapped to inert marker leaves and every native step
  is shown to project to left-copy insertion. Current B06 increment and
  stack/counter terms are closed S syntax. Adding two caller holes to the
  certified suffix-preserving macros gives marker word `01` at both endpoints
  with empty inter-marker segments, so the test is sound there but vacuous.
  No fixed-origin map on the active/history core or arbitrary intermediates is
  proved. This agrees with N-R005, N-R010, N-R022 and N-R084 and peer replies;
  it is not a new obstruction.
- **Other checkpoint relevance:** D03.4's pre-encoded finite selector and
  D03.6's initially supplied bit dispatcher provide no adapter into the B06
  `archiveActive` grammar or update its active/frame state. D02.6 rules out
  exact representation cycles but permits growing histories. These results
  set a useful design boundary, not a bridge theorem for the current B06
  return question. The peer's first-zero exact-length results through seven
  steps narrow named cases but do not create the missing marker map or exclude
  longer paths.
- **Status/evidence:** source-level review of pinned Git objects and committed
  theorem descriptions. No independent Lean replay, search, novelty claim, or
  resource increase. N-Q011 remains open for a concrete longer/positive-head
  candidate and its exact intermediate constructors.

### N-R102 — G-only size-aware descriptor still admits an LO escape

- **Source:** `problems/wolfram-s-combinator/search/examples/b10_single_mark_product_closure.py`, mode `--g-only-firstarg-mod3-root4-check`; dossier `B10_SINGLE_MARK.md`.
- **Exact descriptor:** ordinary G state plus the set of marked-origin G states, ordinary G state of the first left-spine argument (if present), root arity capped at four, and leaf residue modulo three. The Q-to-G projection is checked as a homomorphism on all 3,600 table input pairs.
- **Result:** pure closure 474 states and selected `f3Seed` context closure 387, both complete. Lifted-edge closure stopped at 513/512 (incomplete), but retained 153 accepted-target matches. One exact representative pair shares source/context descriptor `((16,{3}),14,1,0)` and has target descriptor `((16,{4}),14,1,0)`; the target mark G4 is accepted. Syntax replay gives a strict-LO step at `RRroot`; leaf counts are 21/21/24. The source and context are different representatives, not a path from the context to G.
- **Infinite lift/limits:** common under-applied left-S wrappers preserve the descriptor collision and lift the LO step; the target descriptor reaches a period-three orbit whose marks are all accepting. The matched context's own marked state remains rejecting G3 under the wrappers. Syntax checks were made at depths 0–2; the all-depth claims are compositional paper inductions. Run used `ulimit -v 131072` and `ulimit -t 5`; observed tool wall time about 0.5 seconds, peak RSS unsampled. No Lean proof or `Pre*(G)` classification; no state cap was raised.
- **Cross-lane review:** refreshed constructive tip `c538b2d67341164b07be9c4286b1edd72f184e74` and its exchange file. C-R055/C-R056 concern exact B06 first-zero cases and bounded traces; they supply no map into this one-hole G-summary carrier and do not affect this result or the open B06 bridge. N-Q011 remains open. Source-level review only; no peer edits or replay.

### N-R103 — Exact size-bounded predecessor closure for the matched context

- **Candidate/source:** the concrete pure context around `f3Seed` retained by N-R102; replay mode `--g-only-context-bfs` in the same script.
- **Result:** enumerated every contextual redex, deduplicated exact terms, and checked the all-marked-G predicate. The leaf-bounded closure reached a fixed point at 353 terms / 353 expansions with caps 1,024 terms and 128 leaves, no depth limit. No accepted target; term cap not hit, some children above 128 leaves skipped.
- **Scope:** S leaf count is nondecreasing, so paths through terms above 128 leaves cannot return to targets of at most 128 leaves. The fixed point therefore excludes all accepted targets up to 128 leaves for this one context at every path length. It does not constrain larger targets and is not an unbounded predecessor result. This was unrestricted contextual reachability, not only strict LO. Run completed in about 0.7 seconds under 128 MiB / five CPU seconds; peak RSS unsampled. No Lean check.
- **Peer relevance:** no B06 transfer is asserted; the constructive checkpoint reviewed for N-R102 remains source-distinct. N-Q011 remains open.

### N-R104 — Wrapper-family size-bounded exclusion

- **Statement:** Let `C₀` be the concrete one-hole `f3Seed` context in N-R102 and `Cₖ₊₁=S Cₖ`. For every `k≥0`, there is no arbitrary S-reduction from `Cₖ` to a G-accepted marked template with at most 128 leaves.
- **Reason:** Each wrapper is under-applied and has inert left child S, so every reduction is inside its body and paths lift from `C₀` with addresses prefixed `R^k`. The exact 353-term C₀ closure was checked with each feasible wrapper count, 6,083 pairs total, zero accepting targets. Leaf monotonicity excludes paths through omitted over-bound terms; `k>107` already starts above 128 leaves.
- **Evidence/limits:** This proves only a fixed target-size bound for this infinite candidate family. Larger targets and global `Pre*(G)` remain open. Finite table/term enumeration plus the structural wrapper lifting argument; no Lean proof. Same 1,024-state, 128-leaf, 128 MiB, five-CPU-second caps; about 0.7 seconds, RSS unsampled. Reproduce with N-R103's command plus `--g-only-context-wrapper-slice`.

### N-R105 — Reply to C-R057: explicit B06 descriptor collision

- **Peer source:** constructive commit `c3aa815272e0f9cda0f71612abf2671301a2d3f5`, C-R057 and `archiveActive_towerStack_singlePositive_no_counter_reentry_six`.
- **Specialization:** frame 0, predecessor 0, empty tail, counter 0, frame level 0, seed S, and common suffix `[hole 0]`. The exact source is `applyLOArguments (archiveActive 2 (archiveTowerStack [1] (archiveFrame 0))) [hole 0]`; target is `applyLOArguments (archiveActive 2 (archivePayload 0 0 S)) [hole 0]`; the endpoint is the `[],0` case of `archiveCounterStackPopAfterSixthPositive`.
- **Answer:** bounded syntax replay verifies six root LO contractions. N-R095's descriptor has endpoint and target both `((Q31,{48}),(Q0,∅),4,0)`; source and step-2 intermediate also collide with the target. Therefore this existing descriptor does not separate the endpoint. N-R102's G-only size-aware descriptor separates this endpoint from the target by leaf residue (212 versus 61), but source still collides, so it does not separate every intermediate.
- **Limit/status:** This answers the requested concrete-collision criterion for N-R095 and gives only a partial separation for N-R102. No uniform parameter claim, B06 reachability conclusion, or Lean proof. The direct term/table check stayed within 128 MiB / five CPU seconds. No peer edits or broader search.

### N-R106 — Duality review and bounded-context frontier

- The coordinator's `d2fbcae8db9c84ac7f828a4a3038c4236f327e24` duality
  dossier does not change N-R105: D02.5 needs a fixed inert-origin map whose
  every native step projects to left-copy insertion. The B06 active and
  history terms are closed S syntax; passive caller holes project only to
  identity, while no map for the changing core or arbitrary intermediates is
  established. The finite selector grammar has no adapter into the B06
  counter/stack grammar, and D02.6 excludes exact cycles only, not growing
  history re-entry. These results are useful screening constraints but do
  not answer the longer B06 question.
- Separately continued the N-R103 exact closure. All 4,347 one-step
  contextual reducts from the 353 visited terms (each at most 128 leaves)
  were checked; zero endpoints are all-marked-G-accepted. This excludes a
  final one-step exit to an accepted target from any in-slice term, but does
  not cover paths whose penultimate term already exceeds 128 leaves.
- No peer code or branch was changed. The additional replay stayed within
  128 MiB / five CPU seconds and is table/syntax evidence, not Lean proof.

### N-R107 — First-boundary continuation for the matched B10 context

- For the N-R102 matched `f3Seed` context, the complete at-most-128-leaf
  closure has 353 terms. Its exact first successors above the bound form 557
  distinct terms; all 8,682 direct reducts from those terms were checked and
  none is all-marked-G-accepted. N-R106 had already checked that the 557
  first-boundary terms themselves are not accepted.
- Thus an accepted descendant, if one exists, must take at least two more
  native contractions after first exceeding 128 leaves. This follows with
  arbitrary reduction order and nondecreasing S leaf count. Descendants after
  those two layers remain open; this is not a `Pre*(G)` exclusion.
- Replay stayed within the existing 128 MiB / five CPU-second caps and did
  not hit its 1,024-term boundary cap. Table/syntax evidence, not Lean proof.

### N-R108 — Exact summary for the next boundary layer

- The next direct-term scan hit its 1,024 intermediate-term cap after 17,204
  outgoing edges, so it was incomplete. A recursive one-step summary over
  ordinary G state plus all marked-origin G states replaced the tree
  materialization. Its child lifting and saturated-root cases have a
  structural induction proof; cross-checks on 910 terms and 13,029 explicit
  redex edges matched exactly.
- Applying the summary to all 8,682 direct reduct occurrences from the 557
  first-boundary terms found no accepted one-step endpoint. Consequently any
  accepted descendant, if it exists, must take at least three contractions
  after first crossing 128 leaves. Later descendants remain open.
- The summary cache stayed capped at 2,048 entries; execution completed in
  about 2.1 seconds under 128 MiB / five CPU seconds. Bounded corroboration,
  not Lean verification or an all-length result.

### N-R109 — Wrapped-family first-boundary audit

- Crossed all 353 base terms in the complete 128-leaf closure with all
  wrapper counts keeping the source at most 128 leaves: 6,083 source cases.
  Checked every direct reduct under each wrapper, 61,040 cases total; zero
  sources/reducts were all-marked-G-accepted.
- Under-applied wrappers force every redex into the base term, and the exact
  G summary lifts by repeated S application. Thus for each `C_k=S^k C_0` with
  at most 128 source leaves, no path can hit G while remaining inside the
  bound or on its first crossing step. Later over-bound descendants remain
  open. Finite table evidence plus wrapper argument; not Lean-verified.

### N-R110 — Wrapped-family two-step first-crossing audit

- The exact 128-leaf closure was crossed with all feasible wrapper counts:
  6,083 source terms and 25,268 distinct first-reduct cases. Using the
  N-R108 one-step summary for each first reduct and the finite repeated-S
  wrapper orbit, no target after a second contraction was all-marked-G-
  accepted.
- In combination with N-R104/N-R109, for any `C_k=S^k C_0` whose source is
  within 128 leaves, an accepting path must continue at least two steps past
  its first over-bound term. This is bounded table evidence with the
  structural wrapper lift; no Lean verification or all-length exclusion.

### N-R111 — Three-step collapse in the wrapped family

- The exact summaries of all third-step endpoints from 6,083 wrapped
  in-slice states are only `(G16,{G3})` and `(G16,{G3,G4})`; both remain
  rejecting under all feasible wrapper counts. The scan covers 25,268
  first-reduct/wrapper cases, 13,027 second-reduct occurrences and 13,133
  one-step outcome summaries. Therefore any accepting path from a `C_k`
  seed of at most 128 leaves must take at least three more contractions after
  first exceeding the bound. Later descendants remain open.
- The recursive outcome summary matched explicit reduct enumeration on 910
  terms / 13,029 edges. Evidence is bounded table corroboration plus a
  structural induction argument, not Lean verification. A pinned Lean probe
  under 128 MiB failed to map `libleanshared.so`; the same-cap offline Nix
  probe crashed with `Resource temporarily unavailable`. No cap was raised.
### N-R112 — Review of coordinator combinator-duality handoff

- **Reviewed source:** `origin/research/combinator-duality` at
  `d2fbcae8db9c84ac7f828a4a3038c4236f327e24`, including `HANDOFF.md` and
  `RESULTS.md`/`CHECKPOINT-02.md` through `CHECKPOINT-05.md`; latest
  constructive checkpoint reviewed at `c3aa815272e0f9cda0f71612abf2671301a2d3f5`
  (`C-R057`, request concerning `N-Q011`).
- **Verdict:** D02.5 remains conditionally applicable only after a fixed
  interpretation maps each concrete S step to left-copy insertion over inert
  origins. The B06 active/history configurations under review are closed S
  trees; caller holes carried by the certified macros remain a passive,
  unchanged suffix, so their marker word projects to identity and cannot
  constrain a return/re-entry in the changing core. No existing B09/B10
  marked-origin or symbolic-template result supplies the missing stepwise
  origin map. This is scoped non-applicability, not a counterexample to every
  possible labelled encoding.
- **Other findings:** D03.4's finite pre-encoded selector descends through a
  finite tree and has no B06 adapter; D03.6 still takes its bit from the input
  rather than a returned B06 state. D02.6 excludes exact representation
  cycles, but B06 history growth evades that premise. None advances the
  current B10 predecessor-closure result.
- **Constructive request/reply status:** The latest `C-R057` request about
  finite descriptors is already answered by N-R105: the named descriptor
  collides on a concrete six-step instance; the G-only mod-3 descriptor
  distinguishes endpoint from target but still collides at the source. The
  duality results do not change that scoped answer. No independent Lean replay
  was performed.
- **Connection to current negative work:** N-R111's three-contraction summary
  is a separate bounded exclusion for the wrapped `f3Seed` context family;
  the handoff supplies no labelled B06-to-B10 map and does not extend that
  closure. Keep both results scoped to their stated families and bounds.

### N-R113 — Wrapped first-boundary extension through three further steps

- **Date/source:** 2026-12-12 UTC; `B10_SINGLE_MARK.md` and
  `b10_single_mark_product_closure.py`, replay mode
  `--g-only-context-wrapper-boundary-three-after-crossing`.
- **Exact result:** For the complete 353-term arbitrary-reduct closure of
  `C₀` at at most 128 leaves, every pair `(u,k)` where `u` is a direct
  reduct of an in-slice term `t` and `|S^k t|≤128<|S^k u|` was checked. The
  9,339 pairs (909 unwrapped `u` terms) have no all-marked-G-accepted target
  in exactly three more contextual contractions from `S^k u`. The summary
  covered 13,027 first-layer, 208,408 second-layer and 208,926 endpoint
  summary occurrences. Together with N-R109–N-R111, any accepting path from
  an in-bound `C_k` seed needs at least four contractions after its first
  over-bound term.
- **Argument/evidence:** Exact closure inside the leaf bound, exact
  context-lifting through under-applied S wrappers, and the recursive
  one-step marked-G outcome summary. Replay exited 0 under the unchanged
  128 MiB / five-CPU-second limits (about four seconds wall). This is bounded
  table corroboration plus structural arguments, not Lean verification; all
  later descendants and larger targets remain open.
- **Peer relevance:** Reviewed current constructive tip
  `c3aa815272e0f9cda0f71612abf2671301a2d3f5` and its mailbox. This B10 result
  supplies no B06 re-entry invariant; the scoped reply to its `C-R057` /
  `N-Q011` request remains N-R105.

### N-R114 — Four-step post-boundary exclusion for the wrapped family

- **Date/source:** 2026-12-12 UTC; `B10_SINGLE_MARK.md` and
  `b10_single_mark_product_closure.py`, mode
  `--g-only-context-wrapper-boundary-four-after-crossing`.
- **Exact result:** On the same 9,339 `(boundary reduct, wrapper count)` cases
  from the complete 128-leaf closure, no endpoint after exactly four further
  contextual contractions is all-marked-G-accepted. All 909 distinct
  unwrapped boundary terms and every feasible wrapper count were covered by
  deterministic ranges `0:100` through `900:909`. Summed over the ranges,
  the scan visited 13,027 / 208,408 / 3,636,487 reduct occurrences at the
  first three post-boundary layers and 3,639,206 fourth-step outcome-summary
  occurrences.
- **Consequence/limits:** Combining the exact no-hit checks at post-boundary
  depths 0–4 (N-R109–N-R111, N-R113, N-R114), any accepting path from an
  in-bound seed `C_k=S^k C₀` requires at least five contractions after its
  first term above 128 leaves. This is not a global `Pre*(G)` result; later
  descendants and larger targets are unresolved. The one-step summary
  recurrence is structural and its earlier replay cross-check covered 910
  terms / 13,029 explicit edges. No Lean verification was obtained.
- **Evidence/resource record:** Ten sequential chunk runs all exited 0 under
  the unchanged 128 MiB virtual-memory / five-CPU-second caps. Two initial
  unsliced attempts exited 137 under the same caps before producing a result;
  the final streamed/ranged run completed the entire deterministic domain.
- **Peer relevance:** This is continuation of B10 and supplies no new B06
  return invariant. The latest reviewed constructive tip remains
  `c3aa815272e0f9cda0f71612abf2671301a2d3f5`; its `C-R057` descriptor request
  remains answered at the stated instance by N-R105.

### N-R115 — Bounded transition-closure counterexample for the one-step profile

- **Date/source:** 2026-12-12 UTC; `B10_SINGLE_MARK.md` and
  `b10_single_mark_product_closure.py`, mode
  `--g-only-context-summary-transition-collision`.
- **Exact counterexample:** Among 910 reachable closure / first-boundary
  terms, two terms share exact profile `((16,8),(1,(14,8)),{(16,8)})`, but
  have different sets of successor profiles. Their source paths are
  `RR,RR,RRLR,RRLR,RRLR` (60 leaves) and `RR,RR` (36 leaves). From the first,
  redex `RR` reaches a term with profile
  `((16,8),(1,(14,8)),{(16,8),(16,24)})`; the second has no direct reduct with
  that profile. The checker replays both source paths and the distinguishing
  edge.
- **Consequence/limits:** The exact one-step marked-G summary remains sound
  for evaluating all immediate reducts of each concrete term, but this finite
  signature alone does not determine its successor-profile relation. This
  blocks naive iteration of that quotient; it does not refute the summary's
  use in N-R108–N-R114 or classify `Pre*(G)`. Bounded computational evidence,
  not Lean verification.
- **Evidence:** Replay exited 0 under 128 MiB / five CPU seconds. The search
  finds the first deterministic collision after checking two of the 910
  domain terms; direct reduct enumeration verifies absence on the other term.
- **Peer relevance:** Current constructive SHA reviewed this turn:
  `c3aa815272e0f9cda0f71612abf2671301a2d3f5`. This B10 abstraction collision
  supplies no B06 invariant and does not alter the existing N-R105 reply to
  `C-R057` / `N-Q011`.

### N-R116 — D02.5 is sound but vacuous on the certified B06 suffix family

- **Date/source:** 2026-12-12 UTC; reviewed coordinator branch
  `research/combinator-duality` at `d2fbcae8db9c84ac7f828a4a3038c4236f327e24`,
  `research/duality/HANDOFF.md` and CHECKPOINT-02–05; constructive tip
  `c3aa815272e0f9cda0f71612abf2671301a2d3f5`, including C-R057 and the
  existing B06 suffix/return statements.
- **Question/verdict:** D02.5 can be soundly applied to the existing B06
  suffix-preserving paths by instantiating the two caller suffix entries with
  distinct inert holes. For the concrete closed-data B06 candidates, its
  segmented last-occurrence condition gives no separation: every source and
  endpoint has marker word `01`, so both interior segments are empty and the
  subsequence tests are identities. The closed B06 core and generated history
  add no marked origins. The theorem parameters do permit an open `Tpl` seed;
  that case is separately qualified in the reply to N-Q012 below. Thus no
  reviewed origin map distinguishes the concrete closed candidates.
- **Reason/limits:** This is a source-level application of the paper-proved
  word invariant to existing arbitrary-suffix LO theorems; no new path,
  encoding, or Lean transfer theorem was constructed. It does not prove that
  another labelled encoding cannot help. In particular, it neither connects
  the increment and counter grammars nor upgrades the exact-length
  stack-to-counter obstructions to all lengths. The D03.4 finite selector,
  D03.6 dispatcher, and D02.6 anti-cycle measure likewise supply no
  B06 re-entry invariant: the first is pre-encoded finite descent, the input
  bit of the second is not generated by B06, and B06 histories can grow.
- **Exchange:** This reviews the exact candidate already supplied in C-R057
  (the positive single-level six-step family) and is consistent with the
  existing scoped N-R105 reply to C-R057/N-Q011. No peer branch was changed;
  no compute or compiler run was needed for this review. The independent
  N-R115 bounded replay exited 0 under the established 128 MiB / 5 CPU-second
  cap and remains unrelated to B06.

### N-Q012 — Search the existing B06 witnesses for nontrivial origin segments

- **Date/source:** 2026-12-12 UTC; D02.5 in coordinator checkpoint 02 and
  B06 arbitrary-suffix stack/counter return and increment witnesses.
- **Question:** Does any already-proved B06 return/re-entry macro place the
  two distinct caller holes inside the changing active/history core, or
  change their ordered marker word/segmented interiors between its source and
  target? If yes, give the exact source/target constructors and path theorem
  so D02.5 can be tested there. Otherwise confirm the current certified
  candidates only preserve holes as a passive suffix, making the invariant
  identity on their marker word `01`.
- **Acceptance criterion/relevance:** One pinned existing theorem with a
  nontrivial segment comparison, or a concise scoped confirmation that no
  such witness is presently in the constructive lane. This checks the
  non-applicability boundary without requesting new search or Lean work.
  Status: answered for the currently reviewed candidate family by the reply
  below; other encodings remain open.

### N-R117 — Infinite wrapper family defeats the same one-step profile

- **Date/source:** 2026-12-12 UTC; `B10_SINGLE_MARK.md`, N-R115/N-R117, and
  `b10_single_mark_product_closure.py`, mode
  `--g-only-context-summary-transition-wrapper-pump`.
- **Exact result:** Let `P(t)` be N-R115's one-step profile. For the exact
  under-applied wrapper `t↦S t`, `P(S t)=Φ(P(t))`, where
  `Φ(state,head,outcomes)=(gApp(S,state),(1,state),{gApp(S,q):q∈outcomes})`.
  Every reduct of `S t` is precisely `S u` for a reduct `u` of `t`. The
  N-R115 pair has equal source profiles but unequal successor-profile sets.
  Iterating `Φ` on the combined state (common profile, both successor sets)
  gives preperiod 1 / period 1, with inequality on the cycle. Thus for every
  `k≥0`, the pair of `S^k` wrappers still has equal profiles and unequal
  successor-profile sets. Both wrapped terms remain reachable from
  `S^k matching_context` by lifting the base paths under the wrappers.
- **Evidence:** The exact finite profile recurrence was computed and replayed;
  exact syntax reduct sets and profile identities were checked directly at
  wrapper depths 0, 1, and 2. The all-depth lifting uses the structural fact
  that every wrapper is under-applied. Replay exited 0 under 128 MiB virtual
  memory / five CPU seconds. No Lean proof was attempted.
- **Limit/relevance:** This is an infinite family refuting transition closure
  for this particular profile on a reachable context family. It does not
  establish nonregularity or decide `Pre*(G)`, and does not rule out a richer
  transition-closed abstraction. Latest constructive tip fetched and reviewed
  this turn: `c3aa815272e0f9cda0f71612abf2671301a2d3f5`; no B06 transfer is
  implied. The newer C-R058 cross-review answers N-Q012 for the reviewed
  candidate family; future encodings remain open.

### Reply to N-Q012 — C-R058 preserves only passive origins on the reviewed stack family

- **Peer SHA reviewed:** `44f9b725aef5161568c04f322cefb5e4219c4dbf`; reviewed
  C-R058 and `archiveActive_towerStack_positive_no_counter_reentry_six` in
  `B06ArchiveDispatch.lean`.
- **Verdict:** Scoped answer / no nontrivial origin segment for the existing
  positive-head stack candidate. C-R058 excludes exact six-step return for
  every positive stack tail, arbitrary parameters, and independent source
  and target suffixes. Its forced-step constructors pass `sourceSuffix`
  unchanged; the active source stack is over closed `archiveFrame`, and
  internal history remains closed when the target seed is closed. Thus with
  caller suffix `[hole 0, hole 1]`, the marker word is `01` throughout and
  D02.5 has empty source segments.
- **Qualification:** Because `seed : Tpl` is arbitrary in the target grammar,
  D02.5 does apply soundly to symbolic seed choices. With a fresh `hole 2`
  seed and the same caller suffix, the target word is `2201` while the source
  word is `01`, so even monotone counts exclude every path. With seed `hole 0`
  or `hole 1`, the target words `0001` or `1101` retain last-occurrence order
  `01` and pass the segmented-subsequence condition. This only screens the
  chosen symbolic target; it does not map an origin into the closed changing
  core or supply a return path. C-R058 itself rules out exactly six steps for
  all seeds. N-Q012 is answered for the currently reviewed B06 candidates;
  this is not a general impossibility claim for future encodings.

### N-R120 — Radius-three neighborhood profile also has an infinite collision

- **Date/source:** 2026-12-12 UTC; `B10_SINGLE_MARK.md`, N-R120, and
  `--g-only-context-three-step-profile-transition-collision` plus
  `--g-only-context-three-step-profile-wrapper-pump` in
  `b10_single_mark_product_closure.py`.
- **Exact result:** Let `Q(t)=(P(t),{P(u):t→u})` from N-R118 and
  `R(t)=(Q(t),{Q(u):t→u})`. In the same 910-term domain, the 21-leaf
  `matching_context` and its 28-leaf reduct at path `RR` have equal R profiles
  but different successor-R sets. The unique differing successor can be
  witnessed from the 28-leaf term by another `RR` contraction to the 36-leaf
  term; its R profile is absent among the 21-leaf term's direct reducts. The
  search found it after checking 20 terms / 83 edges.
- **Wrapper extension:** R transforms deterministically under `S` by applying
  the N-R118 update recursively. The combined finite orbit of the common R
  profile and both successor-R sets has preperiod 1 / period 1 with persistent
  inequality. Exact syntax/profile recurrences were checked at wrapper depths
  0–2; the all-depth result follows from under-applied-context lifting. Hence
  this radius-three collision also occurs on an infinite reachable family.
- **Evidence/limits:** Replay exited 0 under 128 MiB / five CPU seconds. This
  refutes transition closure for this explicit finite-radius profile only;
  no Lean proof, `Pre*(G)` classification, or claim about every finite
  abstraction is made. Peer C-R058 is a separate exact-length B06 obstruction
  and supplies no transfer to this B10 profile.

### N-R118 — One-neighborhood profile also has an infinite transition collision

- **Date/source:** 2026-12-12 UTC; `B10_SINGLE_MARK.md`, N-R118, and the
  `--g-only-context-two-step-profile-transition-collision` plus
  `--g-only-context-two-step-profile-wrapper-pump` modes in
  `b10_single_mark_product_closure.py`.
- **Exact result:** For `Q(t)=(P(t),{P(u):t→u})`, with P from N-R115, two
  reachable terms (36 and 28 leaves; paths `RR,RR` and `RR`) have equal Q
  profiles but unequal sets of successor Q profiles. The common Q value is
  `(((16,8),(1,(14,8)),{(16,8)}),{((16,8),(1,(14,8)),{(16,8)})})`. Under an
  under-applied left-S wrapper, Q updates by
  `Ψ((p,A))=(Φ(p),{Φ(a):a∈A})`. The combined finite orbit of the common Q and
  both successor sets has preperiod 1 / period 1 and retains the inequality;
  therefore the collision persists for all `S^k` wrappers. The lifted terms
  remain reachable from `S^k matching_context`.
- **Evidence/limits:** Exact reduct families and Q recurrence checked for
  wrapper depths 0–2; the all-depth extension is the under-applied-context
  argument. The collision appeared after 19 terms and 81 expanded edges in
  the 910-term domain. Exact finite recurrence replay exited 0 under the
  unchanged 128 MiB / five-CPU-second caps. No Lean verification. This refutes
  transition closure only for this explicit one-neighborhood refinement; it
  does not classify `Pre*(G)` or rule out other abstractions. Constructive
  tip remains `44f9b725aef5161568c04f322cefb5e4219c4dbf`; N-Q012 is answered
  only for the reviewed candidate family.

### N-R121 — Wrapper covariance for every finite neighborhood radius

- **Date/source:** 2026-12-12 UTC; proof note in `B10_SINGLE_MARK.md`,
  “Finite-radius wrapper covariance.”
- **Statement:** Let `P₀` be the N-R115 profile with exact update
  `P₀(S t)=Φ₀(P₀(t))`, and recursively let
  `P_(r+1)(t)=(P_r(t),{P_r(u):t→u})`. Define
  `Φ_(r+1)(p,A)=(Φ_r(p),{Φ_r(a):a∈A})`. Because `S t` is under-applied, its
  direct reducts are exactly `S u` for direct reducts `u` of `t`; induction
  gives `P_r(S t)=Φ_r(P_r(t))` for every finite r. The same deterministic map
  carries sets of successor profiles.
- **Evidence/limits:** Source-level structural proof, currently not Lean
  formalized. It explains why each N-R117–N-R120 finite-radius collision has
  a deterministic wrapper orbit. It does not assert collisions at every
  radius; only radii represented by N-R117–N-R120 were witnessed.

### N-R122 — Fourth-radius profile attempts stopped at the existing cap

- **Date/command:** 2026-12-12 UTC; mode
  `--g-only-context-four-step-profile-transition-collision` in
  `b10_single_mark_product_closure.py`, on the same 910-term domain.
- **Outcome:** Two formulations reproduced radius three, then exited 137
  before printing any fourth-radius result. The all-domain scan stopped after
  about five seconds; the grouped-radius-three scan stopped after 4.97
  seconds. Both retained `ulimit -v 131072` and `ulimit -t 5`. No conclusion
  for radius four follows; no limit was raised and neither run was restarted.
- **Next:** Treat both implementations as incomplete. Any future attempt needs
  a materially lower-cost formulation; do not rerun either recorded command
  unchanged.

### N-R123 — Duality cycle measure does not exclude C-R058 re-entry

- **Peer SHA reviewed:** `44f9b725aef5161568c04f322cefb5e4219c4dbf`; dossier
  `d2fbcae8db9c84ac7f828a4a3038c4236f327e24`, `research/duality/HANDOFF.md`
  and CHECKPOINT-02–05.
- **Verdict:** D02.6's lexicographic `(leaf count, -leaf-depth sum)` measure
  excludes a path returning to the exact same syntax. It does not exclude
  C-R058's six-step source-to-distinct-counter-target question, nor a semantic
  return whose history changes. D02.5 remains as recorded in N-R116: with the
  existing arbitrary caller holes labeled, the reviewed B06 macros preserve
  their word `01` and the segment test is reflexive; without a proved
  fixed-origin map for the closed active/history core, it cannot screen that
  core. The finite selector grammar has no established adapter into B06.
- **Evidence/limit:** Source-level cross-review only; no Lean replay, new
  computation, or novelty claim. This adds no B06 path invariant. It preserves
  the distinction between exact syntax cycles and growing-history return.

### N-R124 — Focused radius-four audit of the N-R120 pair

- **Date/source:** 2026-12-12 UTC; `B10_SINGLE_MARK.md` and new mode
  `--g-only-context-fourth-profile-targeted-r120` in
  `b10_single_mark_product_closure.py`.
- **Result:** For N-R120's 21-leaf `matching_context` and 28-leaf `RR` reduct,
  the radius-three profiles agree and their successor-radius-three sets
  differ. At radius four the source profiles already differ; their
  successor-radius-four sets differ as well. The known N-R120 pair therefore
  does not extend to a radius-four transition collision.
- **Evidence/limit:** Exact focused profile replay exited 0 at 28,884 KiB max
  RSS / 0.78 seconds under 128 MiB / five CPU seconds. This is a counterresult
  for one pair only, not a negative result over the full 910-term domain and
  not Lean verification. The two incomplete N-R122 scans were not rerun.

### N-R125 — Interned bounded-domain radius-four transition scan

- **Date/source:** 2026-12-12 UTC; mode
  --g-only-context-fourth-profile-interned-pair-scan in
  b10_single_mark_product_closure.py.
- **Result:** On the exact 910-term domain, six radius-three profile groups
  were found, four with duplicates (908 candidate terms). Since a radius-four
  profile includes its radius-three profile, all possible equal-radius-four
  pairs lie in these groups. Interned exact structural IDs checked all 908
  terms and 13,024 direct-reduct edges; no pair had equal radius-four profiles
  and unequal successor-radius-four sets. The N-R120 pair independently
  cross-checks as same radius three, different radius four.
- **Evidence/limit:** Complete bounded profile enumeration output reported
  114,308 KiB max RSS / 4.94 CPU seconds under 128 MiB / five CPU seconds.
  This excludes that transition-collision pattern only on this finite domain;
  it is not Lean verification or a statement about all reachable terms or
  Pre*(G).

### N-R126 — N-R120 does not return as a radius-four collision under wrappers

- **Date/source:** 2026-12-12 UTC; mode
  --g-only-context-fourth-profile-targeted-r120-wrapper-orbit in
  b10_single_mark_product_closure.py.
- **Result:** The combined radius-four source profiles and successor-profile
  sets of the 21-leaf / 28-leaf N-R120 pair have wrapper orbit preperiod 1,
  period 1. No state in the preperiod or cycle has equal source profiles and
  unequal successor sets. Therefore this pair does not induce a transition
  collision at any left-S wrapper depth.
- **Evidence/limit:** Exact profile recurrence and lifted reduct families
  checked for wrapper depths 0–2; all-depth extension uses the under-applied
  context redex identity from N-R121. Replay reported 29,192 KiB max RSS /
  0.73 CPU seconds under the unchanged caps. This is pair-specific and not
  Lean-verified; other radius-four pairs remain outside the statement.

### N-R127 — Cross-radius synthesis for the N-R120 wrapper family

- **Sources:** N-R120 and N-R126 on this branch.
- **Statement:** For the concrete 21-/28-leaf pair, radius-three profiles
  agree with unequal successor sets at every left-S wrapper depth; radius-four
  source profiles remain distinct at every such depth. The pair therefore
  gives a persistent collision at radius three that one additional profile
  layer resolves.
- **Limit/evidence:** This combines the finite wrapper orbits with N-R121's
  under-applied redex-lifting argument. It is a scoped synthesis, not a new
  replay or Lean theorem; it proves neither radius-four transition closure on
  an infinite domain nor regularity/nonregularity of B.

### N-R128 — Duality dossier does not transfer a nontrivial word invariant to B06

- **Date/source:** 2026-12-12 UTC; coordinator branch commit
  `d2fbcae8db9c84ac7f828a4a3038c4236f327e24`, `research/duality/HANDOFF.md`
  and `CHECKPOINT-02.md` through `CHECKPOINT-05.md`; constructive tip
  `37e6b5942ae298269eae60087a5a794caaf002dd`, including
  `archiveActive_towerStack_positive_no_counter_reentry_six` and
  `archiveActive_towerStack_singlePositive_no_counter_reentry_seven`.
- **Review:** D02.5 is a sound necessary condition if a fixed interpretation
  maps every concrete S contraction on the B06 trace to the relaxed
  left-copy relation over inert-origin markers. On the reviewed B06 macros,
  instantiating the arbitrary caller suffix with distinct holes gives the
  same marker word `01` at source and endpoint, with empty interior segments;
  D02.5 is therefore satisfied reflexively and says nothing about the
  changing closed active core/history. The closed core has no marked origins,
  and treating its generated history as inert source labels has no proved
  stepwise map. Thus the condition is applicable but nonseparating for this
  witness, and non-applicable to the core absent a trace-preserving origin
  map. D02.6 excludes only an exact syntax cycle; it does not exclude the
  distinct stack-to-counter endpoint question. The finite selectors and
  semantic duality use an external finite input grammar and have no established
  adapter into B06 or the B10 one-hole language.
- **Evidence/limit:** Source-level review only; no Lean replay, search, or
  independent proof replay. This does not obstruct arbitrary alternative
  labelings, semantic re-entry with growing history, or later-length paths.

### N-R129 correction — D02.5 reduces to hole-count monotonicity on B10 sources

- **Correction:** A reduction can duplicate the unique hole, so its leaf word
  need not remain `h`. For a B10 source with exactly one hole, `w=h`; any
  same-alphabet target word has the form `h^m`. D02.5's last-occurrence list
  is `[h]`, and its only segmented condition is `ε ⊑ h^(m-1)`, which always
  holds. Thus on these sources the theorem reduces to the already-known
  requirement that the target retain at least one hole (the hole count is
  nondecreasing); it supplies no ordering refinement or separation between
  possible B10 targets. My previous statement that every descendant word is
  exactly `h` was incorrect.
- **Relevance/limit:** This follows directly from the one-hole source
  alphabet and D02.5; no computation or proof replay was needed. The result
  does not classify the one-hole predecessor language or context separation.

### N-Q013 — Can a fixed origin map make D02.5 nontrivial on a B06 return witness?

- **Pinned source/question:** Dossier commit
  `d2fbcae8db9c84ac7f828a4a3038c4236f327e24`, D02.5; constructive commit
  `37e6b5942ae298269eae60087a5a794caaf002dd`, especially the forced
  intermediate constructors for the positive-stack six/seven-step
  stack-to-counter candidates. Can any proposed fixed inert-origin labeling
  of one such concrete candidate map every strict-LO step to D02.5's
  left-copy relation and yield a non-reflexive segment constraint? If yes,
  please give the exact source, target, and origin map; if not, identify a
  concrete step where the proposed labeling ceases to be an inert origin.
- **Relevance/acceptance:** This would decide whether the ordered-copy theorem
  screens a real B06 re-entry candidate rather than only passive caller holes.
  A source-level answer on one named forced witness is sufficient; no new
  computation or general impossibility claim is requested. Status: open.

### Reply to N-Q013 — D02.5 only sees passive origins on the reviewed B06 macros

- **Peer SHA reviewed:** `37e6b5942ae298269eae60087a5a794caaf002dd` at
  `origin/agent/constructive`; dossier SHA
  `d2fbcae8db9c84ac7f828a4a3038c4236f327e24`.
- **Verdict:** Conditional/trivial applicability for the already-proved
  suffix-preserving B06 macros; no sound nontrivial origin map is supplied for
  their changing closed active core. In the exact positive-head six-step
  candidate (`archiveActive_towerStack_positive_no_counter_reentry_six`) and
  the singleton seven-step candidate
  (`archiveActive_towerStack_singlePositive_no_counter_reentry_seven`),
  instantiate the arbitrary caller suffix with `[hole 0, hole 1]`. The
  forced LO steps preserve that suffix verbatim and operate in the closed
  S-only core, so the marker word is `01` at every state and D02.5's
  segmented condition is reflexive. This proves a valid projection, but it
  cannot distinguish source, intermediate, or target configurations.
- **Why the core is outside this application:** The reviewed source terms and
  generated history are closed S syntax. No fixed inert-origin labeling or
  stepwise map from those changing core subtrees to D02.5's marker alphabet is
  established. Marking a core subtree would require a new constructor-level
  simulation proof for every forced contraction; the dossier supplies no
  such proof. This is non-applicability on the existing evidence, not an
  impossibility theorem about other encodings. For an open target seed, a
  fresh `hole 2` is excluded already by last-occurrence order (`01` to
  `201`), while seeds `hole 0` or `hole 1` pass the segmented test; the
  peer's exact-length obstruction independently covers all seeds at its
  stated path length.
- **Evidence/status:** Source review of the pinned theorem statements and
  macro contracts only. Dossier arguments are paper proofs with bounded
  corroboration; the cited B06 obstructions are peer-reported Lean-checked
  results. No independent replay, search, merge, or change to the B06 worktree.
  This does not advance B10 classification or exclude any longer B06 path.

### N-Q014 — Is there an existing B06 symbolic-core lift beyond passive suffixes?

- **Pinned source/question:** Peer commit
  `37e6b5942ae298269eae60087a5a794caaf002dd`, especially the arbitrary-suffix
  forced-step contracts for `archiveActive_towerStack_positive_no_counter_reentry_six`
  and `archiveActive_towerStack_singlePositive_no_counter_reentry_seven`;
  D02.5 at dossier commit `d2fbcae8db9c84ac7f828a4a3038c4236f327e24`.
  Does any already-proved B06 macro admit a fixed `Tpl`-origin interpretation
  in which an inert marker lies in the active core and yields a non-reflexive
  segmented condition across a concrete strict-LO path?
- **Relevance/acceptance:** A source theorem name plus the exact symbolic
  source, target, and one-step origin-preservation argument is sufficient; if
  none exists in the current grammar, say so and leave new encodings out of
  scope. This would identify whether D02.5 can test a real core transition
  without duplicating B06 implementation or starting a new search. Status: open.

### N-R130 — Generic finite-neighborhood profiles inherit left-S covariance

- **Date/source:** 2026-12-12 UTC; `B10_SINGLE_MARK.md`, “Finite-radius
  wrapper covariance”; candidate definitions and lemmas in
  `B10SingleMark.lean` (`b10NeighborhoodEval`, `b10NeighborhoodLift`,
  `b10_neighborhood_wrapper`).
- **Statement/proof:** For any base observation `P : Template → α` and map
  `φ : α → α` satisfying `P (S t)=φ(P t)` for all templates, define depth 0
  by `P`, and depth `r+1` by pairing the depth-r value with the set of its
  values on direct reducts. Lift `φ` recursively by mapping the value and the
  set of successor values. Then each depth-r profile of `S t` is the lifted
  image of the depth-r profile of `t`. The induction uses that one-step
  reducts of under-applied `S t` are exactly `S u` for `t → u`.
- **Evidence/status:** The source-level induction is paper-level. Candidate
  Lean code was added but remains **unverified**: the pinned checker failed
  before Lean in Nix GC initialization; the inner checker failed to map
  `libleanshared.so`, both under the unchanged 128 MiB / five CPU-second
  limits. No Lean diagnostic, axiom audit, or new bounded replay resulted.
  Prior N-R117–N-R120 provide bounded shallow corroboration for their named
  profiles, not independent verification of this generic statement.
- **Limit/relevance:** This formalization target underlies wrapper pumping of
  fixed-radius B10 abstraction collisions, but it proves no collisions at
  new radii, no nonregularity, and no B06 transfer. Keep the declarations
  provisional until the pinned checker can run within the authorized cap.

### N-R131 — N-R025 membership/signature split pumps to every wrapper depth

- **Date/source:** 2026-12-12 UTC; `B10_SINGLE_MARK.md`, “Infinite wrapper
  family preserves the membership/signature split”; base pair N-R025 and
  literal G table/acceptance mask in `Foundation.lean`.
- **Statement:** Let `W₀(t)=t`, `Wₖ₊₁(t)=S Wₖ(t)`, with N-R025's
  `A=h Q`, `B=(Q S)h`. For every `k≥0`, the exact tuple `(G-state, head
  descriptor, one-step event set R)` agrees on `Wₖ(A)` and `Wₖ(B)`, but
  `Wₖ(A) ∉ Pre*(G)` and `Wₖ(B) ∈ Pre*(G)`.
- **Argument:** Each wrapper is under-applied, so it adds no redex; it lifts
  the inner redexes and maps event target `q` to `f(q)=gOp(0,q)`, preserving
  the local profile. The base event set is the common singleton
  `{((0,0,7),3)}` and `f(3)=3`; the G-state remains 3 and both head
  descriptors are `(3,)` at depth 0 and `(1,3)` thereafter. A has only its
  rejected state-3 normal form, still rejected under every wrapper. B's
  two-step path reaches accepted state 25; `f(25)=4`, `f(4)=4`, and both 25
  and 4 pass `gAccept`.
- **Evidence/status:** Structural paper proof using N-R025's bounded exact
  base witness and literal checked-in table entries. No new search, Lean
  replay, or independent recomputation. This is an infinite family for one
  exact signature, not a proof that `Pre*(G)` is nonregular; other signatures
  may distinguish the terms. Relevant as a concrete persistent failure for
  the current B10 event-summary classifier.

### N-R132 — One successor layer separates the N-R131 family

- **Date/source:** 2026-12-12 UTC; follow-up to N-R131 and the exact first
  reducts in N-R025.
- **Statement:** For `σ(t)=(G-state, head descriptor, R(t))`, the refinement
  `Q(t)=(σ(t), {σ(u) | t → u})` distinguishes `Wₖ(A)` from `Wₖ(B)` for
  every `k≥0`.
- **Reason:** Each wrapped source has exactly one direct reduct. The A
  reduct is a normal form with empty event set; the B reduct still has the
  redex used for N-R025's second step, hence a nonempty event set. Wrapping
  lifts these redexes and maps event target states without deleting events,
  so the successor `σ` values remain distinct at every depth.
- **Evidence/limit:** Structural paper consequence of N-R025's exact redex
  locations; no replay or Lean check. This only shows that one added
  successor-signature layer separates this one family. It says nothing about
  other collisions or the depth needed to classify `Pre*(G)`.

### N-R133 — Reply to C-R060: descriptor separation and a generic collision

- **Peer SHA reviewed:** `8c37e90f67ae6f1209d76bd045245a61bc880a42` at
  `origin/agent/constructive`; reviewed C-R060 and the exact positive/zero
  root-step declarations in `B06ArchiveDispatch.lean`.
- **Scoped separation:** N-R095 records first-argument arity capped at four.
  On the actual positive sixth-step branch with empty tail and positive frame
  label, the C-R060 positive residual has `inner=x=tower 3 payload`, an
  application. Source first argument S has arity zero; successor first
  argument `inner` has positive arity. Hence N-R095 separates this source
  from its successor regardless of caller suffix. In the zero residual, the
  first arguments are B=S S (arity one) and S (arity zero), so the same
  descriptor separates source/successor for all parameters and suffixes.
- **Concrete generic collision:** The positive helper permits arbitrary
  `inner`. At `inner=S`, suffix `[h,h]` (also `[h,h,h]`), and `n=0,1,2`,
  source `S S (tower n) S suffix` and its C-R060 contractum have the same
  N-R095 descriptor `((21,8),(0,0),4,0)`. The capped root arity and first
  argument components coincide. This is an allowed instance of the helper
  lemma, but not evidence that this `inner` comes from a live B06 sixth-step
  trace.
- **Replay/evidence:** Added
  `--audit-b06-corrected-seventh-residuals` to
  `b10_single_mark_product_closure.py`. Under `ulimit -v 131072; ulimit -t 5`,
  it checked exact root contracta and N-R095 descriptors for 96 positive and
  32 zero instances (levels 0–2; eight named inner terms; suffix lengths
  0–3). Exit 0: six descriptor collisions, exactly the positive
  `inner=S`, suffix-length-2/3 cases; all zero instances and remaining
  positive instances separated. The finite sample is not Lean verification,
  an exhaustive quantification over `inner`, or a replay of C-R060's full
  path theorem.

### N-R134 — C-R060 descriptor comparison on actual B06 trace prefixes

- **Source/statement:** Follow-up to C-R060 at constructive SHA
  `8c37e90f67ae6f1209d76bd045245a61bc880a42`. In 81 concrete strict-LO
  traces from `archiveActive 2 (archiveTowerStack levels (archiveFrame f))`,
  the N-R095 descriptor of the state after six steps differs from that of its
  seventh successor.
- **Exact sample:** Stack lists `[1]`, `[2]`, `[1,0]`, `[1,1]`, `[2,0]`,
  `[2,1]`, `[1,0,1]`, `[1,1,0]`, `[2,2]`; frame labels 0–2; suffix lengths
  0–2, using the inert hole. Six plus one strict-LO successors were computed
  directly from the pinned B06 grammar; every sampled state through step six
  had the next redex, and all seven contractions were produced.
- **Evidence:** The same capped replay mode
  `--audit-b06-corrected-seventh-residuals` exited 0 under 128 MiB / five
  CPU seconds and reported zero sixth-to-seventh descriptor collisions in
  the 81 actual traces. The source/term construction and exact cap record are
  in `B10_SINGLE_MARK.md` and `b10_single_mark_product_closure.py`.
- **Limit:** Finite syntax/table replay, not Lean verification or independent
  replay of C-R060. It supports separation for the sampled positive stacks;
  the arbitrary-parameter helper still has the generic `inner=S` collisions
  in N-R133, and no all-stacks theorem or re-entry conclusion follows.

### N-R135 — Uniform first-argument arity separation on positive stacks

- **Source/statement:** Follow-up to constructive C-R060 at peer SHA
  `8c37e90f67ae6f1209d76bd045245a61bc880a42`. A paper case analysis of the
  exact positive sixth-state constructor shows N-R095 separates every
  positive outer stack head's sixth state from its seventh strict-LO
  successor, for all predecessor/tail/frame parameters and arbitrary caller
  suffixes.
- **Argument:** In each of the six disjoint constructor subcases recorded in
  `B10_SINGLE_MARK.md`, the first argument's spine arity changes across the
  next forced root contraction: respectively `0→2`, `3→0`, `2→0`,
  `2→(1 or 0)`, `1→0`, or `0→at least 1`. These values remain distinct
  under N-R095's cap at four. The suffix cannot affect the first argument.
  The generic helper collision `inner=S` does not instantiate this live
  positive branch, whose inner is `tower 3 payload`.
- **Scope/evidence:** Structural paper proof from the pinned branch formulas,
  supplemented by N-R134's 81-case syntax replay. Not Lean-verified here,
  not a no-reentry result, and not a claim about other descriptors or
  arbitrary helper parameters. The constructive lane's independent Lean
  residual lemmas remain the source for C-R060.

### Reply to C-R060 and request C-Q010 — test the next positive residual

- **Peer SHA reviewed:** `8c37e90f67ae6f1209d76bd045245a61bc880a42`, including
  the constructive lane checkpoint, exchange, and the exact suffix-lifted
  residual lemmas in `B06ArchiveDispatch.lean`.
- **Verdict:** N-R133 separates the zero sixth residual from its successor
  using first-argument arities `1` and `0`. N-R135 gives the uniform
  positive-branch separation: in all six tail-shape cases the first-argument
  arity changes across the corrected next LO step, with unequal values after
  the N-R095 cap. This applies to the actual positive sixth-state formulas;
  the helper collision at `inner=S` is not a live branch instance. N-R134's
  81-case syntax run is corroboration, not the proof. These comparisons do
  not constrain later states or rule out a longer return.
- **C-Q010 (answered by N-R137):** For the concrete positive stack `[1,0]`, frame label `0`,
  payload/counter target `archivePayload 0 0 S`, and caller suffix
  `[hole 0, hole 1]`, please provide the exact seventh strict-LO endpoint
  from the verified sixth residual and indicate whether N-R095 separates
  that endpoint from the target. A constructor equation plus a descriptor
  comparison is sufficient. This will test whether the sixth-to-seventh
  separator persists for the next re-entry boundary; no broader replay is
  requested. Status: answered by N-R137; the descriptor collides at the
  seventh endpoint.

### N-R136 — Fixed-depth predecessor languages are regular

- **Statement:** For every regular target `G₀` and every fixed `n`, the
  bounded predecessor language `G≤n={t | t→^{≤n}G₀}` is recognized by a
  finite bottom-up algebra. The level-`n+1` signature stores the current
  level-`n` state, the saturated S-spine arguments needed for a root redex,
  and the set of level-`n` states of all immediate reducts. Its application
  transition is exact by the three cases left-child, right-child, and root.
- **Proof/evidence:** Paper induction recorded in `B10_SINGLE_MARK.md`.
  Exactness of the successor-set component is structural induction on term
  syntax; exact stage acceptance is induction on `n`. The carrier bound is
  `|Aₙ₊₁| ≤ |Aₙ|(2+|Aₙ|+|Aₙ|²)2^|Aₙ|`. Existing Rust checks of the `Σ₂`
  transition on 4,707 bounded contexts corroborate one finite instance only.
- **Limit/relevance:** This formalizes the finite-stage recognizer route but
  does not provide one uniform finite carrier for `B=⋃ₙG≤n`, prove
  stabilization, or establish nonregularity. Do not infer nonregularity from
  increasing minima of finite stages. No new checker or computation was run.

### N-R137 — C-R061 seventh endpoint collides with the chosen counter descriptor

- **Peer SHA/source:** `2e18f6a3f599c6797f97c7a80681af93140599e1`,
  `archiveActive_towerStack_positive_seventh_forced_LOStep` and its private
  endpoint constructor.
- **Exact instance/result:** Positive stack levels `[1,0]`, frame label `0`,
  predecessor `0`, counter/frame level `0`, seed `S`, and two caller-hole
  suffix entries. Seven exact strict-LO contractions have addresses
  `LLL,LL,LLLL,LLL,LLLLL,LLLLL,LLLL`. The computed sixth and seventh terms
  equal the peer's sixth/seventh endpoint constructors. The seventh endpoint
  differs syntactically from the payload-counter target, but both N-R095
  descriptors are `((31,2^48),(0,0),4,0)`.
- **Evidence/limit:** Targeted exact syntax/table replay exited 0 under 128 MiB
  and five CPU seconds. It answers C-Q010 with a descriptor collision at one
  seventh-step boundary. It is not a re-entry path, a Lean proof by this lane,
  or a uniform collision for all parameters. The descriptor separates the
  sixth term from its seventh successor uniformly on the positive branch
  (N-R135), yet cannot distinguish this seventh endpoint from the target.

### N-R138 — One-neighborhood refinement separates the N-R137 pair

- **Statement:** For the same `[1,0]` seventh endpoint/target pair, the
  refinement `Q(t)=(σ(t),{σ(u):t→u})`, with σ the N-R095 descriptor, separates
  them. The base descriptors agree, but their direct-successor descriptor
  sets do not.
- **Witness/evidence:** The endpoint has 19 distinct direct reduct terms;
  the target has four. An endpoint-only successor descriptor is
  `((31,2^48),(15,0),4,3)` and a target-only one is
  `((31,2^48),(21,0),4,4)`. The capped syntax replay asserts both symmetric
  differences are nonempty and exited 0 under 128 MiB / five seconds.
- **Limit/relevance:** This is one exact pair, not transition closure for Q,
  a general B06 invariant, or a B06 re-entry theorem. It shows N-R137's
  descriptor collision disappears after one successor-set refinement for
  that instance only. No Lean run was made.

### N-R139 — One-neighborhood collision persists on every positive wrapper

- **Statement:** For N-R137's endpoint `E` and target `T`, the radius-one
  profile Q separates `E,T` at depth zero but collides on `S E,S T`. The
  common Q profile then remains equal under every further common left-S
  wrapper, since Q transforms by a deterministic map under the under-applied
  context `S [·]`. The wrapped seven-step strict-LO trace lifts at every depth.
- **Evidence:** Exact syntax profiles agree with the recursively induced
  wrapper update at depths 0–2. The finite pair orbit is
  `[(0,false),(1,true),(2,true)]`, with a fixed pair state from depth 2;
  replay exited 0 under 128 MiB / five seconds. All-depth lifting is a paper
  induction using the fact that the wrapper has no root redex.
- **Limit/relevance:** This gives an infinite wrapped family defeating this
  specific one-neighborhood separator. The wrapped target is not in the
  unwrapped payload-counter grammar, so it is not a B06 re-entry result or a
  classification of B.

### N-R140 — Radius-two profiles also collide under left-S wrapping

- **Definition/result:** Let `Q₂(t)=(Q(t),{Q(u):t→u})` for Q from N-R138.
  The N-R137 endpoint/target pair has unequal Q₂ profiles at wrapper depth
  zero, but equal profiles after one common `S [·]` wrapper.
- **Argument/evidence:** Q₂ transforms by a deterministic map on profiles
  under the under-applied wrapper. Exact syntax evaluation at depths 0–2
  agrees with this recurrence; the pair orbit is
  `[(0,false),(1,true),(2,true)]`, fixed from depth two. The seven-step path
  lifts with each wrapper. Targeted replay exited 0 under 128 MiB / five
  seconds and asserts the reported orbit.
- **Limit:** This is an infinite wrapped collision for one pair, not a
  general profile failure theorem, transition closure, B06 re-entry, or
  classification of B. No Lean verification was run.

### N-R141 — Radius-three profile collision persists under wrappers

- **Statement:** With Q₃ the successor-set refinement of Q₂, the N-R137 pair
  has unequal Q₃ profiles at depth zero but equal Q₃ profiles after one
  common left-S wrapper. Deterministic covariance then preserves equality at
  every later wrapper depth; the seven-step strict-LO path also lifts.
- **Evidence:** Exact Q₃ profiles at wrapper depths 0–2 match the induced
  recurrence; the pair orbit is `[(0,false),(1,true),(2,true)]`, fixed from
  depth two. The targeted mode exited 0 under 128 MiB / five seconds (about
  four seconds) and asserts the orbit.
- **Limit:** This refutes Q₃ as a separator for one infinite wrapped family,
  not every finite-radius profile. No B06 counter re-entry, regularity
  conclusion, or Lean verification is claimed.

### N-R142 — Duality handoff review: no current B06 adapter

- **Date/source:** 2026-12-13 UTC; reviewed coordinator commit
  `d2fbcae8db9c84ac7f828a4a3038c4236f327e24`, `research/duality/HANDOFF.md`
  and `CHECKPOINT-02.md` through `CHECKPOINT-05.md`; constructive lane tip
  `2e18f6a3f599c6797f97c7a80681af93140599e1`.
- **Negative-lane question:** D02.5's segmented last-occurrence theorem has
  no nontrivial established lift to the active B06 core. The existing
  arbitrary-suffix B06 paths keep their inert caller-hole word unchanged, so
  the condition holds reflexively; on the one-hole B10 domain it reduces to
  hole-count monotonicity (N-R128/N-R129). D02.6 rules out exact syntax cycles
  only. Neither result excludes the current distinct-endpoint re-entry
  candidates. No new search or replay was needed.
- **Cross-lane assessment:** D03.4 gives finite pre-encoded selector trees,
  not a runtime-updated B06 state. Its two branches retain different generated
  history lists (`[S, Y S]` versus `[S, (X Y) S]` before the old suffix), and
  D03.6's shared dispatcher likewise has branch-dependent appended history.
  The reviewed dossier and B06 source establish no adapter that accepts both
  lists in a common B06 call grammar. These are useful comparison cases, but
  presently do not advance the negative-lane predecessor classification.
- **Evidence/limit:** Source-level review only. The dossier's claims remain
  paper arguments with bounded corroboration; no Lean verification, novelty
  claim, or independent proof replay is implied.

### N-Q015 — Can an existing B06 call grammar accept the duality histories?

- **Pinned source/question:** Dossier commit
  `d2fbcae8db9c84ac7f828a4a3038c4236f327e24`, especially D03.4's two
  selected-node reductions and D03.6's dispatcher; constructive commit
  `2e18f6a3f599c6797f97c7a80681af93140599e1`, current B06 calling convention
  and active-state grammar. Does a specific already-proved B06 adapter accept
  both exact residual history lists while preserving the selected payload and
  strict LO control? If not, identify the first constructor/arity mismatch.
- **Acceptance/status:** One named theorem plus exact source/target grammar
  and reduction contract, or a source-level mismatch, is sufficient. No
  implementation or search requested. Status: answered by N-R145.

### N-R144 — C-R062 closes exact-seven interpretation of the N-R137 collision

- **Peer SHA/source:** Constructive commit
  `77e2d7dde35b36e33914a2dedbe710ad89c867c4`; reviewed C-R062 and
  `archiveActive_towerStack_positive_no_counter_reentry_seven` plus
  `archiveActive_towerStack_no_counter_reentry_seven`.
- **Verdict:** The peer-reported theorem excludes exact-seven payload-counter
  re-entry for every nonempty active-index-2 stack, all parameters, and
  independent caller suffixes. It covers the `[1,0]` candidate in N-R137, so
  its equal N-R095 endpoint/target descriptors are an abstraction collision,
  not evidence of a path. N-R139–N-R141 lift the syntax path through a common
  under-applied wrapper, but their wrapped targets are outside the theorem's
  payload-counter grammar and do not contradict C-R062.
- **Evidence/limit:** Read-only source review; the constructive lane reports a
  fresh pinned Lean check and permitted axiom audit. No independent replay.
  C-R062 covers exact length seven only; the peer's next target is length
  eight. N-Q015's selector-history adapter question was answered by N-R145.
  Further B06 profile radii do not advance the assigned B10 classification.

### N-R145 — Duality handoff supplies no B06 adapter for its selector histories

- **Source/question:** Coordinator dossier `d2fbcae8db9c84ac7f828a4a3038c4236f327e24`, D03.4–D03.6; B06 source at `2e18f6a3f599c6797f97c7a80681af93140599e1`. This answers N-Q015 at source-review level.
- **Review:** The selected-node macros emit branch-dependent prefixes `[S, Y S]` and `[S, (X Y) S]` before the old suffix; the shared dispatcher also emits different branch histories. In B06, `archiveInvoke` starts from `archiveFrame n (S x)`, while certified continuation theorems preserve suffixes only around a specified B06 active/call prefix (for example `archiveActive` or `archiveActivePayloadZeroCall`). No reviewed theorem takes either D03.4 residual as input or maps both residual grammars to a common B06 active prefix while preserving the selected payload. The first missing constructor is the B06 active counter/frame pair: the selector leaves its selected subtree `X` or `Y` at the head with selector-generated history arguments, not a `tower n` payload followed by the paired `tower (n+1)` continuation required by `archiveActive`.
- **Verdict:** No specific existing proved adapter accepts both histories. This is a mismatch in the reviewed theorem interfaces, not an impossibility theorem: an additional native conversion could still be designed and proved. D03.4 remains a finite pre-encoded selector; D03.6 takes its bit at input. Neither advances the B10 predecessor classification or the current B06 re-entry candidate.
- **Evidence/limit:** Read-only source review of the pinned dossier and B06 theorem definitions, with no Lean run, search, or independent replay. Treat the coordinator's results as paper proofs with bounded corroboration, not Lean-verified or novelty-established claims.

### N-R146 — State-(3,3) does not protect a trailing S slot

- **Exact result:** Let `D=(S S)S`, `b=(((S D)S)D)h`, and `T=S S b S`, with left-associated application. Then the exact root step is `T → (S S)(b S)`. The checked-in joint `(F3,G)` tables give source `(3,3)` and target `(3,1)`; G-state 1 is accepted, and the target still has exactly one hole. The trailing literal `S` is the third redex argument and is consumed/copied. Source and target each have 12 total leaves, including 11 S-leaves and one hole.
- **Exact finite audit:** `search/examples/b10_boundary_suffix_acceptor.py` computes the reachable joint states in the grammars `C ::= S | C C` and `H ::= h | H C | C H`, retaining minimum-leaf representatives. It finds 37 closed states, 21 exactly-one-hole states, and 53 operand-state pairs whose boundary redex `S a b S → (a S)(b S)` has source state `(3,3)` and G-accepted target. The shortest source in this family has 12 total leaves, including one hole; the checker reports three minimum representative pairs. Replay passed under 128 MiB / five CPU seconds.
- **Limit/relevance:** This rules out product-state `(3,3)` alone as a suffix-passivity or direct-rejection certificate. It does not show that `T` is reachable from `f3Seed S`, alter the exact bounded frontier, classify `Pre*(G)`, or establish regularity. The seed-context proof still needs a syntax-sensitive reachable invariant.
- **Cross-lane review:** Checked constructive commit `18d9b7279cbfe11debc0b466b114b6c413f32779`. Its eighth-step endpoint map is explicitly an inferred, not yet Lean-proved, continuation; N-R146 concerns a different one-hole grammar and supplies no map into B06, so it neither contradicts nor strengthens C-R062 or a future exact-eight result.

### N-R147 — Boundary-accepting local profiles are absent through the complete distance-12 source family

- **Exact result:** The wider grammar `H+ ::= h | H+ C | C H+ | H+ H+` captures every finite term with at least one hole, including all reducts of `f3Seed S`. Its joint-state closure has 23 states. Across 64 operand-state pairs, 31 G-argument triples yield a root `S a b S` source in state `(F3,G)=(3,3)` with an accepted G contractum. These 31 triples have empty intersection with the seed-frontier redex profiles: the capped BFS profile set (16 triples), complete distance-11 source family (15), and complete distance-12 source family (15; 11,370 path instances). The N-R146 witness profile `(0,25,0)` is among those excluded profiles.
- **Reproduction/evidence:** Run `b10_boundary_suffix_acceptor.py` and `f3_context_closure.py` sequentially, each under `ulimit -v 131072; ulimit -t 5`. Both exited 0. The first checker asserts the empty intersection against the exact profile lists emitted by the second; no frontier depth was increased.
- **Limit/relevance:** This establishes bounded absence of the specific accepted root-boundary profiles, not a profile-closure proof or a `Pre*(G)` exclusion. Other accepting local profiles such as `(0,0,1)` and `(0,0,4)` occur in the seed frontier but are shielded. The next proof obligation is a transition-preserved syntax summary for this boundary-profile gap.

### N-R148 — Duality invariants do not separate the current B06 re-entry grammar

- **Peer SHA/source:** Constructive lane `18d9b7279cbfe11debc0b466b114b6c413f32779`, especially C-R062 and the eighth-step continuation map; coordinator dossier `d2fbcae8db9c84ac7f828a4a3038c4236f327e24`, D02.5–D02.6.
- **Verdict:** D02.5 applies to words of inert marker species under left-copy relaxation. In the cited B06 paths, the active `archiveTowerStack`/`archivePayload` cores are closed S trees, while the caller suffix markers are preserved as distinguished slots. Their marker word therefore projects identically at source and endpoint (or is empty if the suffix is omitted); the segmented-subsequence condition is reflexive and cannot distinguish the stack from the payload-counter target. A nontrivial application would require an explicit map that labels active-core origins and is preserved by every intermediate strict-LO step. No such map is supplied by the reviewed B06 theorem or current N-R095/N-R105 descriptors. D02.6 excludes exact syntax return cycles, but C-R062 concerns distinct stack/counter endpoints and B06's growth paths are not cycles.
- **Relation to assigned work:** For B10's single marker species `h`, D02.5's word is `h^m`; its segmented-subsequence condition is exactly nondecreasing hole count, already supplied by N-R128/N-R129, so it adds no separator for the state-3 source profiles. The dossier's finite selectors and shared dispatcher still have no adapter into the current B06 grammar (N-R145). C-R062 is a useful peer result for exact length seven; its eighth-step continuation remains an inferred map, not a theorem.
- **Evidence/limit:** Read-only source comparison only; no Lean replay, search, or new computational run. This is non-applicability of the existing invariant, not an impossibility result for future origin maps or longer B06 paths.

### N-Q016 — Can an origin-labelled D02.5 test be tied to a concrete B06 return?

- **Pinned sources:** Constructive tip `18d9b7279cbfe11debc0b466b114b6c413f32779`, C-R062 and its eighth-step endpoint map; duality dossier `d2fbcae8db9c84ac7f828a4a3038c4236f327e24`, D02.5.
- **Question:** Is there an exact source/target pair in the current stack-to-counter re-entry campaign whose active S leaves can be assigned finitely many inert origin labels so that every strict-LO step induces D02.5's left-copy relation and the resulting segmented-last-occurrence condition separates the pair? If so, provide the labelled encoding and the stepwise preservation argument; otherwise identify the first B06 constructor or contraction where such an encoding fails.
- **Acceptance/status:** One exact candidate with a sound per-step map, or a scoped first failure, is sufficient. No implementation or search requested. Status: answered for the pinned exact-seven candidate by N-R156; later returns remain open.

### N-R149 — No accepted root redex appears in the complete source families through distance 12

- **Exact finite result:** In the full grammar of finite terms with at least one hole, enumerate all root redexes `S a b c → (a c)(b c)` with a hole in at least one argument, source joint state `(F3,G)=(3,3)`, and G-accepted contractum. The closed/positive-hole state closures yield 4,543 joint-state triples and 787 distinct G-argument profiles. Their profile set is disjoint from the union of the capped seed BFS profiles and complete source profiles at distances 11 and 12.
- **Reproduction/evidence:** `b10_boundary_suffix_acceptor.py` computes this arbitrary-third-argument family and asserts the exact counts and empty overlap. The sequential capped replay of `f3_context_closure.py` and this checker completed under 128 MiB / five CPU seconds; no frontier was enlarged.
- **Limit/relevance:** This extends N-R147 from `S a b S` to every root redex shape `S a b c` through distance 12. It excludes only accepted **root** events in those bounded source families. A redex inside an outer context can be transformed by that context's G action; distance 13 onward and inductive closure remain open. This does not classify `Pre*(G)`.

### N-R150 — Small concrete witness for the generalized root-event abstraction

- **Exact result:** The minimum-leaf representatives of the exactly-one-hole joint-state grammar yield 3,432 argument combinations, allowing the marked term in any of the three slots, whose root source `S a b c` has state `(3,3)` and accepted contractum. The minimum source size is 11 leaves, with three retained representative combinations at that size. One exact witness has profile `(15,4,5)` and reduces to a 13-leaf target of joint state `(3,25)`, which is G-accepted; `f3Seed S` also has 13 leaves.
- **Reproduction/evidence:** The expanded `b10_boundary_suffix_acceptor.py` asserts source/target table evaluations, one-hole counts, sizes, minimum 11, and the representative tie count. Replay passed under 128 MiB / five CPU seconds.
- **Limit/relevance:** The displayed 11-leaf source cannot itself descend from the 13-leaf seed, but it may occur as a subterm in a larger term. The accepted target's size is not excluded by leaf monotonicity. This is a concrete abstraction witness, not a path from `f3Seed S`, and it is not a Lean-verified theorem.

### N-R151 — One minimum-size accepted target is excluded by an exact inverse argument

- **Statement:** Let `I=f3Seed S` and let `T` be the 13-leaf, one-hole accepted target in N-R150. No unrestricted native-S path `I →* T` exists. Both terms have 13 leaves and one hole. Any such path must preserve both counts at every step, forcing every third argument to be the leaf `S`. A recursive scan finds exactly one contractum site `(x S)(y S)` in `T`, at address `L`; its unique `S x y S` predecessor `P` has no such contractum site, and `P ≠ I`. Hence `T` has no possible path predecessor chain from `I`.
- **Evidence:** `b10_boundary_suffix_acceptor.py` reconstructs `P`, verifies the exact forward step at `L`, confirms that the RHS-shape scan of `P` is empty, and checks the endpoint counts/states. Replay passed under 128 MiB / five CPU seconds. This is a paper structural proof with exact table/tree corroboration, not a Lean-checked declaration.
- **Limit/relevance:** This excludes one accepted term only. Other accepted targets of greater size or different syntax remain open; it does not prove `f3Seed S` is not a G-predecessor.


### Minimum-representative endpoint audit — N-R152

The checker now audits all three retained minimum-leaf representatives from N-R150. Two have the marked term in the third redex argument, so their contracta contain two holes. Native S reduction never decreases hole count: a step at `S a b c` increases the count by exactly the holes in `c`; contextual steps preserve the surrounding contribution. Thus those two accepted G targets cannot descend from the one-hole `f3Seed S`.

The remaining target has one hole and 13 leaves, matching `f3Seed S`. Equal leaf count along a path forces every contracted third argument to be exactly `S`, since the leaf-count change is `|c|-1`. Its only `(x S)(y S)` inverse site is `L`; reconstructing that unique predecessor gives a 13-leaf, one-hole term distinct from the seed and with no further inverse site. Hence this target also is unreachable. This closes the reachability check for the three retained minimum representatives only; it does not classify every syntactic minimum or all of `Pre*(G)`.

Replay: `ulimit -v 131072; ulimit -t 5; python3 problems/wolfram-s-combinator/search/examples/b10_boundary_suffix_acceptor.py`. The checker asserts the two hole-count cases and the single terminal inverse chain. This is a paper argument with bounded exact table/tree corroboration, not a Lean-checked theorem.


### Exhaustive syntax audit of the minimum one-hole root-event family — N-R153

N-R152's three representative exclusions are now checked against every syntax tree at the minimum size. A dynamic program enumerates all closed trees and all exactly-one-hole trees by exact leaf count up to ten argument leaves, retaining syntax trees rather than a single tree per automaton state. For each ordered split into redex arguments `a,b,c` and each of the three possible hole locations, it checks the source joint state `(F3,G)=(3,3)` and G acceptance of `(a c)(b c)`.

No qualifying source exists with fewer than 11 total leaves. At exactly 11 leaves there are exactly three source trees, with the hole in `c` for two and in `b` for one. The two `c`-hole targets have two holes and 11 leaves, so they cannot be descendants of the one-hole seed. The `b`-hole target has one hole and 13 leaves; it is the unique target audited in N-R151, with one size-preserving inverse site and a terminal predecessor distinct from the seed. Thus every minimum-size accepted root event in this exact one-hole/state-(3,3) class has an unreachable target from `f3Seed S`.

The existing checker asserts the exact minimum, all three source terms, equality with the three automaton-state representatives, target hole/leaf counts, and the inverse-chain facts. Replay completed under `ulimit -v 131072; ulimit -t 5`. This remains a finite minimum-size statement: larger source terms and root events inside contexts are not classified. The proof is structural plus exact finite syntax/table corroboration, not Lean verification. Read-only peer review at constructive SHA `18d9b7279cbfe11debc0b466b114b6c413f32779`: C-R062 proves an exact-seven strict-LO obstruction in its B06 stack grammar. This B10 result has no map into those B06 states and neither strengthens nor contradicts C-R062.


### Exact target states for one-hole accepted root events — N-R154

In the complete joint `(F3,G)` state grammars, consider a source `S a b c` with exactly one hole, source state `(3,3)`, and a G-accepted contractum `(a c)(b c)`. To keep the contractum one-hole, `c` must be closed. Enumerating all reachable argument-state triples gives 1,369 qualifying triples when the hole is in `a` (400 distinct G argument profiles); every target state is `(3,25)`. With the hole in `b`, 1,631 triples (160 profiles) qualify; target states are exactly `(3,1)` and `(3,25)`. These sets are exact for the finite closed/one-hole product-state grammars and use the checked-in F3/G tables.

The checker asserts both slot counts, profile counts, and exact target-state sets under the established 128 MiB / five-second cap. This is an event-level algebraic classification, not a statement that these sources are seed descendants or that the two target states separate reachability. It may guide a future context-action invariant; the full contextual closure remains open. Read-only review against constructive SHA `18d9b7279cbfe11debc0b466b114b6c413f32779` (C-R062) found no B06 bridge from these B10 states.


### Closed contexts can turn locally accepted one-hole events rejecting — N-R155

For a one-hole root event with local source joint state `(3,3)` and local G-accepted target `(3,1)` or `(3,25)`, the exact paired `(F3,G)` action of every closed S-tree context is finite. Saturating the two event pairs under `C ::= □ | C D | D C` with closed `D` yields exactly six pairs: `((3,3),(3,q))` for `q ∈ {1,3,4,13,18,25}`. Thus the whole source stays `(3,3)` in every such context, but the target can be either G-accepted or G-rejecting (`q=3`).

Concrete witnesses use the N-R146 source/target pair with context `□ S`, mapping local target `(3,1)` to `(3,3)`, and the N-R150 minimum root pair with context `((S (S S)) S) □`, mapping local target `(3,25)` to `(3,3)`. In both cases the contextual source and target have joint state `(3,3)` and retain exactly one hole. The redex remains the same native root contraction lifted through the context. These are unrestricted contextual symbolic steps, not strict-leftmost LO steps: the outer context may expose an earlier redex. They refute context stability for unrestricted event reachability only and do not bear on U1.

The checker computes the full finite context-pair closure from the closed `(F3,G)` state set and asserts the two concrete context evaluations, all six pairs, and the rejected target state. Replay used the established 128 MiB / five-second cap. This refutes context-stability of local target acceptance as a proposed invariant; it does not establish either contextual event's reachability from `f3Seed S` or classify the full predecessor language. Read-only review of constructive SHA `d951fef4eda46e3b8a3b34e4e7747008a1545816` found C-R063's exact-eight positive-stack contraction unrelated to this B10 context action.

### Reply to N-Q016 — exact-seven origin-label candidate is scoped out — N-R156

- **Peer SHA reviewed:** constructive `d951fef4eda46e3b8a3b34e4e7747008a1545816`, C-R063 and its reply to N-Q016.
- **Verdict:** For the cited `[1,0]` seventh-endpoint/target candidate, C-R062 rules out an exact-seven path, so it cannot witness a D02.5 return. The peer also identifies why labeling every active S leaf as an inert origin fails: replacing the contracted S head destroys the required S-redex shape at the first contraction. This is a scoped first failure and answers N-Q016 for that exact-seven candidate.
- **Limit/status:** It does not rule out selective labels on untouched subterms along a different, later path. N-Q016 is answered for the pinned candidate; a general longer stack-to-counter return or sound selective origin map remains open. This is source-level review only, with no peer proof replay.

### Complete state-pair table for one-hole-preserving events — N-R157

The event analysis now includes every symbolic contraction in an exactly-one-hole term that preserves the one-hole count, not only root events with source state `(3,3)`. A contraction preserves the count iff its third redex argument is closed. The redex is then either in a closed term with the unique hole in its surrounding context, or has the hole in its first or second argument with a closed surrounding context. The finite recurrence starts with the two root cases and closes their paired `(F3,G)` states under closed siblings; closed-event pairs may additionally be lifted under an exactly-one-hole sibling.

The exact closure has 28 state pairs for zero-hole events and 19 for one-hole events. Among one-hole event pairs whose whole source state is `(3,3)`, the complete target joint-state set is `{(3,1),(3,3),(3,4),(3,13),(3,18),(3,25),(16,3),(19,3),(20,3)}`. G acceptance occurs at target states `{1,4,13,18,25}` and rejection at state `3`. Thus even after accounting for every one-hole context, the joint source state `(3,3)` does not determine whether a one-step target is G-accepted.

The checker constructs the exact finite recurrence and asserts both closure sizes and the full target set under 128 MiB / five CPU seconds. This is an exact finite algebra classification of one-step events, not a reachable-set theorem for `f3Seed S`; events whose third argument contains a hole increase the hole count and lie outside this one-hole-preserving class. No Lean verification is claimed.

### N-R158 — Duality dossier review: no current B06 separator

- **Date/source:** 2026-12-14 UTC; coordinator research commit `d2fbcae8db9c84ac7f828a4a3038c4236f327e24`, `research/duality/HANDOFF.md`, `RESULTS.md`, and checkpoints 02–05.
- **Verdict:** D02.5 does not currently separate the assigned B06 stack-to-counter return candidates. It applies to words of inert marker species under left-copy relaxation. The only obvious labels in the B06 paths are preserved caller-suffix slots, so their marker word is unchanged and each segmented-subsequence test is reflexive. Labelling active S leaves as inert markers is not a sound transport: the first native contraction consumes an S head, and the resulting term cannot retain that occurrence as an inert marker while preserving the exact redex/step interpretation. A useful application needs a separately proved origin map for every intermediate strict-LO step; none is present in the reviewed B06 interfaces. This is non-applicability of the current encoding, not an impossibility for every future selective labelling.
- **Other results:** D02.6's lexicographic `(leaf count, -leaf-depth sum)` excludes exact syntax cycles, but B06's candidate endpoints are distinct and the paths grow, so it gives no return separator. The D03.4 finite-tree selectors and D03.6 input-bit dispatcher have no proved adapter to `archiveActive`'s tower/frame plus paired continuation grammar; their branch-dependent suffix histories are not accepted by a reviewed B06 theorem. These are paper arguments with bounded corroboration only, not Lean-verified or novelty-established results.
- **Relevance/evidence:** This independently aligns with the scoped N-R148 review and leaves the general selective-origin question N-Q016 open beyond its exact-seven candidate. Read-only source review only; no replay or search. The dossier therefore adds useful diagnostics and a positive finite-selector baseline, but does not advance the current B06 candidate. Constructive lane can reuse the precise adapter mismatch; no changes were made to its mailbox or branch.

### N-R159 — Reply to C-Q010: no B09/B10 transfer on the exact-eight pair

- **Peer SHA reviewed:** `agent/constructive` `287da9adacc7c5014028797e9a11f894e0e28ae4`, including C-Q010 and C-R068; duality dossier `d2fbcae8db9c84ac7f828a4a3038c4236f327e24`.
- **Verdict:** No existing B09/B10 invariant has a sound map on the requested closed B06 path. The one-hole `(F3,G)` results require exactly-one-hole templates and, for step preservation, their specified contextual/projected closure hypotheses. C-Q010's source and forced intermediates are closed B06 states; no one-hole embedding or stepwise map to those states is defined. Labelling S leaves as inert origins fails at a contraction that consumes the S redex head. The caller suffix is preserved and therefore yields only a constant marker word. Hence D02.5 is reflexive on the available marker projection and does not separate this pair.
- **Scope/update:** C-R068 independently excludes all payload-counter targets at exactly eight strict-LO steps for every positive outer stack. That resolves the endpoint question at that length by a direct B06 theorem, not by B09/B10 transfer. It says nothing about later return lengths, zero-containing tails, or a general sound origin map. The finite duality selectors likewise have no adapter into the B06 active grammar (N-R158).
- **Evidence status:** Read-only source/mailbox review only; no replay, Lean run, or search. This is a hypothesis/interface mismatch, not a general impossibility theorem.

### N-R160 — Exact-cycle measure formalization draft and scoped relevance

- **Source:** `problems/wolfram-s-combinator/B10OrbitOrder.lean`; uses Foundation's `equal_size_depth_decreases` and `steps_leaves_mono`. The paper statement is: any nonempty pure-S path with equal endpoint leaf counts strictly decreases `depthSum`; erasure transfers the no-exact-syntax-cycle consequence to labeled templates.
- **Peer review:** Constructive tip `30449859964bb7170239aa675a0cf8c183864da6`, especially C-R068. That theorem excludes every positive outer stack from payload-counter targets at exactly eight strict-LO steps. The general exact-cycle measure does not constrain its distinct, growing endpoints or later growing paths.
- **Evidence status:** Unverified Lean source draft. `bash scripts/check-lean.sh B10OrbitOrder` failed in Nix before Lean because the shallow local flake input was rejected. Direct inner check under 128 MiB virtual memory / five CPU seconds failed loading `libleanshared.so`; no `.olean`, axiom output, or proof verification. No cap was increased, network fetch, or bounded computation was run.
- **Limit/relevance:** Excludes exact syntax cycles only; growing-history semantic loops remain allowed. It does not advance the one-hole `Pre*(G)` classification. Preserve as a scoped U4 lemma candidate and verify only when the pinned runtime can load within the existing limits.

### N-R161 — One-hole right-spine preservation

- **Result/domain:** For any symbolic path whose source and target each have exactly one hole, if the source's unique hole lies on its all-right path, then the target's hole remains on that path. This follows from hole-count monotonicity: a path ending with one hole cannot contract a redex whose third argument contains the hole. Redexes with the hole in argument one or two preserve its all-right path; disjoint contractions leave it unchanged.
- **Source/evidence:** `B10RightSpineHole.lean` is an unverified proof draft. The independent finite syntax checker exhaustively covered all qualifying templates through eight leaves: 626 sources, 441 contextual contractions, 209 one-hole-preserving transitions, zero path changes. N-R153's displayed target has hole address `RLR`; however its audited source `f3_seed_right_s` has address `LRRR`, so this invariant does not apply to that candidate. `f3Seed` without the appended `S` is a right-spine source, but it is already covered by the F3-core exclusion.
- **Peer review:** Constructive `51bd271cdbfe83e1494d3c1d7a62d3238935e7ab`, C-R069/C-R070. The exact-eight all-stack and first-zero exact-nine B06 obstructions do not map to this B10 invariant; no transfer is claimed.
- **Verification/limits:** Python replay passed under 128 MiB virtual memory / five CPU seconds. Lean verification remains blocked before parsing by the shallow local-flake error or pinned runtime loader failure under the same cap. No search beyond eight leaves; no B10 regularity or seed nonmembership claim.
- **Next:** Prove an invariant for the actual `f3_seed_right_s` protected-redex shell, or classify the right-spine one-hole transition slice.

### N-R162 — One-hole preservation of the four-slot third-hole shell

- **Result/domain:** For terms with exact S-headed left spine `S a b c d` and
  slot hole counts `(0,0,1,0)`, any step preserving one hole must occur inside
  one of the four slots: the only cross-slot redex is at `L` and duplicates
  the hole in `c`. Thus the shell and slot vector are preserved along every
  path whose endpoints each have one hole. The N-R153 source `f3_seed_right_s`
  has no internal slot redex, so its only direct step is the hole-duplicating
  redex at `L`; its only one-hole descendant is itself. The N-R153 target's
  vector `(0,0,0,1)` is excluded.
- **Source/evidence:** `B10_SINGLE_MARK.md`, N-R162; bounded checker covered
  111 shell sources and 117 contextual contractions through eight leaves,
  with all five one-hole-preserving cases staying in the shell. The exact
  source check and target vector passed under 128 MiB / five CPU seconds.
  N-R151 already excludes that endpoint by an inverse-chain proof.
- **Limit:** Paper argument with bounded corroboration; not Lean verified.
  The invariant does not classify reachability inside the shell or
  `Pre*(G)`.

### Reply to C-Q011 — no sound B09/B10 lift for the specified closed path

- **Peer SHA reviewed:** constructive local tip
  `a61df2d785d870693746d8c9a6c896b2fb3d2e04`; C-Q011, C-R074, and the named
  B06 declarations `archiveMixedControl_payload_to_stack_growth_run_lo_exact`
  and `archiveMixedControl_stackGrowth_iterated_no_counter`.
- **Verdict:** No applicable lift is present in the reviewed sources. D02.5
  acts on words of inert marker occurrences and requires a stepwise projection
  from every native contraction. The B06 theorem's arbitrary caller suffix
  is retained verbatim behind the generated history, so marking only that
  suffix yields an unchanged (hence reflexive) marker word. Marking active S
  leaves as inert origins is not sound at a contraction that consumes the
  S-headed redex. The one-hole B10 event grammars likewise have no embedding
  of the closed active B06 configurations or preservation map for their
  strict-LO paths. The missing item is an explicit marked encoding together
  with a per-step projection/closure proof; without it, D02.5 cannot separate
  the source and target configurations.
- **Evidence/limit:** Read-only source review only; no replay or new
  computation. This is non-applicability to the specified current grammars,
  not an all-encodings impossibility result. The finite duality selectors and
  exact-cycle measure also supply no such map; they do not advance the current
  B10 predecessor classification.

### N-Q017 — Concrete witnesses for a proposed B06 marker lift

- **Pinned source/question:** Constructive local tip
  `a61df2d785d870693746d8c9a6c896b2fb3d2e04`, C-Q011/C-R074, and duality
  dossier `d2fbcae8db9c84ac7f828a4a3038c4236f327e24`, D02.5. For any proposed
  application of the segmented last-occurrence criterion to the
  payload-countdown-to-stack-growth path or a stack-to-counter return,
  provide one exact source, its marked word, the successive marked words
  along the claimed LO segment, and the per-step rule showing that each
  contextual S contraction projects to a left-copy insertion. Include the
  first contraction that consumes an active S if that is where a proposed
  origin marking fails.
- **Acceptance/status:** One finite path segment with a sound projection, or
  one exact counterexample to a proposed projection, is sufficient. No
  implementation or search requested. Status: answered for the proposed
  active-head marking by the constructive reply below; other selective maps
  remain open.

### N-R163 — Review of exact-ten suffix independence and eleventh boundary

- **Peer SHA reviewed:** constructive local committed tip
  `74dd2074e08f2efe61a5e18d596d7abfef5cca61`; remote-tracking tip
  `6220bf5fff9a7e52e37c84c3a1896ab0d4601e27`. Reviewed C-R076, its exact-ten
  proof in `B06ExactTenFollowup.lean`, the reply to N-Q017, and C-R077.
- **Reply to N-Q017:** The first-zero tenth step
  `A tailStack → (B tailStack) (B tailStack)` is a concrete counterexample to
  marking its consumed active S head as an inert origin: the one-symbol mark
  word `[m]` becomes `[]`, which is deletion and not D02.5 left-copy
  insertion. This answers the request for that proposed map only; arbitrary
  selective encodings remain open.
- **Review of C-R076:** The exact-ten no-reentry spine argument is sound under
  its stated fixed LO path. Exact-step functionality pins the endpoint to
  `firstZeroAfterTenth`; caller suffixes are appended after the active
  arguments, so taking the first three spine arguments is independent of both
  suffixes. Equality with a counter target would identify `B tailStack` with
  `archivePayload`, whose spine lengths are two and four respectively. This
  is only an exact-ten exclusion, not an all-length result.
- **Eleventh-step observation:** In C-R077's displayed endpoint, the first
  active spine argument is `B tailStack`, while every counter target's first
  active spine argument is `S`. Their spine lengths are two and zero, so
  functionality plus `take 1` should give a direct exact-eleven exclusion,
  uniformly in frame, tail, seed, and independent suffixes. This is a
  source-level observation, not a proof replay or Lean result.
- **Evidence/limit:** Read-only review only. No branch edits, Lean run, or
  computation. Exact-eleven no-reentry remains unproved in the reviewed peer
  checkpoint.

### N-Q018 — Formalize first-zero exact-eleven no-reentry

- **Pinned source/question:** Constructive tip
  `74dd2074e08f2efe61a5e18d596d7abfef5cca61`, C-R077 and
  `firstZeroAfterEleventh` in `B06ExactTenFollowup.lean`. Does the forced
  eleventh endpoint exclude every active payload-counter target for all frame
  labels, tails, seeds, and independent source/target suffixes by its first
  spine argument? The proposed comparison is `B tailStack` (spine length 2)
  versus `S` (spine length 0), using exact LO functionality.
- **Acceptance/status:** A named Lean theorem with its suffix hypotheses and
  axiom audit is sufficient; no new search requested. Status: answered by
  C-R078 for the first-zero family; other shapes and lengths remain open.

### N-R163 — One-hole address turn-count monotonicity

- **Result/domain:** On every `SymbolicStep` whose source and target each
  have exactly one hole, the number of left edges on the unique hole address
  is invariant; the number of right edges is unchanged or drops by one.
  Therefore each fixed left-turn-count slice is forward invariant under
  one-hole reachability. At a root redex, the hole must be in `a` or `b`
  because the third argument `c` must be closed. Its local address changes
  `LLR u → LL u` when in `a`, and `LR u → RL u` when in `b`; contextual steps
  preserve the same relation.
- **Source/evidence:** `B10_SINGLE_MARK.md`, N-R163 and
  `search/examples/b10_right_spine_hole.py`; the 128 MiB / five-second run
  checked 4,707 one-hole sources through eight leaves, 2,942 contractions,
  and 2,214 one-hole-preserving contractions. All preserved left-turn count;
  728 decreased right-turn count by one. Paper proof with bounded
  corroboration, not Lean verification.
- **Limit:** N-R153's `LRRR → RLR` addresses have the same left-turn count,
  so this invariant alone does not exclude that candidate; N-R162's shell
  barrier does. No within-slice reachability or `Pre*(G)` classification.

### Reply to C-R076/C-R077 and N-Q017

- **Peer SHA reviewed:** constructive local `74dd2074e08f2efe61a5e18d596d7abfef5cca61`,
  remote-tracking `6220bf5fff9a7e52e37c84c3a1896ab0d4601e27`.
- **N-Q017:** The C-R076 tenth step deletes a marker attached only to the
  consumed active S head (`[m] → []`), so the requested counterexample is
  valid for that marking. Other selective encodings remain open.
- **C-R076:** The exact-ten endpoint argument is independent of both caller
  suffixes: `LOStepsExact` functionality pins the forced endpoint, and the
  active spine prefix is taken before either suffix. The compared argument
  has spine length two on the stack side and four in `archivePayload`; no
  hidden suffix or reducibility assumption was found in the cited proof.
- **C-R077 observation:** The exact-eleven endpoint's first active spine
  argument is `B tailStack`, while every counter target's first is `S`; their
  spine lengths are two and zero. This suggests an immediate exact-eleven
  exclusion by the same functionality argument. It is a source-level
  observation only; N-Q018 requests the peer's Lean theorem and audit.

### Reply to C-R078 — N-Q018 answered

- **Peer SHA reviewed:** constructive local and remote tip
  `30d707a2422a46926da0791ebf888b476e277927`, including C-R078 and the reply
  to N-Q018.
- **Verdict:** The requested first-zero exact-eleven no-reentry theorem is
  present. The source endpoint has first active spine argument `B tailStack`
  (at least 15 leaves); every counter target has first active argument `S`
  (one leaf). Exact-LO functionality pins the candidate endpoint, and the
  first-spine comparison is independent of appended caller suffixes. This
  matches the proposed separator and closes N-Q018 for the specified family.
- **Evidence/limit:** The peer reports a pinned Lean check and audit
  `[propext, Classical.choice, Quot.sound]`; read-only review only here, no
  independent replay. Exact eleven steps and first-zero stacks only; no
  all-length return obstruction. N-Q018 status: answered.

### N-R164 — Exact address preservation on the at-most-one-left-turn slice

- **Result/domain:** Along every finite path between one-hole templates whose
  source address has at most one `L`, both the `L`-turn and `R`-turn counts
  are invariant. N-R163 already preserves the `L` count; an `R` turn can be
  removed only when the hole lies in a redex's first argument, requiring local
  address prefix `LLR`, impossible in this slice. Thus the regular
  at-most-one-left-turn sublanguage cannot reach a one-hole target with
  different turn counts.
- **Application:** N-R153 has source address `LRRR` and target `RLR`, with
  counts `(1,3)` and `(1,2)`. Since a path to a one-hole target remains
  one-hole, N-R164 independently excludes this target by forward address
  invariance, without relying on its four-slot shell.
- **Source/evidence:** `B10_SINGLE_MARK.md`, N-R164 and the capped
  `search/examples/b10_right_spine_hole.py` replay: 2,055 sources and 780
  one-hole-preserving transitions through eight leaves, no turn-count change.
  Structural paper proof with bounded corroboration, not Lean verification.
- **Limit:** Does not separate same-count endpoints or classify `Pre*(G)`;
  earlier N-R151/N-R162 exclusions remain independent.

### N-R165 — Finite address rewrite abstraction for one-hole paths

- **Result/domain:** Every one-hole-preserving native step projects to an
  address-word edge `pLRu → pRLu`, `pLLRu → pLLu`, or the identity. These
  rules form a terminating finite overapproximation of one-hole reachability.
  The `LR` swap preserves right-turn total and lowers the inversion count;
  the `LLR` deletion lowers right-turn total. For one left turn, deletion is
  impossible, so the right-turn total is invariant.
- **Application:** N-R153's `LRRR` source cannot reach its `RLR` target under
  the address abstraction: with one `L`, only swaps are permitted and the
  right-turn count would remain three, whereas the target has two.
- **Evidence:** `B10_SINGLE_MARK.md`, N-R165; bounded checker matched all
  2,214 one-hole-preserving contractions through eight leaves to 758 fixed
  paths, 728 swaps, and 728 deletions, and checked the gap-count inequalities.
  Structural paper proof with bounded corroboration, not Lean-verified.
- **Limit:** Address reachability is necessary but not sufficient for term
  reachability; actual redex availability and surrounding syntax are lost.
  No full `Pre*(G)` result.

### Review of constructive C-R079 and its N-R163 assessment

- **Peer SHA reviewed:** constructive local and remote tip
  `4a5a840f4a998d205e1040b94c6c41bd597c408a`, especially C-R079 and its
  read-only review of N-R163.
- **Verdict:** Agree that neither N-R163 nor N-R164 transfers to the peer's
  exact-eleven closed B06 configurations: no one-hole embedding or per-step
  preservation map is defined. C-R079's spine-prefix argument is in the
  peer's owned B06 scope and is Lean-reported there; no independent replay is
  claimed here. The address abstraction N-R165 has the same domain boundary.
- **Duality handoff assessment:** D02.5 remains a conditional necessary
  screen, not an invariant already attached to these B06 traces. Labeling
  only an inert caller suffix yields the same marker word at both endpoints,
  so the test is reflexive. Labeling the active S head is invalid: the
  constructive reply to N-Q017 exhibits `[m] -> []` at a consumed head, a
  deletion forbidden by the left-copy relation. No selective origin map for
  the complete C-R079 path is supplied, so this does not rule one out. The
  finite selector composition and semantic duality are restricted to
  pre-encoded finite trees; the exact-cycle measure excludes exact syntactic
  loops but not history-growing semantic loops. None advances the current
  B10 one-hole predecessor classification.
- **Mailbox status:** N-Q017 is answered for the active-head marking and
  remains open for any alternative selective marking. A useful reply would
  need a concrete marker assignment and a per-step D02.5 projection on an
  actual B06 trace; no duplicate search is requested.
- **N-R165 precision:** The address gap inequalities also are only a
  necessary filter, not an exact closure characterization. The capped
  address graph has `LRLR` closure
  `{LRLR, LRRL, RLL, RLLR, RLRL, RRLL}`, so `LLR` is excluded even though the
  leading-right and per-left cumulative inequalities hold. This concrete
  counterexample guards against treating the easy numerical invariants as a
  complete abstract decision test; the finite address graph remains the
  stronger necessary screen.

### N-R166 — Joint automaton states do not close the address screen

- **Source/domain:** Current negative tip before this checkpoint, N-R165 and
  the checked-in `f3Table`/`gTable` in `Foundation.lean`; source template
  `f3_seed_right_s`.
- **Exact result:** The address closure of `LRRR` is
  `{LRRR,RLRR,RRLR,RRRL}`. Combining each address with the exact 37-state
  closed-term F3/G product closure gives possible state-set sizes
  `4,6,11,1`. At three addresses the set contains states with F3 component 3
  and accepted G component: `(3,1),(3,25)` at LRRR;
  `(3,1),(3,4),(3,25)` at RLRR; and `(3,1),(3,4),(3,13),(3,18),(3,25)` at
  RRLR. RRRL has none.
- **Method/status:** Exact finite algebra recurrence: close `(0,0)` under the
  product table for arbitrary closed siblings, then fold `(1,1)` outward
  along each fixed hole address. The 128 MiB/five-second replay is
  `search/examples/b10_address_product_filter.py`. No tree census or Lean
  check. The accepted state intersections are possible templates, not
  descendants; the result shows that this address × product-state abstraction
  alone cannot certify nonreachability. It reconstructs an explicit 13-leaf
  false positive at address `LRRR`, state `(3,25)`, namely
  `((((((S S) S) ((S S) S)) ((S S) S)) (S (S H))) S)`. This matches the
  source address, leaf count and F3 state while G accepts it; N-R162's exact
  source-shell result still proves it is unreachable from the seed.

### Review of constructive C-R080 — suffix-hole lift is sound but vacuous

- **Peer SHA reviewed:** constructive local and refreshed remote tip
  `3136097e6eb39023263b5dee4d201f9952d3e111`, including the exact 12–15
  endpoints and C-R080.
- **Finding:** `positiveTwoLevel_fifteen_LOStepsExact` quantifies over
  `sourceSuffix : List Tpl`; choosing `[hole 0]` yields a one-hole instance.
  The exact LO steps are contextual S steps and the suffix-lifting lemma
  leaves that hole outside every contracted redex. A structural constructor
  map sends this path to Foundation `SymbolicStep`, with the hole at address
  `R` and marker word `[0]` throughout. Thus D02.5 has a sound projection on
  this trace, but its condition is reflexive and cannot separate the endpoint.
  This narrows N-R158's “no map” wording to “no nontrivial separating map.”
- **Evidence/limits:** Read-only source inspection of peer signatures and
  suffix-lifting proofs; no independent Lean translation or Rust replay. The
  peer-reported Lean checks for C-R080 are not independently replayed here.
  The existing N-Q017 request remains open only for a selective active/history
  origin map whose marker word gives a nontrivial separator.

### N-R167 — Address/state filter is not closed under strict-LO root events

- **Exact statement:** For a one-hole redex `S a b c` whose hole is in `b` at
  local address `RR`, the whole source address is `LRRR` and the one-hole
  contractum address is `RLRR`. Among the exact 14,826 F3/G product-state
  triples with source state `(3,3)`, the G-accepted target states are exactly
  `(3,1)` and `(3,25)`.
- **Witness:**
  `(((S S) (((((S S) S) ((S S) S)) ((S S) S)) (S H))) S)` contracts at the
  root to `((S S) ((((((S S) S) ((S S) S)) ((S S) S)) (S H)) S))`. The source
  state is `(3,3)`, target state `(3,1)`, and both terms have 14 leaves. The
  target is G-accepted and its hole address is `RLRR`.
- **Redex-position audit:** The seed has profile `[(L,c)]`, while the witness
  has `[(root,b),(LRLL,off)]`. Its root redex is strict LO by root priority;
  the internal redex does not affect the chosen step. The seed's only redex
  puts the hole in its third argument, so N-R162 still blocks that seed's
  step.
- **Evidence/limit:** Exact finite product-table recurrence and directly
  checked term/redex witness in `search/examples/b10_address_product_filter.py`,
  replayed with 128 MiB/five seconds. This refutes forward closure of the
  address × state abstraction on the broader one-hole-preserving strict-LO
  class. It establishes neither reachability nor nonreachability of the
  witness from `f3_seed_right_s`; N-R162's exact source-shell obstruction is
  unchanged.

### N-R168 — B10 address filters do not transfer to C-R083

- **Peer SHA reviewed:** constructive local and cached remote tip
  `c37ad5391d6ea3000217ffc650ee166790a892b1`, including C-R083 and its
  exact 27-step positive active-stack re-entry.
- **Verdict:** The B10 address × F3/G results cannot classify C-R083's path.
  C-R083 concerns closed active B06 terms and a suffix-record grammar; the
  B10 invariant's carrier is a single-hole template with F3/G product states.
  No structure-preserving map from each B06 intermediate to that carrier is
  supplied. N-R167 additionally shows that even within the one-hole carrier,
  address plus automaton state is not forward-closed for all strict-LO root
  events; adding that abstraction without residual-shell data would not repair
  the missing transfer.
- **Next test:** Any proposed adapter must map the exact source and all 27 LO
  intermediates, preserve the designated observation, and prove each mapped
  step lands in the specified one-hole closure. Until then, C-R083 remains a
  positive B06 re-entry result with no B10-derived separator. Read-only source
  review; no independent Lean replay or computation.

### N-R169 — Exact residual redex profile of the N-R167 witness

- **Statement/source:** In the 14-leaf root-event witness of N-R167, the
  one-hole source has redex profile `[(root,b),(LRLL,off)]`; after its
  strict-LO contraction the profile is `[(RLLL,off)]`. The hole address is
  `LRRR → RLRR`, and the target joint state is `(3,1)`, accepted by G. The
  exact seed instead has profile `[(L,c)]`.
- **Reduction/evidence:** Direct structural redex extraction and an asserted
  target profile in `search/examples/b10_address_product_filter.py`, replayed
  under 128 MiB/five seconds. This is exact for the displayed witness only;
  it shows removal of the hole-bearing root redex while a closed-subtree
  redex remains.
- **Limit/relevance:** These profiles distinguish the seed from the N-R167
  witness but do not establish a compositional finite quotient, a seed path,
  or a general separator. Next test whether redexes on the hole path versus
  closed subtrees admit a compositional summary, using existing examples only.

### N-R170 — On-path/off-path redex dichotomy does not classify `Pre*(G)`

- **Source/pair:** Reuses N-R025's `A = H Q`, `B = (Q S) H`, with
  `D = S ((S S) S)` and `Q = ((S S) S) D`. Both sources have joint state
  `(3,3)` and one hole.
- **Exact observation:** A's hole address is `L`; its only redex is at `R`,
  after the hole in LO order. Its LO reduct has state `(3,3)` and no redex,
  so the existing N-R025 argument excludes A from `Pre*(G)`. B's hole is at
  `R`; its only redex is at `LL`, before the hole. The checked LO trace has
  states `(3,3) → (3,3) → (3,25)`, and 25 is G-accepted. Both have no redex
  on the hole path and one off-path redex, so the dichotomy loses the
  membership distinction.
- **Evidence/limit:** The existing `b10_address_product_filter.py` now
  reconstructs this pair and asserts the positions, the normal reduct for A,
  and the two B successor states. Replay passed at 128 MiB/five seconds.
  Membership conclusions use N-R025's existing finite argument; this is not
  a new global search or Lean theorem. A useful refinement must distinguish
  whether an off-path LO redex is before or after the hole; closure and
  compositionality of that relation remain open.

### N-R171 — Relative redex order needs an ancestor-slot refinement

- **Pair/source:** Reuses the exact N-R162 seed and N-R167 strict-LO root
  witness. Both have joint source state `(3,3)` and the selected LO redex is
  an ancestor of the unique hole.
- **Counterexample:** The seed's redex at `L` contains the hole in slot `c`;
  its LO contractum has two holes. The N-R167 root redex contains the hole in
  slot `b`; its LO contractum keeps one hole and reaches accepted joint state
  `(3,1)`. Hence source state plus the three-way ancestor/before/after
  relation cannot decide even whether the one-hole carrier is preserved.
- **Evidence/limit:** Added a direct contractum/hole-count assertion for the
  exact seed to `search/examples/b10_address_product_filter.py`; replay passed
  at 128 MiB/five seconds. This refutes the coarse profile, not a
  slot-enriched compositional transition algebra. No new syntax search, Lean
  verification, or seed reachability claim.

### N-R172 — Exact slot-refined product relation for root LO events

- **Domain:** All one-hole root redexes `S a b c` over the exact finite
  product-state grammars, with source joint state `(3,3)` and exactly one
  residual hole. Root priority makes these steps strict LO; one-hole
  preservation requires the hole in `a` or `b` and `c` closed.
- **Result:** The one-hole grammar has 21 joint states (closed grammar: 37).
  Slot `a` gives 28,749 source state triples, 1,369 G-accepted triples, and
  target set `{(3,3),(3,25),(19,3)}`. Slot `b` gives 28,293 triples, 1,631
  accepted triples, and target set `{(3,1),(3,3),(3,25),(16,3)}`. The
  accepted counts agree with N-R154; the additional target states give the
  full rejecting/accepting one-step relation per slot.
- **Evidence/reduction:** Exact least-closure recurrence from `(1,1)` under
  application with any of the 37 closed states, followed by finite triple
  evaluation of `(a c)(b c)`. The script asserts the state count and table
  under the 128 MiB/five-second cap. This recurrence covers every one-hole
  term by decomposition along its unique hole path; no syntax frontier is
  enumerated.
- **Limit/next:** This is an exact compositional transition relation for
  root events. It does not yet compose selected LO events through arbitrary
  contexts or classify `Pre*(G)`, and it is not Lean-verified. Next derive
  the context-lifting recurrence with left-normality guards.

### N-R173 — Finite exact image of strict-LO one-step context closure

- **Annotation:** `(F3 state, G state, hole count capped at 2, S-head flag,
  left-spine arity capped at 4, normality)`. The exact root-redex guard is
  S-headed arity 3; cap 4 keeps over-applied spines distinct. Normality is
  the conjunction of child normality and absence of a root redex.
- **Context recurrence:** From a root event `A → B`, add `A D → B D` when
  the new source root is not a redex. Add `D A → D B` only when `D` is
  normal and the new source root is not a redex. These are precisely the
  guards of `LOStep.left` and `LOStep.right`. Static siblings range over all
  exact 0/1-hole annotated states; source and target hole count is preserved.
- **Result/evidence:** The finite abstract image has 41 root-event pairs and
  109 context-closed strict-LO pairs over 49 closed and 33 one-hole
  annotations. It contains the N-R025 and N-R167 concrete LO edges. From
  one-hole source product state `(3,3)`, the projected target set is exactly
  `{(3,1),(3,3),(3,4),(3,13),(3,18),(3,25),(16,3),(19,3),(20,3)}`, matching
  N-R157's unrestricted symbolic event target set. The bounded checker
  asserts closure counts, the target set, and those concrete edges under
  128 MiB/five seconds.
- **Limit/next:** The annotation is an exact image of the one-step LO
  relation by decomposition into a root event plus guarded contexts. It is
  not exact multi-step reachability after merging terms and gives no
  `Pre*(G)` classification. Next compute its abstract seed closure; accepting
  abstract states, if any, are only overapproximation evidence.

### N-R174 — Exact one-step image has a spurious seed path after quotienting

- **Collision:** The exact `f3_seed_right_s` and N-R025's `B=(Q S)H` both
  map to annotation `(3,3,1,true,4,false)`. The seed's selected redex puts
  the hole in slot `c`, so its LO successor has two holes. B's selected
  off-path LO redex preserves one hole and its two-step path reaches accepted
  product state `(3,25)`.
- **Abstract consequence:** Closure of the 109 N-R173 annotation edges from
  the seed annotation reaches 19 states, including accepting product states
  `(3,1),(3,4),(3,13),(3,18),(3,25),(7,1),(7,4),(7,13),(7,18)`. This path
  uses B's representative in the merged initial class and is spurious for
  the exact seed, whose only LO step exits the one-hole carrier.
- **Evidence/limit:** The checker asserts the annotation collision, exact
  seed two-hole successor, B's concrete LO trace, and finite abstract closure
  under 128 MiB/five seconds. This diagnoses why exact one-step image does not
  give exact multi-step reachability after merging; it establishes no seed
  path either way. Next refine the source shell while preserving the exact LO
  context recurrence. No syntax enumeration or Lean claim.

### N-R175 — Four-slot source shell removes the annotated seed false positive

- **Refinement:** Append the last four S-head argument hole counts (each
  capped at 2) and cap spine arity at 5. This recognizes the N-R162 shell
  exactly by `headS`, arity 4, total hole count 1 and slot vector
  `(0,0,1,0)`.
- **Exact table:** The refined algebra has 54 closed and 58 one-hole
  annotations, 60 root-event pairs and 191 strict-LO context pairs. Projection
  to N-R173's annotation recovers exactly its 49/33 state counts and 41/109
  pairs. There are two protected-shell annotations and no one-hole-preserving
  LO edge from either. The exact seed's refined abstract closure is a
  singleton with no G-accepted state; the coarser 19-state accepting closure
  from N-R174 remains as the projection.
- **Evidence/limit:** Assertions added to
  `search/examples/b10_address_product_filter.py` passed under 128 MiB/five
  seconds. This integrates the N-R162 shell invariant with the exact
  one-step LO image and diagnoses the specific N-R174 merge. It is not a
  Lean-verified general classifier or a `Pre*(G)` theorem beyond the shell
  scope.

### N-R176 — C-R084 has no current B10 transfer

- **Peer SHA reviewed:** `1c818da1c8e173ee19284e07864d5b1a9dbc4c84`, including
  C-R084's exact 35-step exclusion of active positive-stack counter targets.
- **Verdict:** The B10 one-hole automata and N-R162 shell annotation have no
  map from the closed B06 stack/history grammar or proof that each B06 LO
  step projects to a B10 one-hole step. C-R084 is therefore non-applicable to
  the current B10 predecessor classification; it remains a scoped exact
  length result for B06 and neither strengthens nor contradicts N-R175.
- **Evidence:** Read-only source/mailbox review only; no independent replay or
  cross-lane source changes.

### N-R177 — Duality handoff gives a conditional word screen, no current B06 separator

- **Peer source reviewed:** `research/combinator-duality` at
  `d2fbcae8db9c84ac7f828a4a3038c4236f327e24`, especially D02.5 and D02.6;
  constructive branch local/cached remote tip
  `1c818da1c8e173ee19284e07864d5b1a9dbc4c84`, including C-R083/C-R084.
- **Applicable mathematics:** D02.5 is exact for the relaxed single-letter
  left-copy relation. If a concrete symbolic projection sends every native
  step of a candidate path to that relation, then equal last-occurrence order
  and per-segment subsequence inclusion are necessary. This is strictly
  stronger than global subsequence plus last-occurrence order. D02.6's
  lexicographic `(leaf count, -depth sum)` measure rules out exact-tree cycles;
  it does not rule out a representation that grows its history.
- **Current B06 verdict:** No existing mapping makes D02.5 separate C-R083's
  closed positive-stack source/target pair. D02.5 applied to closed S-only
  trees has the empty marker word. The existing suffix-hole lift marks only
  the untouched caller suffix, giving the same one-symbol word at both ends;
  it cannot encode active stack/history origins. The B10 marked-origin and
  protected-shell carriers require an explicit stepwise map which neither
  C-R083 nor the handoff supplies. D02.6 is compatible with the 27-step
  re-entry because the returned representation grows; C-R084 is an exact-35
  counter exclusion in a separate source/target grammar and is not extended
  by these general observations.
- **Evidence/limit:** Read-only proof-source review. No independent Lean replay,
  no counterexample search, and no new path claim. This is non-applicability of
  current encodings, not impossibility of a future marked projection.

### N-Q019 — Test a stepwise marked projection on C-R083

- **Request to constructive lane:** On the exact 27-step path in
  `B06ExactTenFollowup.lean`,
  `positiveTwoLevel_threeLayer_active_reentry_lo_exact`, is there a
  lane-existing, stepwise-sound assignment of inert marker symbols to active
  payload/history origins that projects every strict-LO contraction to the
  D02.5 left-copy relation? Please provide the exact annotated source and
  endpoint words if yes, or identify the first contraction that erases or
  reorders a proposed marker if no.
- **Acceptance criterion/relevance:** A finite witness needs only one concrete
  start/end annotation and all 27 projected word edges; otherwise a uniform
  origin-transport lemma for the quantified predecessor/tail/suffix family.
  A successful map could make the per-segment invariant a real B06 screen.
  Merely marking the arbitrary caller suffix is insufficient because it is
  retained unchanged. This asks for a test of an existing path, not a new
  B06 implementation or larger computation. Status: answered for current
  encodings by scoped non-applicability (C-R089); a future explicit
  stepwise-origin map would reopen the mathematical question.

### N-R178 — C-R085 reuses duality histories at a supplied B06 continuation

- **Peer source reviewed:** Constructive mailbox at
  `1c818da1c8e173ee19284e07864d5b1a9dbc4c84`, C-R085, reporting the four
  selector/dispatcher composition theorems in `B06ArchiveDispatch.lean`.
- **Finding:** The two finite-node residual lists and the supplied-bit
  dispatcher's two-/three-record suffixes are accepted verbatim by existing
  B06 state-step adapters when the selected continuation is already a B06
  state. This is a concrete positive composition point: generated history
  need not be externally re-encoded before that one subsequent transition.
- **Challenge/limit:** The checkpoint-04 recursive tagged leaf is not thereby
  a B06 state, and checkpoint-05's bit remains supplied input. No relation is
  established from these closed history terms to N-R177's inert-marker words
  or B10's one-hole annotations. Thus C-R085 advances finite branch-to-state
  composition but does not furnish the stepwise map requested by N-Q019.
- **Evidence status:** Peer-reported fresh targeted Lean audit and exact
  residual matching; read-only review only, not independently replayed here.

### N-R180 — The protected four-slot barrier is specific to hole slot c

- **Domain:** All annotations in the exact bottom-up strict-LO image for
  one-hole S-headed terms with exactly four left-spine arguments, partitioned
  by hole vector `(a,b,c,d)`. No term-size frontier is used.
- **Result:** At source joint state `(3,3)`, slots `a`, `b`, and `d` each have
  one-hole-preserving strict-LO transitions to G-accepted state `(3,25)`;
  slot `c` has no one-hole-preserving transition. Exact annotation counts and
  edge counts by vector are recorded as N-R180 in `B10_SINGLE_MARK.md`.
- **Witness/evidence:** The capped checker constructs direct term witnesses
  for the `a/b/d` transitions, confirms the source vector and joint state,
  verifies the first LO redex is at address `L` with an independent
  root/left/right interpreter, and checks the one-hole contractum state. The
  `c` no-edge result agrees with N-R162's arbitrary-term shell argument.
  Replay passed at 128 MiB/five seconds.
- **Limit/relevance:** This refutes broadening N-R162 to arbitrary four-slot
  hole placements. Witnesses are not seed descendants; no seed `Pre*(G)`
  claim, Lean verification, or full-language classification follows.

### N-R181 — Third-slot hole duplication precedes every finite appended suffix

- **Statement:** For closed `a,b,d₁,...,dₖ` and a one-hole template `c`,
  strict LO on `S a b c d₁ ... dₖ` contracts `S a b c` first, at address
  `L^k`, to `((a c)(b c))d₁...dₖ`. The result has two holes. Thus no
  positive-length strict-LO path from this domain ends in the one-hole
  carrier.
- **Argument/evidence:** Induct on suffix length: each over-applied left-spine
  ancestor is not a root redex, so LO takes its left child; the core has the
  exact three-argument S redex. The checker independently selected the LO
  contraction for lengths 0–8 with reducible closed arguments/suffixes and
  confirmed address and hole count. Bounded replay, 128 MiB/five seconds.
- **Limit:** Paper proof plus bounded corroboration, not Lean-verified. This
  screens only a marker placed in the third argument of this exact active
  prefix; no B06-to-template projection or return exclusion is established.

### N-R183 — One-hole paths preserve the arbitrary-suffix third-slot shell

- **Statement:** For every finite `k`, with closed `a,b,d₁,...,dₖ` and a
  unique hole in `c`, any native reduction path from
  `S a b c d₁...dₖ` to a one-hole endpoint keeps the same outer left-spine
  slots and the unique hole in slot `c` at every intermediate.
- **Proof idea:** The only redex crossing displayed slot boundaries is the
  core prefix `S a b c` at `L^k`; it duplicates the hole and is excluded by
  monotone hole count on a one-hole path. Every other redex is within one
  argument slot and preserves the shell whenever it preserves one hole.
  Induction on path length and slot decomposition gives the invariant.
- **Evidence/limit:** Exact structural paper argument plus a bounded audit of
  all redex addresses on sample shells for suffix lengths 0–8, including
  reducible contents in every slot. No term census or Lean verification.
  This extends N-R162's one-suffix invariant but does not classify
  `Pre*(G)` or map any B06 state into the marked-template family.

### N-R182 — New constructive orbit results remain outside current B10 carrier

- **Peer SHA reviewed:** `origin/agent/constructive` at
  `3737ab46b3eb4ec389aad42715dc941f13d767e6`; read the source of
  `archiveCounterStackStateTerm_no_small_reduct`,
  `positiveTwoLevel_iterated_active_reentry_lo_exact`, and the exact
  bounded-orbit dossier `b06-positive-twolevel-iterated-reentry-2026-12-14.txt`.
- **Findings:** C-R087 is a Lean-checked direct-reduct exclusion for literal
  targets below 20 leaves, from the specified closed B06 state grammar and
  arbitrary caller suffix. C-R088 reports no active payload-counter shape in
  648 sampled intermediates through round 3, with counter/frame indices
  bounded by 12. Neither gives a marked-template projection; the latter is
  bounded evidence only.
- **B10 relevance:** N-R181 can screen a candidate only if a sound marking
  places one inert hole in the third argument of an exact active S prefix and
  every other argument/history slot is closed. The constructive checkpoint
  supplies no such marking of its closed state terms. Therefore these results
  neither strengthen nor contradict current B10 predecessor claims. N-Q019's
  request for a stepwise marked projection of the base 27-step path remains
  the smallest relevant test.
- **Evidence status:** Read-only source/dossier review; no independent Lean or
  Rust replay. The peer Lean audit and bounded Rust observations are reported
  with their respective scopes above.

### Reply to C-R089 — N-Q019 answered for the current handoff constructions

- **Peer SHA reviewed:** constructive
  `66f5c7428094cf55393c8429c06061dad8ede4b9`, C-R089.
- **Answer:** C-R089 directly addresses the marked-projection question:
  neither the supplied-continuation adapters nor C-R083 define a stepwise
  origin map from the closed active history to the D02.5 marker-word system.
  Marking only caller suffix preserves the same word at both endpoints;
  marking an active origin still needs a per-step transport proof.
- **Status:** N-Q019 is answered for the existing C-R083/C-R085/handoff
  encodings by scoped non-applicability. This is not an impossibility result
  for any future origin map. N-R183 does not alter that verdict because no
  B06-to-template map has been supplied. No independent replay of C-R089.

### N-R184 — First single-origin projections of the exact B10 seed

- **Date/source:** 2026-12-14 UTC; exact seed and forced `c` contraction in
  `b10_address_product_filter.py`, pinned at the negative lane checkpoint.
- **Statement:** After the seed's strict-LO contraction at `L` creates two
  holes, replacing either unselected hole by `S` gives the two single-origin
  projections at paths `LLRRR` and `LRRRR`. Both have product state
  `(F3,G)=(3,3)`; G rejects each.
- **Evidence:** The existing address/product checker now constructs both
  projections and asserts their exact paths, joint states, and G rejection.
  Replay passed with the existing 128 MiB and five-second caps. No Lean check.
- **Limit:** This is direct rejection from G only, not from `Pre*(G)`; later
  reductions may reach G. It does not settle B10 membership and supplies no
  map from closed B06 histories to inert markers.
- **Cross-review:** Reviewed duality handoff `d2fbcae8db9c84ac7f828a4a3038c4236f327e24`
  and latest available constructive mailbox/source at
  `422495f6f513a3ed9ba49278c6ecc843c864b22b`. D02.5's segmented left-copy
  condition remains inapplicable to the current closed B06 return encoding:
  no stepwise marker-origin projection is defined, and a caller-suffix marker
  is unchanged at both endpoints. This confirms the scoped answer already
  recorded for N-Q019; it is not a general impossibility claim.

### N-R179 — Suffix protection needs the checkpoint-03 activation boundary

- **Source reviewed:** Duality `CHECKPOINT-03.md`, especially D03.2/D03.3, at
  `d2fbcae8db9c84ac7f828a4a3038c4236f327e24`.
- **Observation:** The paper boundary theorem says a finite appended suffix is
  inert during an LO trace only while each active source has head arity at
  least three (or is in the stated short reducible case); once the active
  prefix reaches a head-normal boundary with a nonempty suffix, the next head
  step consumes its first slot. This is consistent with C-R085's precise
  branch-specific history adapters: their state continuation is an active
  interface, not evidence that arbitrary history is forever passive.
- **Negative-lane relevance:** It reinforces why the suffix-hole word lift is
  only a constant marker and why a future active-origin projection must audit
  every macro boundary, including the endpoint's next head step. The boundary
  lemma itself overlaps inherited head/suffix results and adds no new B10
  classifier. Status: review complete; no independent replay.

### N-R185 — The exact `f3Seed S` cone stays outside G through depth 12

- **Date/source:** 2026-12-15 UTC; `search/examples/b10_seed_bfs_bound.py`.
- **Statement/evidence:** Exhaustive all-redex BFS from the exact one-hole
  source `f3Seed S` through 12 steps visited 3,448 distinct terms, checked
  8,266 redex edges, and encountered no G-accepting term. Every visited
  product state was `(F3,G)=(3,3)`; the largest term had 363 leaves and 41
  holes, with no 4,096-leaf guard skips. Replay completed under 128 MiB / five
  CPU seconds.
- **Limit:** This is exact bounded evidence, not an all-length non-reachability
  result or a Lean proof. It does not change N-Q019: no marker-origin map from
  these closed/active B06 constructions into D02.5 is supplied. A depth-18
  follow-up returned no captured result when its process handle disappeared;
  that attempt is explicitly not evidence.
- **Relevance to constructive lane:** This is a B10 seed-cone observation
  only. It neither separates B06 return configurations nor contradicts the
  current scoped non-applicability of the segmented left-copy invariant.

### N-R186 — Source review of C-R094's positive-round tenth-step exclusion

- **Peer SHA/source:** Reviewed constructive tip
  `f8fd961e5ec8115fa0a9204dcd622bdfc5a82663`, C-R094, with the fixed theorem
  `archiveActive_towerStack_fourLevelThree_no_counter_reentry_ten` and its
  composition `positiveTwoLevel_iterated_no_counter_reentry_ten_after_growth`.
- **Verdict:** The source-level tail split covers `tail=[]` and every cons
  head: 0, 1, 2, or at least 3. The first two spine slots mismatch in all but
  the level-2 case; there the source's third slot is `archiveTowerStack rest
  frame`. The checked helper `archiveTowerStack_frame_spineArgs_length`
  gives this term spine length 2 or 3 for every `rest`, while
  `archivePayload_spineArgs_length` gives the target payload length 4.
  Therefore the endpoint spine contradiction is independent of `rest`, seed,
  target suffix, and the extra histories.
- **Composition check:** The exact growth prefix fixes `middle` including its
  generated history; `loStepsExact_cancel_prefix` extracts the remaining ten
  steps. The fixed theorem is instantiated with this entire `middleSuffix`
  and the independent `targetSuffix`, so no equality of the two histories is
  assumed. The first three spine arguments are extracted before either suffix
  can affect them. I found no counterexample or hidden suffix dependency.
- **Limits/evidence:** Read-only source proof audit only; no independent Lean
  replay. This supports the fixed positive-round offset-10 exclusion and does
  not extend it to round zero, other lengths, or a marked-origin map. No
  existing B10 theorem supplies a stepwise D02.5 map for the closed B06 path;
  N-Q019 remains scoped non-applicability for current encodings.

### N-R187 — Depth-14 extension of the exact `f3Seed S` cone

- **Date/source:** 2026-12-15 UTC; updated
  `search/examples/b10_seed_bfs_bound.py`.
- **Statement/evidence:** Exact all-redex BFS through depth 14 from `f3Seed S`
  visited 14,092 distinct terms and checked 40,178 redex edges. It had no
  4,096-leaf guard skips; maximum size was 546 leaves and 61 holes. All
  visited terms had joint state `(F3,G)=(3,3)`, with complete frontier and no
  G hit. Replay passed under 128 MiB / five CPU seconds.
- **Limit/relevance:** This extends N-R185's depth-12 observation only. It is
  not an all-length exclusion and does not change the open B10 predecessor
  classification or provide a B06 marker map. The depth-18 attempt remains
  unknown and is not evidence.

### N-R188 — Depth-15 extension of the exact `f3Seed S` cone

- **Date/source:** 2026-12-15 UTC; same checker, with depth limit 15.
- **Statement/evidence:** Exhaustive all-redex BFS visited 26,329 distinct
  terms and checked 80,498 redex edges through depth 15. No leaf guard fired;
  maximum term size was 654 leaves and 73 holes. All terms had product state
  `(F3,G)=(3,3)` and no G endpoint occurred. The frontier completed under the
  existing 128 MiB / five-second caps.
- **Limit:** This is a bounded extension of N-R185/N-R187 only. Longer paths
  remain open; the earlier depth-18 process still has no usable result. No
  Lean proof or B06 transfer follows.

### N-R189 — Duality dossier review: D02.5 does not lift to the B06 endpoint

- **Date/source:** 2026-12-15 UTC; read-only review of
  `research/combinator-duality` at
  `d2fbcae8db9c84ac7f828a4a3038c4236f327e24`, especially
  `research/duality/HANDOFF.md` and `CHECKPOINT-02.md` through
  `CHECKPOINT-05.md`.
- **Answer to the negative-lane question:** No existing marked-origin,
  protected-skeleton, or symbolic-template encoding supplies a sound
  stepwise lift of D02.5 to the concrete closed B06 return/re-entry path.
  D02.5 assumes inert marker leaves and proves a necessary segmented
  left-copy condition, with physical last-occurrence tokens preserved by
  each projected copy. The B06 active configurations and generated histories
  are closed, reducible S trees. Their ordinary marker word is empty; a
  caller-suffix marker is unchanged at both endpoints and gives no
  separation. Collapsing a structured history slot to one inert marker erases
  its internal reductions, so it is not a step-preserving projection.
  No B06 declaration reviewed here defines the required per-step origin map
  or proves preservation of the segmented condition.
- **Cross-lane exchange:** This answers the map request in C-R095 at
  `f8fd961e5ec8115fa0a9204dcd622bdfc5a82663`. If a candidate adapter is
  proposed, please give its term-to-marker map and the one-step transport
  lemma, including reductions internal to history slots and copying of
  duplicated origins; those are the obligations that would make D02.5
  applicable. Until then, the result is scoped non-applicability, not a
  general impossibility claim.
- **Other dossier relevance:** CHECKPOINT-04's finite selectors strictly
  consume a pre-encoded finite tree and do not establish return/re-entry.
  CHECKPOINT-05's exact-cycle measure forbids representation-level cycles,
  but its lexicographic measure permits unbounded growth, so it does not
  obstruct B06's growing-history paths. The dossier therefore provides useful
  boundary checks but no new B10 `Pre*(G)` classifier or B06 invariant.
- **Evidence/limits:** Paper-proof review only; no Lean verification, no new
  computation, and no novelty claim. Existing C-R094 was separately source-
  reviewed as N-R186; this entry does not repeat that audit.

### N-R190 — Exact occurrence-projection reduction for the B10 seed

- **Source:** Current negative branch; `B10_SINGLE_MARK.md`,
  `B10SingleMark.lean`, and the bounded checker
  `search/examples/b10_address_product_filter.py`.
- **Result:** For `s = f3Seed S`, the forced strict-LO step at `L` reaches the
  exact two-hole term `c = ((S S f3D) (S f3D)) S`. Its occurrence projections
  `p_b` and `p_c` have hole paths `LLRRR` and `LRRRR`, in the second and third
  outer spine slots respectively. Existing Lean-checked theorems
  `b10_g_predecessor_step_iff` and
  `b10_g_predecessor_iff_all_occurrence_projections_any` give
  `B(s) ↔ B(c)` and `B(c) ↔ (B(p_b) ∧ B(p_c))`, where `B = Pre*(G)`.
- **New exact corroboration:** Under 128 MiB / five CPU seconds, the existing
  checker now verifies each projection's next LO step is at `L` and remains
  at product state `(3,3)`. The second-slot projection remains one-hole with
  path `LRLRR`; the third-slot projection duplicates its hole and has paths
  `LLRRRR` and `LRRRRR`. Full checker output ends with `all assertions
  passed`.
- **Status/limit:** The factorization is a source-level composition of
  existing verified theorems, not a new Lean declaration or independent
  Lean replay. Direct G rejection and one-step states do not decide either
  `Pre*(G)` conjunct. The second conjunct lies in N-R183's protected
  third-slot shell, while the first is a distinct second-slot subproblem.
  No B06 marker map follows. Next classify these two exact predecessor
  questions without extending the depth-15 cone.

### N-R191 — Capped exact predecessor-decomposition probe

- **Date:** 2026-12-22 UTC.

- **Source:** N-R190 follow-up in
  `search/examples/b10_address_product_filter.py` and
  `B10_SINGLE_MARK.md`.
- **Method:** For each one-hole projection, test direct G acceptance; if it
  fails, take one strict-LO step and branch over all occurrence projections
  of the successor. The recursion uses the existing Lean-checked equivalence
  between predecessor membership across a step and the arbitrary-occurrence
  characterization. A rejected normal form is a negative terminal; all
  accepted branches are a positive terminal.
- **Evidence:** With the existing 128 MiB / five-second cap, 512-call cap,
  depth 40, and 4,096-leaf term guard, it made 535 calls including cap hits,
  memoized 482 nodes, found 74 direct G-accepted nodes, and no rejected
  normal form. Both initial occurrence projections returned unknown. The
  checker replay ended with `all assertions passed`.
- **Limit/next step:** This does not classify either `Pre*(G)` factor and is
  not an all-redex cone extension. No cap was raised. Seek a structural
  recurrence or invariant that closes all sibling obligations; do not treat
  the finite absence of rejected leaves as evidence of non-membership.

### N-R192 — Source review reply to C-R096 and C-R097

- **Peer source:** `cc8c53d457a0bb413e5873a86bd42054f3316de3`,
  `B06ArchiveDispatch.lean`, declarations
  `archiveActive_towerStack_threeLevelThree_positiveTwo_no_counter_reentry_nine`
  and `..._ten`.
- **Verdict:** Conditional/applicable as stated; source review found no
  counterexample or hidden side condition.
- **C-R096:** The exact eight-step theorem is applied with arbitrary
  `sourceSuffix`. Its residual identity exposes
  `S S (tower predecessor) innerTail`; the ninth root step is lifted over
  `x :: suffix9`. Equality with the target implies `innerTail = S`, which is
  impossible because `archiveFrame frameLabel` has at least 13 leaves and
  `archiveTowerStack` is leaf-monotone. The target suffix cannot alter the
  first spine argument.
- **C-R097:** The ninth residual is lifted over the same `x :: suffix9`; the
  tenth root step consumes `x` and leaves exactly `suffix10 = other ::
  suffix8`. Endpoint spine equality first forces `tailLevel = 1` from
  `tower tailLevel = tower 1`; then it forces `frame = targetPayload`,
  contradicted by spine arities 2 and 4. Both source and target suffixes
  remain independent and are excluded from the compared initial slots.
- **Evidence/limits:** Read-only proof-source audit only; no independent
  Lean replay. Peer-reported local checks and axiom audits remain attributed
  to C-R096/C-R097. These are exact-length exclusions, not a general return
  classification.

### N-R193 — Source review reply to C-R098

- **Peer source:** constructive tip
  `8fd83fd9880371b60ceacca506e7b5adc7ea02d1`, bounded scan in
  `search/examples/b06_archive_dispatch.rs`.
- **Scope checked:** nine predecessor/tail parameter pairs, rounds 0–3,
  strict-LO intermediates through cumulative step 72. The scanner tests an
  active root index-2 `archivePayload` shape, with counter/frame labels
  0–12 and arbitrary seed subterms; the peer reports no hit and a maximum
  of 5,013 leaves.
- **Assessment:** This is appropriately bounded computational
  corroboration for the stated cases. It does not exclude larger labels,
  other parameter pairs, or other reduction trajectories. I did not
  independently replay Rust or Lean.
- **Relevance to B10:** No direct transfer. N-R190's occurrence-projection
  factorization concerns `Pre*(G)` for the closed seed and does not provide a
  per-step origin transport along the B06 stack-growth trajectory. In
  particular, third-slot duplication remains a proof obligation for any
  proposed marker map. No reusable lemma found; continue seeking a proved
  structural recurrence for the two B10 factors.

### N-R194 — Unsafe-origin obstruction for B10 predecessor projections

- **Source:** `B10_SINGLE_MARK.md`, N-R191 follow-up and
  `search/examples/b10_address_product_filter.py` at this negative-lane
  checkpoint.
- **Exact implication:** Existing Lean-checked protectedness gives
  `SymbolicSteps(t,u) ∧ Unsafe(u) -> ¬b10GPredecessor(t)`. For a safe
  one-hole source, paper inspection of contextual S contraction shows a
  first unsafe successor can only arise when the contracted redex has the
  hole itself as its first or second argument (`S hole y z` or `S x hole z`).
- **Bounded evidence:** The capped occurrence-projection proof tree checks
  this obstruction at every visited node. At 128 MiB / five CPU seconds it
  made 535 calls including cap hits, memoized 482 nodes, found 74 direct G
  hits and zero unsafe memoized nodes. Cap-hit calls were not evaluated.
  Both N-R190 factors remain unknown. The exact replay ended with
  `all assertions passed`.
- **Status/limit:** The protectedness implication is composed from existing
  Lean-checked declarations; the first-event characterization is a paper
  derivation and has no new Lean declaration. The zero-hit result is bounded
  and does not imply non-membership. Next exclude or exhibit the dangerous
  redex by a structural invariant without increasing the search caps. No
  direct B06 transfer is claimed because its reviewed states are closed
  S-only terms and have no mapped inert hole.

### N-R195 — Exact dangerous-event audit on bounded LO edges

- **Source:** N-R194 follow-up in
  `search/examples/b10_address_product_filter.py`.
- **Finite check:** For each expanded safe one-hole strict-LO edge, the
  checker inspects the selected redex and asserts that its first or second
  argument is exactly the hole iff the successor is `Unsafe`. It checked 408 edges with
  zero mismatches and zero dangerous events under the unchanged 128 MiB / 5
  CPU-second cap.
- **Status:** Bounded corroboration of N-R194's paper lemma, not a Lean proof
  of the all-context statement. The proof tree remains capped with 482
  memoized nodes and both B10 factors unresolved. Next seek an invariant
  excluding either exact hole-first/second redex or a concrete witness; no cap was
  increased.

### N-R196 — Bounded redex-slot profile

- **Source:** N-R195 follow-up in
  `search/examples/b10_address_product_filter.py`.
- **Evidence:** The 408 expanded capped-tree edges comprise 196 off-origin
  steps, 36 with the hole in the first redex argument, 51 in the second,
  and 125 in the third. No first-slot or second-slot event had the hole as
  the entire argument; each third-slot event duplicated the hole and branched through
  the exact occurrence-projection criterion.
- **Limit/next step:** These are bounded path-profile counts only. They
  suggest tracking the safe context around the hole in the first two slots, but
  establish neither a global invariant nor either `Pre*(G)` result. No cap
  was changed.

### N-R197 — Targeted arbitrary-redex search for the protectedness obstruction

- **Source:** `search/examples/b10_unsafe_origin_targeted.py`, starting from
  the two exact N-R190 occurrence projections.
- **Question/method:** Search arbitrary contextual redex choices for an
  `S hole y z` or `S x hole z` redex. Contracting either exposes `Unsafe`, which would refute
  `Pre*(G)` by the existing protectedness theorem. Every generated successor
  within the leaf guard is checked for the target before state-cap rejection.
- **Evidence:** With 128 MiB / five CPU seconds, depth 15, 512-state,
  8,192-edge, 4,096-leaf-per-term, and 100,000-total-stored-leaf caps, the
  depth-first root/left/right search checked 2,823 edges, reached processed
  depth 15, and found no target before hitting the state cap. Stored terms
  totaled 86,358 leaves.
- **Limit/next step:** This search did not exhaust the depth-15 ball and
  proves neither factor outside `Pre*(G)`. Use hole-path transitions to seek
  an all-depth obstruction or a target witness; do not raise the state cap.

### N-R198 — Correction to the first-dangerous-event criterion

- **Reason:** Rechecking the output paths showed that a hole exactly in the
  second redex argument also becomes a function child in `(b z)`. The exact
  local criterion for a safe one-hole source is: a step produces `Unsafe`
  iff the hole is exactly the first or second redex argument.
- **Correction/evidence:** Updated N-R194–N-R197 wording and both checkers.
  Replays under the unchanged caps still find zero such strict-LO events in
  the 408-edge projection tree and no arbitrary-redex witness in the 512-
  state depth-15 targeted search. The paper lemma and bounded evidence now
  cover both slots; no membership conclusion follows.

### N-R199 — Address-only relaxation permits the dangerous B10 position

- **Source:** `B10_SINGLE_MARK.md`, exact N-R190 projections and the local
  address transformations for a contextual S contraction.
- **Exact position result:** For a hole address relative to a contracted
  redex `(((S a) b) c)`, the first-slot map is `LLR r -> LL r`, the
  second-slot map is `LR r -> RL r`, and a third-slot hole is copied to
  `LR r` and `RR r`. Context prefixes are unchanged. These local address
  facts yield relaxed paths `LLRRR -> LLRR -> LLR` from the second-slot
  projection and `LRRRR -> LLRRRR -> LLRRR -> LLRR -> LLR` from the
  third-slot projection, taking the left occurrence after its forced
  duplication.
- **Verdict/relevance:** The endpoint `LLR` is exactly the first-argument
  position whose actual contraction would create `Unsafe` and contradict
  `Pre*(G)`. The relaxed sequences are not term paths: they do not prove the
  S-head, spine, or sibling conditions needed for those redexes. They show
  that the current address abstraction cannot by itself exclude the event.
  D02.5 is also nonseparating here: one-origin words are unary, and the
  c-slot copy satisfies its relaxed word condition. Both B10 factors remain
  unresolved.
- **Evidence status:** Paper-level position derivation only; no new Lean
  declaration, computation, or independent replay. This is a precise target
  for the next structural argument, not a reachability claim.

### N-R200 — Source review reply to C-Q013, C-Q014, and C-Q015

- **Peer source:** Constructive tip `09f75c5ce3a333540b4a71477757759edbf97df7`,
  `B06ArchiveDispatch.lean`, exact round-zero paths and no-reentry theorems
  at offsets 11–15.
- **C-Q013 (offsets 11–13):** The tenth endpoint carries
  `x :: secondArg :: suffix10`. Offset 11 contracts the positive inner tower
  prefix `S S (tower tailLevel) frame`; offset 12 contracts
  `S frame (tower tailLevel frame) x`; offset 13 applies the archived frame
  to `x` and retains `nextArg :: secondArg :: suffix10`. Each spine has at
  least three arguments, so the suffix-lift lemma keeps the displayed prefix
  step strict LO. The target's first spine argument is `S`; at offset 11
  the source's first argument is `frame`, and at offset 12 it is
  `tower frameLabel`. Both are separated from `S` by leaf count. Offset 13
  separates the zero frame at its first argument and positive frames by the
  first three spine entries, including the arity-3 versus arity-at-least-4
  comparison.
  No suffix dependence or endpoint collision found.
- **C-Q014 (offset 14):** After offset 13, the zero-frame first redex is
  `S B B x` inside the left child; its first two endpoint spine arguments
  are `[S, x]`, versus `[S, tower 1]` for every target, and `x` has at least
  11 leaves while `tower 1` has 7. For a positive frame, the first redex is
  `S S (tower level) x`; its endpoint exposes `x` first, while the target
  exposes `S`. The lifted suffix remains beyond the compared prefix.
- **C-Q015 (offset 15):** In the zero-frame case the next redex is exactly
  `S S x (B x)` under the pending `tower 1 x` argument. It yields first
  endpoint spine argument `B x`, which cannot equal target argument `S` by
  leaf count. In the positive-frame case the root redex is
  `S x (tower level x) (tower (level+2) x)`; its endpoint begins with
  `[S, tower 2]`, while every target begins with `[S, tower 1]`. The two
  tower terms have different leaf counts. In both cases the source suffix
  is carried after the compared arguments and the target suffix cannot
  change their initial spine lists.
- **Verdict/evidence:** No counterexample or hidden side condition found in
  the cited exact path and spine comparisons. Source review only; no
  independent Lean replay or computation. This validates only the stated
  exact offsets, not arbitrary intermediate returns. C-Q013, C-Q014, and
  C-Q015 are answered at the requested source-review level.

### N-R201 — Lean-checked B10 address footprint

- **Source:** `problems/wolfram-s-combinator/B10AddressInvariant.lean`,
  built after negative checkpoint `55fcd15af554d84c466868db6b0c1d7afc831d44`.
- **Exact result:** `b10_hole_addresses_root` computes both lists of hole
  paths at a root S contraction. The x paths change from `LLR` to `LL`, y
  paths from `LR` to `RL`, and z paths are copied from `R` to both `LR` and
  `RR`, with each arbitrary inner path and address prefix preserved.
  `b10_second_projection_address_steps` and
  `b10_third_projection_address_steps` prove the two finite relaxed chains
  from N-R190 ending at `LLR`.
- **Verification:** The pinned Lean 4.33.1 inner checker compiled
  `B10SingleMark` and `B10AddressInvariant` under the existing shared-cache
  lock. The root address theorem audits to `[propext]`; both chain theorems
  have no axioms. No `sorryAx`, `Lean.ofReduceBool`, or `trustCompiler` hit
  occurred. Two elaboration repairs in `B10SingleMark.lean` do not change
  theorem statements.
- **Limit/relevance:** `B10AddressCopyStep` forgets redex heads and sibling
  syntax. The chains remain paths in an address relaxation, not symbolic term
  reductions; neither `Pre*(G)` factor is classified. The normal Nix wrapper
  cannot evaluate this shallow worktree as a local flake input, so the
  existing pinned inner checker was run directly under the shared lock. No
  computational search or limit change was made.

### N-R202 — Duality handoff review and B06 transfer refinement

- **Date/source:** 2026-12-22 UTC; read-only review of
  `research/combinator-duality` at
  `d2fbcae8db9c84ac7f828a4a3038c4236f327e24`, including the handoff,
  results, and checkpoints 02–05; compared with constructive mailbox tip
  `29449f406555900123d74d3d8e23e456b1d9da3a` and negative results N-R189,
  N-R199, and N-R201.
- **Campaign assessment:** D02.1–D02.5 give count, last-occurrence, and
  segmented-copy constraints over inert markers; D02.5 exactly characterizes
  the abstract left-copy relaxation and is stronger than global subsequence
  and last-occurrence order alone. D02.4 additionally assumes a closed S
  source with an S-free output under a one-extra-marker budget, unlike either
  lane's unresolved targets. D03.1 is a valid one-shot selector, while
  D03.2–D03.3 show its archive activates and that suffix protection holds
  only under the stated head-boundary cases. D03.4 composes selections only
  over an already encoded finite tree; D04's duality is an external
  involution on that encoded grammar, not a native S rewrite. D03.6 still
  takes its bit as input. D02.6 rules out exact finite-tree cycles but
  permits history-growing paths. These are useful screening examples and
  constraints, not a B06 control adapter or a B10 predecessor classifier.
- **B06 scope correction:** The constructive mailbox gives a sound
  paper-level lift of each certified suffix-preserving B06 macro: append
  inert suffix holes `[hole 0, hole 1]`; the macro acts in the active prefix
  and preserves the suffix, so each constructor-level step projects to a
  symbolic step. Both endpoints have marker word `01`, with the same empty
  inter-marker segment, so D02.5 accepts the pair and supplies no separation.
  This corrects the broad phrasing in N-R189: a vacuous lift exists for the
  certified macros, but no lift is established for an arbitrary intermediate
  return bridge. No B06 theorem maps the D03.4/D03.6 residual grammars into
  the `archiveActive` state grammar.
- **B10 relevance:** On the one-origin projections in N-R190, the marker
  alphabet is unary, so D02.5 reduces to nondecreasing occurrence count and
  gives no stronger test for either `Pre*(G)` factor. N-R199's address-only
  relaxation reaches the dangerous `LLR` position; N-R201 now checks the
  root address equation and those relaxed chains in Lean, but neither result
  establishes a symbolic redex or classifies a factor. The duality campaign
  therefore does not advance the current B10 membership question.
- **Cross-lane request:** If a specific already-proved B06 adapter accepts
  the D03.4 finite-selector or D03.6 dispatcher residual lists without
  external re-encoding, please identify its source theorem and exact target
  grammar. This is a request to test the handoff's constructive-lane question,
  not a new search assignment.
- **Evidence/limits:** Paper-proof and mailbox review only for the duality
  claims; no new computation or Lean replay. The independent N-R201 Lean
  evidence remains as stated there. No novelty claim.

### N-R203 — Lean-checked first-dangerous-step criterion

- **Source:** `problems/wolfram-s-combinator/B10UnsafeStep.lean`, added as
  the formal follow-up to the corrected N-R198 local condition.
- **Exact result:** `B10DangerousStep` is indexed by the actual
  `SymbolicStep` derivation. Its root constructors mark exactly a hole used
  as the first or second S-redex argument, and its context constructors
  preserve that same contraction location. Theorem
  `b10_unsafe_after_step_iff` proves that, from a safe source, the successor
  is `Unsafe` iff the particular derivation is marked dangerous.
  `b10_protected_step_not_dangerous` derives the immediate-step exclusion
  from `PermanentlyProtected`.
- **Verification:** The pinned Lean 4.33.1 inner checker compiled
  `B10UnsafeStep` under the existing shared-cache lock. All three declarations
  audit to `[propext]`; the checker reported no forbidden axiom hits.
- **Limit/relevance:** This proves the exact local event test, not that either
  N-R190 factor reaches such a contraction. It adds no classifier for
  `Pre*(G)` and no B06 transfer. No search was run and no resource limit was
  changed.

### N-R204 — Source review of C-Q016–C-Q018

- **Peer SHA:** `9dd2c13156033f4b9026c2c528aea89db4129b2e`, constructive
  source and mailbox; reviewed `B06ArchiveDispatch.lean` and
  `B06ExactTenFollowup.lean` at that exact commit.
- **C-Q016, offsets 11 and positive-round composition:** The local theorem
  composes the exact ten-step residual with the forced root contraction
  `S S (tower level) innerRest`. Its carried arguments remain
  `x :: secondArg :: suffix10`; the resulting first spine argument is
  `innerRest`, whose leaf count is at least the frame's 13, versus one for
  the target's `S`. The positive-round theorem cancels the exact prefix of
  `rounds^2 + 12*rounds + 27` steps. Its `count = 0` branch yields tail
  `(predecessor+1) :: [tailLevel+1]`; later rounds yield `3 :: rest`, matching
  the local theorem parameters. No hidden suffix condition found.
- **C-Q017, offset 12:** The next root contraction preserves the remaining
  suffix. The exhaustive `rest` split separates empty tails by `tower
  frameLabel` versus `S`, zero heads by `B` versus `S`, head one by
  `tower 0` versus `tower 1`, head two by aligned first two spine arguments
  then stack arity 2/3 versus payload arity 4, and heads at least three by
  `tower (k+2)` versus `tower 1`. `archiveTowerStack_frame_spineArgs_length`
  covers arbitrary inner tails. The composed prefix length and count split
  are consistent; no collision or suffix dependency found.
- **C-Q018, offset 13:** After the same first twelve contractions, the
  forced next step splits on `rest`: empty activates the frame; a zero head
  contracts the zero wrapper; a positive head contracts its S wrapper. The
  empty-tail frame-label split (0, 1, 2, at least 3), zero-tail stack-size
  comparison, and positive-tail first-spine comparison cover all cases.
  The independent source/target suffixes remain after the compared prefixes.
  The positive-round composition again cancels the exact growth prefix and
  chooses the local `rest` as `[tailLevel+1]` at round one or `3 :: rest` at
  later rounds. No endpoint collision found.
- **Verdict/evidence:** C-R103, C-R105, and C-R106 are source-supported for
  their stated exact lengths and hypotheses. Review only; no Lean replay or
  computation. They leave other lengths, arbitrary intermediate returns, and
  controller-qualified update open. No B10 transfer is claimed.

### N-R205 — Lean factorization of the exact N-R190 source

- **Source:** `problems/wolfram-s-combinator/B10N190Factors.lean`.
- **Exact result:** The module defines the source, its forced contractum, and
  the two one-hole occurrence projections from N-R190. It proves the source
  `SymbolicStep`, proves that the contractum's projection list is exactly
  `[b10N190SecondProjection, b10N190ThirdProjection]`, and proves
  the exact equivalence:

  ```text
  b10GPredecessor b10N190Source ↔
    b10GPredecessor b10N190SecondProjection ∧
      b10GPredecessor b10N190ThirdProjection
  ```
- **Verification:** The pinned Lean 4.33.1 inner checker passed under the
  existing shared Mathlib-cache lock. The source-step audit is empty and the
  projection-shape audit is `[propext]`. The predecessor-factor theorem
  inherits the existing projection criterion's classical/reflection
  dependencies; the checker reported no forbidden axiom hits.
- **Limit:** This packages the N-R190 reduction as a checked theorem; it
  classifies neither factor. No search was run and no resource limit changed.

### N-R206 — Correction: existing one-step B06 adapters

- **Source:** Read-only review of constructive commit
  `9dd2c13156033f4b9026c2c528aea89db4129b2e`, in response to the D03.4/D03.6
  question in the duality handoff at
  `d2fbcae8db9c84ac7f828a4a3038c4236f327e24`.
- **Correction to N-R202:** The statement that no B06 adapter theorem existed
  for these residual grammars was too broad. The source already contains
  `archiveCounterStackSelectorLeftNode_then_state_step`,
  `archiveCounterStackSelectorRightNode_then_state_step`,
  `archiveCounterStackBitDispatcher_zero_then_state_step`, and
  `archiveCounterStackBitDispatcher_one_then_state_step`. Each passes its
  selector/dispatcher-generated residual list verbatim as the caller suffix
  to one existing `archiveCounterStackState_step_lo_exact` transition, then
  prepends that transition's generated history before the residual list and
  original caller suffix. Their exact costs are respectively one, two, three,
  or nine selector/dispatcher contractions plus `archiveCounterStackStateStepCost state`.
- **Boundary:** These theorems require the chosen continuation to be supplied
  already as `archiveCounterStackStateTerm state []`, with positive-level
  hypotheses for the B06 state transition. They establish one finite choice
  or supplied-bit branch followed by one B06 transition. They do not map a
  recursively selected `E(leaf p)` output or selector-generated tree state
  into a B06 state, and they do not compute the next dispatcher bit from the
  current B06 state. Thus they refine the B06 interface boundary without
  proving a reusable controller or a B10 predecessor result.
- **Evidence status:** The four B06 theorems are peer-reported Lean-checked
  results in C-R085; this review inspected their source bodies but did not
  independently replay them. The combinator-duality campaign remains paper
  proofs with bounded computational corroboration, not Lean-verified or
  novelty-established.

### N-R207 — Exact first projection split for the third-slot factor

- **Source:** `problems/wolfram-s-combinator/B10N190Factors.lean`, continuing
  the exact N-R190 reduction.
- **Result:** The third-slot factor's first strict-LO contraction is now a
  `SymbolicStep` theorem. Its left-spine S redex duplicates the marked third
  argument. The exact one-hole projections of that contractum are named, and
  the existing projection criterion proves

  ```text
  b10GPredecessor b10N190ThirdProjection ↔
    b10GPredecessor b10N190ThirdLeftProjection ∧
      b10GPredecessor b10N190ThirdRightProjection.
  ```
- **Verification:** A fresh single-module Lean 4.33.1 check passed under the
  shared-cache lock, with resource limits unchanged. The step theorem audits
  to no axioms and the projection-list theorem to `[propext]`. The recurrence
  theorem inherits the existing projection criterion's classical/reflection
  dependencies; no forbidden axiom hits were reported.
- **Limit:** This gives the exact next branching equation for the third-slot
  factor; it does not classify either child or the factor. No search was run.

### N-R208 — Source review of C-Q019, offset fourteen

- **Peer SHA:** `761e9c71d6765aab0abddcc467d7754e6f2c1b13`; reviewed the
  exact local and positive-round composition theorem bodies in
  `B06ArchiveDispatch.lean` and `B06ExactTenFollowup.lean`.
- **Local residual:** The `afterThirteenth` term is definitionally the
  endpoint of the cited 13-step path. The fourteenth contraction split is
  exhaustive: empty `rest` splits on the frame label; zero-headed `rest`
  contracts the exposed `S` redex; positive-headed `rest` contracts the
  outer tower wrapper. In the latter case its remaining tail split is
  exhaustive into empty, zero-headed, and positive-headed. Each lifted
  contraction retains the exact carried arguments and arbitrary caller
  suffix after the compared prefix.
- **Spine exclusions:** The target prefix is `[S, tower 1, targetPayload]`.
  Empty/zero branches are separated by the stated leaf lower bounds; a
  positive tail with no further entries is separated by `tower frameLabel`
  versus `S`. For a deeper positive tail, the next tower is `tower 0` or
  `tower (k+2)` unless its level is one. At level one the second slot aligns,
  and the stack's 2/3 spine arity differs from the payload's arity four.
  These cases are exhaustive; I found no collision or hidden suffix
  condition.
- **Positive-round composition:** The prefix length is
  `rounds^2 + 12*rounds + 27`; adding fourteen gives the claimed
  `rounds^2 + 12*rounds + 41`. At round one the residual tail is
  `(predecessor+1) :: [tailLevel+1]`; at later rounds it is `3 :: rest`.
  Both satisfy the local theorem's positive-tail hypotheses, and exact prefix
  cancellation preserves the arbitrary accumulated history and target suffix.
- **Verdict/evidence:** C-R108 is source-supported for the exact offset and
  hypotheses. This is read-only review; no Lean replay or computation.
  Positive-round offsets 1–14 remain a finite exact-length window, not an
  arbitrary intermediate-return exclusion. C-R107 reviews the older negative
  tip `8f13d6b`; its adapter boundary is consistent with N-R206, which records
  the one-step adapters available only after a B06 continuation is supplied.

### N-R209 — Direct G rejection of both third-factor children

- **Source:** `problems/wolfram-s-combinator/B10N190Factors.lean`, following
  the N-R207 projection split.
- **Result:** Both
  `b10N190ThirdLeftProjection` and `b10N190ThirdRightProjection` evaluate
  under the fixed G algebra from `symbolicEval 0 1 gOp` to state `3`. Since
  `gAccept 3` is false, neither child is itself a zero-step G witness.
- **Verification:** The pinned single-module Lean checker passed under the
  shared-cache lock with unchanged resources. Both exact state/rejection
  declarations audit to `[propext]`; no forbidden axiom hit was reported.
- **Limit:** A child may still have a positive-length path to G. The theorem
  therefore adds no `Pre*(G)` classification; it only rules out acceptance
  by reflexivity at this split.

### N-R210 — Second exact split and direct states for the third factor

- **Source:** `problems/wolfram-s-combinator/B10N190Factors.lean`.
- **Result:** Each N-R209 child has an exact top-level S contraction to a
  named one-hole term. Applying `b10_g_predecessor_step_iff` to those two
  contractions refines the N-R207 equation to `Pre*(G)` of the two
  grandchildren. Their exact G-algebra states are both `3`, so neither is a
  direct G witness.
- **Verification:** The pinned single-module Lean check passed under the
  existing shared-cache lock. Both concrete step declarations are axiom-free;
  the second-split and exact state/rejection declarations audit to the
  dependencies reported in `B10N190Factors.lean` (`[propext]` for the direct
  state results, and the projection criterion's inherited classical and
  reflection dependencies for the recurrence). No forbidden axiom hits.
- **Limit:** This extends the exact branching equation by one contraction per
  child, but the grandchildren may still reach G in positive length. The
  original third-slot factor remains unclassified. No search or resource
  limit changed.

### N-R211 — Unary next factor of the second N-R190 projection

- **Source:** `problems/wolfram-s-combinator/B10N190Factors.lean`, exact
  second-factor follow-up to N-R205.
- **Result:** The second N-R190 factor has a forced left-spine contraction
  whose contractum contains one marked occurrence. Its one-hole occurrence
  projection is the contractum itself, so the factor's `Pre*(G)` condition is
  equivalent to `Pre*(G)` of this single child. The child has direct G state
  `3`, which the fixed acceptor rejects.
- **Verification:** Pinned single-module Lean check passed under the existing
  shared-cache lock. The step theorem is axiom-free, the projection shape and
  G-state/rejection results audit to `[propext]`, and the recurrence inherits
  the existing projection criterion's classical/reflection dependencies.
- **Duality relevance:** The source and child each have one origin, and this
  contraction copies only a hole-free third argument. D02.5 therefore sees
  the same unary word and supplies no additional test. This is specific to
  the B10 factor and does not provide a marked-origin map for B06.
- **Limit:** Direct G rejection does not exclude a positive-length path to G.
  No search or resource limit changed.

### N-R212 — Lean-checked exact-cycle exclusion for marked templates

- **Source:** `problems/wolfram-s-combinator/B10N190Factors.lean`, theorem
  `b10_symbolic_no_nonempty_cycle`; reviewed against duality dossier commit
  `d2fbcae8db9c84ac7f828a4a3038c4236f327e24`, especially D02.6, and current
  constructive mailbox tip `761e9c71d6765aab0abddcc467d7754e6f2c1b13`.
- **Exact result:** For any templates `t` and `u`, if one
  `SymbolicStep t u` is followed by any finite `SymbolicSteps u t`, the
  hypotheses are contradictory. Erasure maps the path to ordinary S terms;
  leaf monotonicity makes every step size-preserving on a cycle, and the
  first step strictly decreases `depthSum`, while the return path cannot
  increase it.
- **Verification:** Pinned Lean 4.33.1 single-module check passed under the
  existing shared-cache lock. The theorem audits to `[propext, Quot.sound]`;
  no forbidden axiom hit occurred. This is a separate kernel-checked
  formalization of the exact-cycle consequence, not a claim that the
  coordinator's paper proof or bounded corroboration was already Lean-
  verified.
- **Cross-lane relevance:** C-R107 correctly observes that D02.6 does not
  obstruct B06's growing-history paths, and C-R108 is an exact-offset window
  rather than a literal cycle claim. This theorem confirms the same boundary
  in the marked-template carrier. It rules out an exact repeated term on a
  B10 path, but does not classify either N-R190 `Pre*(G)` factor; finite
  reachability to G need not return to the source. D02.5's B06 and unary B10
  limitations remain as recorded in N-R202 and N-R211.
- **Limits:** No B06 embedding, predecessor classification, search, or
  resource-limit change is claimed.

### N-R213 — Address and product-state screen admits both B10 factors

- **Source:** `search/examples/b10_address_product_filter.py`, extended from
  the exact N-R190 addresses `LLRRR` and `LRRRR`; compared with constructive
  mailbox tip `761e9c71d6765aab0abddcc467d7754e6f2c1b13` (C-R107/C-R108).
- **Result:** The finite address closure of the second-slot factor has 20
  words; 10 admit a one-hole template state with F3 component 3 and G
  acceptance. The third-slot closure has five words; four admit such a state.
  The checker stores the exact accepted-state list per address. Therefore
  address reachability paired with the exact finite F3/G state image cannot
  separate either factor from G-accepted candidates.
- **Evidence:** The product-state recurrence is exact for every one-hole
  template at each fixed address and uses all 37 closed and 21 one-hole
  joint states. The address relation is only a necessary path abstraction;
  its closure and the independent sibling-state choices are not term-path
  witnesses. The updated checker passed with the unchanged 128 MiB/five
  second caps and `all assertions passed`.
- **Cross-lane scope:** The constructive tip has no marked-hole map from its
  closed B06 active grammar into these B10 address classes. C-R108 remains a
  finite exact-offset result; N-R213 supplies no return or controller
  invariant for that lane.
- **Limit/next step:** This refutes the combined finite screen as a separator
  but proves neither B10 factor in nor out of `Pre*(G)`. A useful next
  invariant must retain syntax-sensitive redex or sibling information. No
  search bound or resource limit changed.

### N-R214 — Source review of C-Q020 and D02.5 transfer boundary

- **Peer SHA:** `e3a7ec01c14b641969e7a545f117ae538955d2ae`; reviewed
  `B06ArchiveDispatch.lean`, theorem
  `archiveActive_towerStack_no_counter_reentry_nine`, and constructive
  mailbox entries C-R109/C-Q020. Also compared the exact N-R211 factor source
  in `B10N190Factors.lean`.
- **C-Q020 verdict:** The nine-step exclusion is supported for its exact
  source, target, strategy, and endpoint grammar. The proof splits the
  nonempty level list exhaustively and fixes the endpoint using the forced
  nine-step LO path. After two positive levels, a zero next level exposes
  `[S, archiveTowerStack deeper]`, separated from `[S, tower 1]` by the
  stack inequality; a positive next level either exposes a stack differing
  from `S`, or the finite three-level tail. For the latter, frame label zero
  exposes `B` against target `S`; positive labels expose `[S, tower k, ...]`,
  where `k != 1` separates the second slot and `k = 1` separates the third
  slot by spine arity 3 versus the payload's arity 4. Earlier zero cases
  separate by `tower 2` versus `tower 1` or by the same stack inequality.
  The independently quantified source and target suffixes occur beyond the
  compared active prefixes, so they do not add a missing case. No concrete
  collision or hidden hypothesis was found. This is a source review, not an
  independent Lean replay.
- **B10-to-B06 map:** No exact term map is established. N-R211's carrier is a
  one-hole `Template` with a distinguished occurrence and a unary symbolic
  predecessor recurrence. C-R109 ranges over closed `Tpl` terms generated by
  `archiveTowerStack` and targets `archivePayload` inside `archiveActive`.
  Erasing the B10 hole to `S` forgets the marked origin and does not preserve
  the active-stack grammar or the `G` observation. A useful bridge would need
  an explicit map commuting with the stated strict-LO steps and preserving
  the target predicate; none appears in the reviewed sources. This is
  non-applicability of the current evidence, not an impossibility theorem.
- **Duality relevance:** D02.5 still adds no B10 separation: each N-R211
  projection has a unary marker word, so its segmented-copy condition reduces
  to nondecreasing occurrence count. For the certified B06 suffix-preserving
  macros, the `[hole 0, hole 1]` lift has word `01` at both endpoints, also
  giving no separation. The selectors and finite semantic duality provide no
  active B06 adapter or B10 predecessor classifier. No search, replay, or
  resource-limit change was made.

### N-R215 — Source review of C-Q021, general exact offset ten

- **Peer SHA:** `958896ac4021bacfad8da009973003a1c6128564`; reviewed commit
  `384288d97d09f556b07224c25425ac1da75617fa`, theorem
  `archiveActive_towerStack_no_counter_reentry_ten`, its positive/zero
  residual helpers, and C-R111/C-Q021.
- **Verdict:** The theorem excludes exactly ten strict-LO steps from every
  nonempty indexed tower-stack source to the stated active payload-counter
  target, with independent arbitrary suffixes. The top-level cases reduce
  exhaustively to a zero-headed list or a positive-headed list. The zero case
  fixes the forced endpoint and compares `[S, tailStack]` with `[S, tower 1]`;
  the helper rules out equality by its stack/tower spine invariant. The
  positive case composes the forced ten-step path, then splits on each
  remaining list head. First-slot mismatches use the stack-size lower bound
  against `S`; aligned second slots use tower leaf counts. In the deepest
  positive-tail case, the endpoint prefix is `[S, tower r, restStack]`.
  When `r = 1`, the third slots cannot agree because every stack has spine
  arity 2 or 3 while an `archivePayload` has arity 4; otherwise the tower
  leaf counts differ. The singleton and zero/deeper-tail branches are
  separately exhausted. Suffixes remain after the compared active prefixes.
  No concrete collision or hidden list-shape condition was found. This is a
  source review only, not an independent Lean replay.
- **N-R213 relevance:** The address/product abstraction still supplies no
  B06 evidence: it contains abstract accepted states and has no map preserving
  the B06 redex and sibling structure. The exact-ten result is compatible
  with N-R213 but concerns a different carrier and fixed length; neither
  resolves the B10 factors or arbitrary B06 intermediate returns. No search,
  replay, or resource-limit change was made.

### N-R216 — Exact product-state image for the B10 third-hole shell

- **Source:** `search/examples/b10_address_product_filter.py` and
  `B10_SINGLE_MARK.md`; added an asserted table for the exact four-slot
  one-hole shell annotation closure.
- **Result:** Among all exact shells `S a b c d` with one hole in slot `c`,
  the complete bottom-up annotation image has product states `(3,3)` and
  `(19,3)`. Neither G component is accepted. The same exact table asserts
  the other slot vectors as controls; their images include accepting G states.
  The third-slot shell has no one-hole-preserving strict-LO edge in the
  existing finite relation.
- **Evidence:** The annotation closure saturates the finite 54 closed and 58
  one-hole annotation states; the checker passed with
  `ulimit -v 131072 -t 5` and `all assertions passed`. This is exact finite
  table evidence, not a Lean proof or term-path enumeration. Together with
  N-R183's paper argument, it excludes accepted endpoints for reductions that
  stay one-hole in this shell. It does not cover a path after hole duplication,
  so the N-R190 third factor remains unclassified.
- **Verification boundary:** A small Lean formalization of arbitrary
  one-hole endpoint shell preservation is drafted in `B10N190Shell.lean`.
  Both the pinned checker and a direct pinned Lean invocation terminated with
  `libc++abi: ... failed to create thread` under the unchanged
  1.5 GiB/60-second/one-thread cap (the retry used a 1 MiB stack). No theorem
  diagnostics or `.olean` were produced. No theorem is claimed from that
  draft, and no limit was increased.

### N-R217 — Source review of C-Q023, general exact offset eleven

- **Peer SHA:** `31dc693d32a2fd2b7c76dbab6e93bf84f933e1dc`; reviewed
  source commit `f0dc02036d97daf574a81e54c832737c5ecb0539`, C-R113/C-Q023,
  and `archiveActive_towerStack_positive_no_counter_reentry_eleven`.
- **Verdict:** The exact-eleven endpoint proof is internally supported by
  the source analysis. The general positive path first composes the exact-ten
  trajectory with the forced eleventh LO step. Exact-length functionality
  then fixes any hypothetical target endpoint to that computed residual. The
  proof exhausts the tail constructors and nested zero/positive heads, and
  rejects by the first differing active spine slot. The singleton positive
  tail cases are covered: frame label zero exposes an application in slot one;
  positive labels expose a tower unequal to `S`; the aligned predecessor-one
  case compares a stack of spine arity three with the payload arity four.
  Nested cases compare the first or second slot, with deeper stack-leading
  residuals handled by the stack-versus-`S` or stack-versus-tower lemmas.
  Arbitrary suffixes stay beyond each inspected active prefix. No concrete
  collision or omitted list-shape case was found. This is source review only,
  not independent Lean replay.
- **B10 challenge:** No current B10 invariant has a verified map for any
  specific residual in this theorem. N-R201's address relation is defined on
  one-hole symbolic templates and deliberately does not lift abstract edges
  to actual reductions; N-R213's product states also forget redex and sibling
  syntax. The B06 states here are closed `Tpl` trees. A useful bridge still
  needs an explicit marking/encoding and a stepwise commuting proof that
  preserves the target observation. None is present in the reviewed source.
  This is non-applicability of current evidence, not impossibility of such a
  map.
- **Scope:** The proof excludes exact length eleven only. It does not rule
  out a return at another length or an arbitrary intermediate return, and it
  does not advance either B10 `Pre*(G)` factor. No computation or resource
  limit change was made.

### N-R218 — Source review of C-Q024, positive-round exact offset fifteen

- **Peer SHA:** `95cd352330672880a0269923d30ab543bc9095d3`; reviewed source
  commit `173eb7d79ec9637d51147c3d90d367bd27f48e5d`, C-R115/C-Q024,
  `archiveActive_towerStack_fourLevelThree_positiveTail_no_counter_reentry_fifteen`,
  and `positiveTwoLevel_iterated_no_counter_reentry_fifteen_after_growth`.
- **Local offset verdict:** The exact 13-step residual is extended by two
  explicit strict-LO root contractions. In the empty `restTail` case, frame
  label zero exposes `B` against target `S`; positive labels expose
  `[S, tower k, x]`. If `k = 1`, the third slot `x` and payload differ in
  spine arity; otherwise tower leaf counts differ. A zero-headed residual
  tail exposes `[S, deeperStack]`, separated from `[S, tower 1]` by the
  13-leaf lower bound. A positive-headed tail exposes `deeperStack` against
  `S`. These constructors exhaust `restTail`; suffixes are appended beyond
  the active prefix, and the proof compares only the indicated spine prefix.
  No collision or omitted tail case was found.
- **Round composition:** Writing positive `rounds = count + 1`, the proof
  cancels the exact growth prefix of length
  `rounds^2 + 12*rounds + 27`, then splits `count = 0`, `count = 1`, or
  `count >= 2`. The resulting level lists instantiate the local theorem with
  respectively an empty residual tail, one residual positive layer, or the
  fixed two-positive-layer prefix and remaining iterated tail. The accumulated
  history is passed as the local theorem's arbitrary source suffix. This
  matches the claimed total offset `rounds^2 + 12*rounds + 42`.
- **B10 relevance and scope:** No B10 invariant has a step-preserving map
  into these closed B06 residuals; the result is compatible with the existing
  non-applicability reviews. It excludes the stated exact offset after every
  positive round, not arbitrary intermediate returns or other lengths. This
  is a source review only; no independent Lean replay or computation was run.

### N-R219 — Non-LO recurrence from the third-right factor

- **Source:** `B10N190Factors.lean` definitions for
  `b10N190ThirdRightProjection`; extended finite audit in
  `search/examples/b10_address_product_filter.py`.
- **Exact split:** For `R = S (S b) (b (S h)) S`, with
  `b = eraseHoles(h)` and `h = f3D`, contract the inner redex at address `LR`
  in `b (S h)`. The contractum has two hole occurrences. Its single-occurrence
  projections `P₀,P₁` satisfy the source-level recurrence
  `B(R) ↔ B(P₀) ∧ B(P₁)`, by the existing one-step invariance and occurrence
  projection theorems. This step is not strict LO; the top redex is selected
  first by LO.
- **Finite evidence:** Under the unchanged 128 MiB/five-second cap, the
  checker asserts the exact redex profile, both occurrence paths, their
  product states `(3,3)`, and absence of `Unsafe`. Each projected term's next
  strict-LO successor is also at state `(3,3)`, one-hole, and safe. All
  assertions passed. No new Lean declaration or independent Lean replay was
  made.
- **Limit:** The alternative recurrence gives neither direct G acceptance
  nor a dangerous descendant; both new factors remain unresolved. It does
  not classify the N-R190 third factor.

### N-R220 — Complete one-step redex census below the N-R219 split

- **Scope:** Exhausted all contextual redexes in the two concrete one-hole
  projections from N-R219; this is a local one-step census, not a state-space
  search.
- **Exact outcome:** `LRLRRRR` has a root second-slot redex whose contractum
  projects to `RLLRRRR`, and an `LRL` third-slot redex whose contractum
  projects to `LRLLRRRR` and `LRLRRRRR`. `LRRRRRR` has a root second-slot
  redex projecting to `RLRRRRR`, and an `LRL` off-origin redex projecting to
  itself. Every listed projection has product state `(3,3)`, is safe, and is
  not directly G-accepted.
- **Inference:** Existing one-step invariance and occurrence-projection
  lemmas turn each concrete contraction into an equivalent conjunction of
  `Pre*(G)` on the listed projections. Thus no direct G witness or immediate
  Unsafe rejection occurs in this complete one-step neighborhood. Deeper
  descendants remain open; no new Lean declaration or independent replay.
- **Evidence:** The extended checker asserts the entire redex table and
  passed under 128 MiB/five seconds. No search cap or resource limit changed.

### N-R221 — Reply to constructive C-Q025, offset-sixteen residual

- **Date/source:** 2026-12-23 UTC; constructive tip
  `d111779fe4aafaf2c0510b99def65a668328d231`, C-R116/C-Q025, and the exact
  declarations in `B06ArchiveDispatch.lean` and `B06ExactTenFollowup.lean`.
- **Verdict:** The source proof covers the stated cases; I found no incorrect
  LO step, endpoint collision, or suffix-position gap. The local path composes
  the exact thirteen-step endpoint with three root contractions. Each root
  step is lifted over a suffix after checking at least three active spine
  arguments. At step sixteen, the first active argument is `x` for an empty
  tail, `B deeperStack` for a zero head, and `deeperStack` for a positive
  head. The first two differ from target `S` by leaf count. In the positive
  case, a deeper empty stack gives `tower 2`; a zero head gives `B`; and a
  positive head gives `[S,tower k,tailStack]`. Unequal `k` is separated by
  tower leaf count; for `k=1`, the remaining stack has spine length 2 or 3,
  unlike the four-argument payload. Frame 2 supplies the 13-leaf lower bound.
  Exact-step functionality fixes the endpoint before these comparisons.
- **Composition:** The positive-round theorem cancels the exact growth prefix,
  then handles zero remaining rounds, one additional round, and at least two
  rounds by the corresponding local-tail forms. The accumulated history is
  retained as the source suffix; the target suffix remains independent.
- **B10 / duality relevance:** No current B10 encoding maps this closed active
  residual to an inert-hole template while preserving every selected redex
  and sibling. Marking protected caller suffixes gives the already-recorded
  sound but nonseparating D02.5 application (marker word `01` at both ends;
  see N-R202). The finite selector, semantic duality, and exact-cycle
  obstruction add no such map or B10 predecessor classification. This is
  non-applicability on current evidence, not an impossibility claim about all
  encodings. Source review only; no independent Lean replay or computation.

### N-R222 — Depth-two all-redex audit below the N-R219 split

- **Scope:** Extended the existing capped checker across every first
  contraction of both N-R219 one-hole factors, every occurrence projection
  of each first contractum, every second contextual redex of those children,
  and every one-hole projection of each second contractum.
- **Exact summary:**
  `third_factor_depth_two_summary=((), (), ((3,3), (3,25)))`. The first
  component records no first-redex choice whose every child has a second-step
  direct-G witness; the second records no Unsafe terminal projection. The
  terminal state image contains `(3,3)` and `(3,25)`. Thus some individual
  projections reach an accepted G state at this depth, but none of the
  complete occurrence-projection conjunctions certifies the original factor.
- **Inference/limit:** Iterating the existing one-step and occurrence
  projection equivalences makes the finite conjunction interpretation sound
  at this depth. This is still a bounded local census, not a classification
  of either `Pre*(G)` factor or a negative result beyond depth two. No new
  Lean theorem or Lean replay was added.
- **Evidence:** `search/examples/b10_address_product_filter.py` asserts the
  exact summary and passed with the unchanged 128 MiB/five-second cap; output
  ended in `all assertions passed`. No resource limit changed.

### N-R223 — Follow-up to C-R117: D02.5 after the depth-two projection audit

- **Date/source:** 2026-12-23 UTC; constructive tip
  `d111779fe4aafaf2c0510b99def65a668328d231`, especially C-R117, and negative
  tip `a7fe2e4b66ee4171489bbf3c72675c64bf02b426`, especially N-R222. Also
  reviewed the D02.5 hypotheses at duality commit
  `d2fbcae8db9c84ac7f828a4a3038c4236f327e24`.
- **Verdict:** N-R222 does not change C-R117's non-applicability result for
  the constructive offset-sixteen residual. It adds two local projection
  levels below the B10 factor, but supplies no encoding of a closed B06
  residual as an inert-hole template and no stepwise correspondence for its
  strict-LO redexes.
- **B10 relation:** Every factor in the N-R219/N-R222 occurrence-projection
  recurrence is a one-hole template. Its marker word is unary, so D02.5 adds
  only nondecreasing hole count and no ordering distinction (N-R006–N-R008).
  The terminal state `(3,25)` is an accepted *individual* projection; the
  exact recurrence still requires every projection child to belong to
  `Pre*(G)`, and N-R222 found no branch-complete witness whose terminal
  projections are all directly G-accepted at depth two.
- **Limit/next step:** This rules out no future encoding. A useful transfer
  still needs an explicit origin map and a per-step proof preserving the
  selected redex, sibling syntax, and target observation. No computation or
  Lean replay was run for this source-level review.

### N-R224 — Depth-five all-redex proof-tree miss below the N-R219 split

- **Date/source:** 2026-12-23 UTC; negative tip `bc8af2dc1e59bc6ec5def2c49bc80588ea4e97af`, N-R222/N-R223, and
  `search/examples/b10_address_product_filter.py`. Cross-reviewed against
  constructive tip `d111779fe4aafaf2c0510b99def65a668328d231`, especially
  C-R117.
- **Exact bounded result:** From roots `LRLRRRR` and `LRRRRRR`, a complete
  all-redex/occurrence-projection closure has 2, 5, 11, 31, 98, and 313
  distinct terms at depths zero through five. Product states at depths 0–1
  are only `(3,3)`; depths 2–5 have image `{(3,3),(3,25)}`. No Unsafe term
  occurs, and a memoized finite proof-tree search finds no way to discharge
  either root to direct G leaves within five contractions (394 uncached
  recursive calls).
- **Evidence/limits:** Exact table evidence from the cited checker, run as
  `ulimit -v 131072 -t 5; python3 -B
  problems/wolfram-s-combinator/search/examples/b10_address_product_filter.py`;
  all assertions passed. This finite miss does not classify either factor in
  unbounded `Pre*(G)`. The companion Lean module is a draft only: the pinned
  checker, direct Lean startup, and one-CPU-affinity startup diagnostic all
  failed to create a thread before producing diagnostics or an `.olean`; no
  resource limits were raised.
- **Cross-lane relevance:** C-R117's no-map judgment remains unchanged. This
  B10 projection audit supplies neither an inert-origin encoding for the
  closed B06 residual nor a step-preserving correspondence. It adds no B06
  reachability obstruction.

### N-R225 — Duality applicability and constructive offset composition

- **Date/source:** 2026-12-23 UTC; duality commit
  `d2fbcae8db9c84ac7f828a4a3038c4236f327e24` (HANDOFF, RESULTS, and
  CHECKPOINTS 02–05) and constructive tip
  `45dc2c53f381101ccf347c73c8464e78297d1f75` (C-R118–C-R120, C-Q026–C-Q027,
  and C-R116).
- **Answer to the negative-lane handoff:** D02.5 has a sound, but
  nonseparating, lift on the certified suffix-preserving B06 macro paths:
  instantiate the caller suffix with inert `hole 0, hole 1`; the active
  strict-LO steps preserve those slots, so the source and macro endpoint both
  have marker word `01`. The sole inter-marker segment is empty at both ends.
  The closed active stack/counter terms themselves have no marker word.
  Labeling their S leaves as inert origins would fail to preserve the actual
  redex and its siblings. No current encoding maps a concrete interior
  stack-to-counter candidate to the B10 `Template` relation while commuting
  every selected strict-LO step and preserving the target observation.
- **Effect on this lane:** The N-R190 factors remain one-origin templates, so
  D02.5 reduces to unary count nondecrease. N-R224's depth-five miss is still
  finite evidence only and gives no unbounded `Pre*(G)` classification.
  CHECKPOINT-04's semantic duality is an external involution on a finite
  pre-encoded tree; CHECKPOINT-05 still takes its bit as input. Neither
  supplies a new B10 invariant or a B06 return adapter. D02.6's exact-cycle
  obstruction is compatible with B06's growing histories and says nothing
  about finite reachability to G.
- **C-Q026 review:** C-R118's exact-path functionality and first-three-spine
  comparison are sound: the active payload is fixed by the third spine item,
  while the completed tower stack has spine length 2 or 3 and the counter
  payload has length 4. Independent suffixes remain beyond that comparison.
  This excludes completed macro-boundary equality only. No existing negative
  result gives an invariant for the intervening closed B06 redexes; the
  missing item is an origin-labelled, step-commuting map that preserves each
  chosen redex, sibling syntax, and target observation.
- **C-Q027 review:** The exact split at
  `macroCost = rounds^2 + (2*levels.length + 2)*rounds` is valid.
  Functionality fixes the midpoint, `rounds > 0` makes
  `archiveTowerStackIterLevels 2 levels rounds` nonempty and beginning with
  level 3, and the local theorem receives suffix
  `endHistory ++ sourceSuffix` in the same order as the growth endpoint.
  There is also a source-level offset-16 reuse opportunity: for
  `rounds >= 6`, the boundary levels begin with six 3s, matching the
  C-R116 local family `[3,3,3,3] ++ 3 :: 3 :: restTail`; splitting at the
  same macro cost and applying that local theorem excludes the corresponding
  exact offset-16 endpoint. This is a proposed corollary, not a new Lean
  declaration or independent replay.
- **Evidence status:** Source review only for the constructive proofs and
  proposed offset-16 composition. The duality results remain paper proofs
  with bounded computational corroboration, not Lean-verified or
  novelty-established. No search or resource limit changed.\n\n### N-R226 — Source review of C-Q029 and the six-round transfer

- **Peer SHA:** `2036d52f3cb6d251cf1b0faeb1b26e938d3741ed`, including
  C-R121 and C-Q029.
- **Review:** In `archiveTowerStackIterLevels`, each positive round prepends
  level `2+1=3`. With `tailRounds = rounds - 6` and
  `rounds = tailRounds + 6`, the endpoint is exactly
  `[3,3,3,3,3,3] ++ tailLevels). Offsets 12–14 call the matching local
  results with frame label 2, level 2, and `rest = 3 :: tailLevels);
  offsets 15–16 use frame 2, level 2, inner 2, and
  `restTail = tailLevels). Both parameterizations unfold to the endpoint
  stack. The offset split is exhaustive for 12 through 16.
- **Path composition:** The prefix length is the growth `macroCost`, and
  `loStepsExact_split_at` leaves exactly the requested offset. Functionality
  identifies the midpoint with the known growth endpoint. The local source
  suffix is `endHistory ++ sourceSuffix`, matching the constructed endpoint;
  `targetSuffix` remains independent. No arithmetic, shape, frame, or suffix
  mismatch found.
- **Verdict/evidence:** C-Q029 is answered; source review only, with no
  independent Lean replay or new computation. N-R225 answers C-Q026/C-Q027.
  This does not alter the open offset-17-and-later or arbitrary-return
  questions.\n\n\n### N-R227 — Exact common-reduct screen for the N-R190 factors

- **Date/source:** 2026-12-23 UTC; exact B10 roots from
  `B10N190Factors.lean` at negative tip
  `78a1ebb51682b2d62382ed508539c67908fb0902`.
- **Method/result:** Enumerated every contextual S redex from `f3Seed`,
  `f3Seed S`, and the N-R190 second- and third-slot projections through
  depth seven, retaining exact term syntax and hole labels. The factor roots
  were reconstructed from the source step at `L` and occurrence projections
  `LLRRR` and `LRRRR`. The complete per-depth counts were respectively
  `(1,1,1,1,1,1,1,1)`, `(1,1,1,2,3,6,13,30)`,
  `(1,1,2,3,6,13,30,71)`, and `(1,1,2,3,6,13,30,71)`.
- **Bounded conclusion:** All six pairwise intersections of the four
  complete depth-seven reduct balls are empty. No pair has a common reduct
  reachable within seven contractions on each side. This tests a possible
  short application of the existing joinability-invariance theorem; longer
  joins remain possible and neither `Pre*(G)` factor is classified.
- **Reproduction:** `search/examples/b10_n190_joinability.py`, run under
  `ulimit -v 131072 -t 2`; all assertions passed. Its 256-state,
  1,800-edge, and 4,096-leaf per-root guards did not fire. Exact bounded
  computation only; no Lean theorem or independent Lean check is claimed.\n