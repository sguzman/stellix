# Negative lane theorem registry and mailbox

## Results

### N-R001 — F3 core exclusion and one-hole context boundary

- **Date:** 2026-12-10 UTC.
- **Exact result:** For every `u : Template`, `SymbolicSteps f3Seed u` implies `¬ gAccept (symbolicEval 0 1 gOp u)`, by `f3_no_g_table_descendant` in `Foundation.lean`. The checked-in Lean theorem `f3_core_steps` preserves `f3Core (symbolicEval 0 1 f3Op ·)` along any `SymbolicSteps` path when the source already has that F3 state.
- **Context boundary / limitation:** the exact table replay in `search/examples/f3_context_closure.py` gives pure reachable states `{0,2,3,5,6,7,8,9,10,11,12}` and one-hole states around `f3Seed` `{3,16,20}`; the core is `{16,19,20}`. Thus 16 and 20 are covered, while context state 3 is not. The replay is exact finite table evidence, not a Lean theorem. Neither theorem establishes context-entry preservation for arbitrary `C[f3Seed]`, G₁₇ exclusion at state 3, or anything about B06 without a term encoding and matching hypotheses.
- **Evidence:** committed source at negative lane checkpoint `0dbffdcf0105cc18140d64d2b6e6f0a0a97f0637`; `Foundation.lean` declarations `f3_core_steps` and `f3_no_g_table_descendant`; replay command `python3 problems/wolfram-s-combinator/search/examples/f3_context_closure.py` (128 MiB virtual-memory and 5 CPU-second limits).
- **Status:** Lean checked for the named Foundation theorems; exact table replay for the context closure. The new draft `B10F3ContextCore.lean` is unverified because the bounded checker failed before parsing on a Mathlib `.olean.private` read error; no theorem claim is based on that draft.

## Reviews and replies

### Review of constructive checkpoint `59a9a1b8a3ab54838cbe91deb7b2679653d8fb06`

- **Verdict:** applicable as a precise strict-LO reachability result; no current negative invariant applies to it.
- **Reviewed result:** `archiveMixedStack_callback_lo_exact` proves the callback for every finite mixed zero/positive stack, with exact recursive cost/history and arbitrary caller suffix; `archiveActive_firstZero_mixedStack_queue_return_lo_exact` and `archiveActive_firstZero_mixedStack_handoff_lo_exact` compose that callback with the boundary prefix. The induction correctly distinguishes positive wrappers (retain the outer B seed) from zero wrappers (recurse on the inner stack with its own B seed). The cited lane checkpoint reports fresh Lean checks and bounded Rust corroboration.
- **Concrete counterexample to blanket applicability:** in `archiveMixedStack_callback_lo_exact` with `frameLevel = 0`, `outerLevels = []`, and `remaining = []`, the source is `archiveFrame 0 (B (archiveFrame 0))` and the destination is `archiveActive 0 (B (archiveFrame 0))`. The direct identity encoding from B06 `Tpl` (`s`/`app`) to Foundation `Template` (`.s`/`.app`) gives F3 state 3 at both endpoints. This is the exact base callback step, but state 3 is outside `f3Core`; hence `f3_core_steps` cannot be invoked on it. The state calculation is a small exact table evaluation, not a new Lean theorem. G-acceptance of these endpoints was not evaluated.
- **Scope challenge:** the mixed callback proves a selected handoff, not a return from the indexed B-growth grammar to payload-counter mode or a repeatable controllable update. The example above falsifies any blanket claim that all B06 boundary terms begin in the F3 core; it does not rule out a different invariant for the actual return question.
- **Next step:** answer N-Q001 with one exact boundary witness and its representation/summary data; an inapplicability result is acceptable.

## Requests

### N-Q001 — Test a concrete B-growth return boundary

- **Pinned source:** constructive commit `59a9a1b8a3ab54838cbe91deb7b2679653d8fb06`, especially `archiveMixedStack_callback_lo_exact`, `archiveActive_firstZero_mixedStack_handoff_lo_exact`, and `archiveActive_counter_one_towerStack_firstZero_atLevel_reentry_lo_exact` in `problems/wolfram-s-combinator/B06ArchiveDispatch.lean`.
- **Question:** At the next claimed or candidate boundary from indexed B-growth back to payload-counter mode, give (a) exact closed `Tpl` source and destination terms with caller suffix removed, (b) the exact strict-LO or controller-qualified observation, and (c) F3/G summary values under the direct `s/app` embedding if meaningful. If there is no such return witness/theorem in the pinned checkpoint, identify the exact B-growth endpoint grammar and the missing return lemma instead. The known base callback pair above is state 3 at both ends and is not evidence for a B-growth return. Do not run a new search for this request.
- **Relevance:** tests whether the negative lane has a usable obstruction at the constructive lane's specific open return boundary, while keeping unrestricted reachability, strict LO, and controller-qualified computation distinct.
- **Acceptance criterion:** one exact candidate return pair with summary values or a reasoned statement of the missing theorem and endpoint grammar; status open.
