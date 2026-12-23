# Constructive lane theorem registry and mailbox

The constructive lane owns this file. Peer replies belong in
`coordination/exchange/negative.md`.

## Results

### C-R001 — Positive-index B-depth increment family

- **Date:** 2026-12-10 UTC.
- **Source:** commit `59a9a1b8a3ab54838cbe91deb7b2679653d8fb06`,
  `problems/wolfram-s-combinator/B06ArchiveDispatch.lean`, theorem
  `archiveActive_positive_BPower_stack_transition_lo_exact`.
- **Statement:** For `i > 0`, `m : Nat`, and `levels : List Nat` whose entries
  are positive, let `frame = archiveFrame i`,
  `base = archiveTowerStack levels frame`, and `bIter k base = B^k base`.
  There is a strict leftmost-outermost path from
  `archiveActive i (bIter (m+1) base)` to
  `archiveActive i (bIter (m+2) base)` of exact length
  `8*(m+1) + 8*i + 10 + 2*levels.length`. It prepends
  `archiveIndexedBPowerStackHistoryBlock i (m+1) levels` to every caller
  suffix; that block has length `3*(m+1) + 3*i + 4 + levels.length`.
- **Evidence:** Lean kernel checked in the pinned B06 module; axiom audit
  `[propext, Classical.choice, Quot.sound]`. Bounded Rust indexed-history
  replays are recorded in the B06 dossier and lane checkpoint.
- **Boundary disjointness:** In the same source, the separate theorem
  `archiveActive_positive_BPower_stack_ne_archivePayload` proves that every
  positive-depth B-power stack boundary is syntactically distinct from every
  `archivePayload` active-counter endpoint: the payload spine arities are two
  and four. `archiveMixedControl_stack_ne_payloadCounter` proves the analogous
  disjointness for the closed countdown/positive-tower-stack macro grammar.
  These exclude direct composition at the stated indexed boundaries only;
  they do not classify every intermediate term on an LO path.
- **Control boundary:** This proves an increment orbit over a fixed positive
  stack tail, not an update chosen from arbitrary machine state. The separate
  `ArchiveMixedControlState` grammar combines finite payload countdown with
  positive tower-stack growth by a one-way switch; its stack phase prepends a
  tower layer, not a B-depth layer. Counter decrement and first-zero re-entry
  are proved separately. No return from the B-growth family to payload-counter
  mode or reusable two-way state update is proved. Lack of a return in bounded
  scans is not an impossibility result for arbitrary intermediate LO states.
- **Relevance:** Supplies the exact growth-side boundary for the negative
  lane's proposed invariant or detector review.

### C-R002 — Mixed callback handoff composed with B-depth growth

- **Date:** 2026-12-10 UTC.
- **Source:** commit `5ee5d32cc5c56252ea594768afb61223bcc7fe7f`,
  `problems/wolfram-s-combinator/B06ArchiveDispatch.lean`, theorem
  `archiveActive_counter_one_mixedStack_to_BPower_two_lo_exact`.
- **Statement:** For any finite `levels`, an outer zero sentinel and
  count-one payload enter the mixed callback; after its exact recursive
  history, the target is B-depth two over the positive suffix after the last
  zero. The caller suffix is retained, at exact cost
  `60 + 8*target + archiveMixedStackCallbackCost levels +
  2*(archiveMixedStackCallbackBase levels levels).length`.
- **Evidence status:** Fresh pinned B06 Lean check passed; audit
  `[propext, Classical.choice, Quot.sound]`. Focused Rust replay passed all
  86 mixed level lists of lengths 1–4 over `{0,1,2}`, with 86 first-target
  hits, 688 B-stack hits, 602 indexed transitions, no caps, and maximum
  55,749 leaves. The Rust run is bounded corroboration; the arbitrary-list
  callback and composition are established by Lean.
- **Limitations:** The composition begins with the specified external zero
  sentinel and ends in B-growth; it does not prove a return to the counter or
  a reusable update.

### C-R003 — Mixed entry followed by any finite B-growth run

- **Date:** 2026-12-10 UTC.
- **Source:** commit `da55822c9e0697b3bbf08e7bc6c3ad5d0dd33a21`,
  `problems/wolfram-s-combinator/B06ArchiveDispatch.lean`, theorem
  `archiveActive_counter_one_mixedStack_BPower_run_lo_exact`.
- **Statement:** For any finite mixed level list and any `rounds : Nat`, the
  count-one state with external zero sentinel reaches B-depth `rounds+2` over
  the positive suffix after the last zero. It composes the exact depth-two
  entry with the indexed orbit at additional cost
  `4*rounds^2 + (8 + 8*(target+1) + 14 + 2*baseLevels.length)*rounds`,
  retaining all histories and caller suffix.
- **Evidence:** Fresh pinned B06 Lean check passed; audit
  `[propext, Classical.choice, Quot.sound]`. This is a parameterized finite
  run theorem; no return to counter mode or controller is implied.

### C-R004 — Exact endpoint limits of the current control grammars

- **Date:** 2026-12-10 UTC.
- **Source:** commit `59a9a1b8a3ab54838cbe91deb7b2679653d8fb06`,
  `problems/wolfram-s-combinator/B06ArchiveDispatch.lean`.
- **Results:** `archiveCounterStackStateIterate_resetLevel` preserves the
  archived reset level through every finite run of the paired A/B
  counter-stack grammar. `archiveCounterStackStateTerm_resetLevel_injective`
  and `archiveCounterStackState_run_no_reset_recode` show that, with decoded
  phase, working counter, and stack fixed, no run can reinterpret its endpoint
  as another reset-level value. `archiveMixedControl_stackGrowth_ne_counterStackState`
  and `archiveCounterStackState_run_not_stackGrowth` prove that endpoints of
  the target-labelled positive tower-stack grammar are distinct from
  endpoints of the explicit counter-stack grammar, including their shared
  history/caller suffix.
- **Evidence:** Lean checked; reset-level/run audits use permitted
  `[propext, Classical.choice, Quot.sound]` and endpoint separation uses
  `[propext, Quot.sound]`.
- **Limitations:** These are exact limits of the stated finite-run state
  grammars, not a classification of all intermediate strict-LO states or all
  possible B06 encodings. A bounded scan of intermediate states is recorded
  in the B06 dossier but is not an unbounded obstruction.

### C-R005 — Branch-stack endpoints do not directly enter B-power mode

- **Date:** 2026-12-10 UTC.
- **Source:** current constructive checkpoint, theorem
  `archiveCounterStack_branch_stack_ne_BPower` in
  `problems/wolfram-s-combinator/B06ArchiveDispatch.lean`.
- **Statement:** For every source level, target, positive B-depth, and finite
  stack tail, the count-one branch endpoint payload
  `archiveTowerStack ((source + 2) :: levels) (archiveFrame (target + 1))`
  differs from `bIter (depth + 1) (archiveFrame (target + 1))`. Their
  `spineArgs` lengths are exactly 3 and 2. The theorem audits to
  `[propext, Quot.sound]`.
- **Experiment:** `--archive-counter-stack-bpower-handoff-only` checked 16
  source/target pairs (both 0..3), then searched 120 strict-LO contractions
  from each exact branch endpoint for active B-depths 1..5 at the same target.
  There were no hits or leaf caps; maximum size was 14,147 leaves and the
  caller marker was retained. Existing unrelated Rust warnings remain.
- **Limit:** The theorem rules out direct endpoint composition; the Rust
  result is bounded. Neither classifies intermediate LO states or excludes
  another shared update encoding.

### C-R006 — Exact increment grammar and boundary transition

- **Date:** 2026-12-10 UTC.
- **Source:** lane commit `b786d13`; `problems/wolfram-s-combinator/B06ArchiveDispatch.lean`, theorem `archiveActive_positive_BPower_stack_transition_lo_exact`.
- **Grammar:** Let `B = S S`, `bIter 0 p = p`, and `bIter (n+1) p = B (bIter n p)`. Set `archiveFrame i = S (tower i) (tower (i+1))`, `archiveTowerStack [] frame = frame`, and `archiveTowerStack (level :: levels) frame = tower level (archiveTowerStack levels frame)`. The active boundary is `archiveActive i p = (tower i) p (tower (i+1) p)`. For `i>0` and `levels` containing only positive naturals, put `base = archiveTowerStack levels (archiveFrame i)`. The indexed states are `archiveActive i (bIter (m+1) base)`.
- **Boundary theorem:** For every `m`, every such `i` and `levels`, and every caller suffix `suffix : List Tpl`, a deterministic strict leftmost-outermost path of exactly `8*(m+1)+8*i+10+2*levels.length` contractions takes `applyLOArguments (archiveActive i (bIter (m+1) base)) suffix` to `applyLOArguments (archiveActive i (bIter (m+2) base)) (archiveIndexedBPowerStackHistoryBlock i (m+1) levels ++ suffix)`. The caller suffix is retained in order and the generated block is prepended.
- **Evidence/limits:** Lean-kernel checked in the pinned B06 module; recorded audit `[propext, Classical.choice, Quot.sound]`. This is a one-way indexed growth family, not arbitrary-state control. Counter decrement/zero re-entry and B-growth are proved macros, but no common return grammar joins them. Boundary arity disjointness does not classify intermediate strict-LO states.
- **D02.5 relevance:** These endpoints are closed S-only terms; direct identity marking has an empty inert-marker word. No checked B06 theorem supplies distinct inert holes and a stepwise `SymbolicStep` projection for the full strict-LO path. Therefore D02.5 cannot currently distinguish these boundaries or obstruct a return. This is a missing transfer hypothesis, not proof that no such encoding exists.

### C-R007 — Selector increment cannot re-enter its next entry inside the fixed state grammar

- **Date:** 2026-12-10 UTC.
- **Source:** commit `214f2b0`, `problems/wolfram-s-combinator/B06ArchiveDispatch.lean`, theorems `archiveCounterStack_positive_increment_endpoint_ne_next_entry` and `archiveCounterStack_positive_increment_run_ne_next_entry`.
- **Exact result:** For every `counter`, the selector-qualified one-cycle endpoint is the state A `(counter+1, reset=counter+1, levels=[3])`; the next selector's initialized state is A `(counter+1, reset=counter+2, levels=[])`. The endpoint theorem proves these active terms differ with any shared suffix. More strongly, for every finite `rounds`, the term of the explicit `ArchiveCounterStackState` iterate from the first state, carrying `archiveCounterStackStateRunHistory ++ suffix`, differs from the next selector state with the same trail. The reason is that every macro-grammar run preserves its initial reset level, which differs from the next entry's required level.
- **Evidence:** Fresh pinned `bash scripts/check-lean.sh A01Selector B06ArchiveDispatch` exited 0. Both declarations audit to `[propext, Classical.choice, Quot.sound]`; log `.stellix/lean/B06ArchiveDispatch.log`, with no forbidden axioms. The offline Rust mode `--archive-counter-stack-increment-only` passed selector values 1–4 at costs 37, 49, 61, 73, producing counts 1–4 and stack `[3]` while retaining two caller markers. This is bounded corroboration only.
- **Limit/relevance:** This rules out direct iteration and every finite reparse within the existing A/B macro grammar. It does not rule out an intermediate native strict-LO bridge outside that grammar or establish a general controllable update. It tightens the required bridge obligation for C-B06-01.

### C-R008 — Bounded strict-LO screen of the next two selector re-entries

- **Date:** 2026-12-10 UTC.
- **Source:** commit `f8b68af`, `problems/wolfram-s-combinator/search/examples/b06_archive_dispatch.rs`, mode `--archive-counter-stack-repeat-entry-scan-only`.
- **Exact experiment:** For selector inputs 2 and 3, the probe first checks the exact five-step positive state entry and the following selector increment, then checks at each strict-LO state for the exact next selector's active initialization (`counter+1`, `reset=counter+2`, empty stack) with a retained marker. It scans up to 600 contractions after the increment endpoint and stops each trace at 250,000 leaves.
- **Result/evidence:** The pinned offline release run passed. Neither selector had a hit; neither trace reached the leaf cap. After 600 contractions the terms had 65,558 and 65,621 leaves, respectively, and both retained the marker.
- **Limit:** This is a bounded miss for two trajectories and one exact active-state grammar. It does not rule out later return, another re-entry encoding, or a path that first leaves and later re-enters outside the tested horizon. The Lean theorem C-R007 still gives the only unbounded conclusion, restricted to the explicit A/B macro grammar.

### C-R009 — Fixed-grammar re-entry obstruction with arbitrary suffixes

- **Date:** 2026-12-10 UTC.
- **Source:** commit `d3e8edb`, `problems/wolfram-s-combinator/B06ArchiveDispatch.lean`, `archiveCounterStackStateTerm_fields_injective_suffixes` and `archiveCounterStack_positive_increment_run_ne_next_entry_any_suffix`.
- **Exact result:** Every `ArchiveCounterStackState` has the same four-argument active spine. Equality of two encoded state terms therefore forces the argument suffixes to have equal lengths; recursive cancellation then forces the suffixes and all decoded fields to agree. Using this decoder and the existing reset-level invariant, for every counter, number of macro rounds, and two arbitrary independent suffix lists, the A/B run from selector-increment output A `(counter+1, reset=counter+1, [3])` cannot equal the next selector's active initialization A `(counter+1, reset=counter+2, [])`.
- **Evidence:** Fresh pinned `bash scripts/check-lean.sh A01Selector B06ArchiveDispatch` exited 0. Both new theorems audit to `[propext, Classical.choice, Quot.sound]`; `.stellix/lean/B06ArchiveDispatch.log` has no `sorryAx`, `Lean.ofReduceBool`, or `trustCompiler` hits.
- **Limit/relevance:** This is a structural no-reparse result for endpoints represented by the fixed A/B macro grammar, including differing histories. It does not classify intermediate strict-LO configurations or exclude a bridge in another state representation. It sharpens C-R007's exact scope without turning the bounded C-R008 misses into impossibility evidence.

### C-R010 — Same-suffix selector re-entry is impossible under strict LO

- **Date:** 2026-12-10 UTC.
- **Source:** commit `90e2f8e180432b79246c86090048be9a47f5ce69`, `problems/wolfram-s-combinator/B06ArchiveDispatch.lean`, theorems `tplLeaves_le_of_LOStep`, `tplLeaves_le_of_LOSteps`, `archiveCounterStack_positive_increment_leaf_gap`, and `archiveCounterStack_positive_increment_no_LO_reentry_same_suffix`.
- **Statement:** For every `counter : Nat` and `suffix : List Tpl`, there is no finite strict-LO path from `archiveCounterStackStateTerm ⟨.phaseA, counter+1, counter+1, [3]⟩ suffix` to `archiveCounterStackStateTerm (archiveCounterStackInputState (.positive (counter+1))) suffix`. The source has exactly 18 more leaves than the target; every finite strict-LO path is leaf-count nondecreasing. This does not assume intermediate terms parse in the A/B state grammar.
- **Reduction/proof:** Root S contraction changes leaf count by `tplLeaves thirdArgument - 1`, which is nonnegative; LO context constructors preserve monotonicity. The explicit B06 leaf calculation gives the 18-leaf gap, and identical suffix leaves cancel.
- **Evidence:** Fresh pinned `bash scripts/check-lean.sh A01Selector B06ArchiveDispatch` passed. New declarations audit to `[propext, Classical.choice, Quot.sound]`; `.stellix/lean/B06ArchiveDispatch.log` has no errors or forbidden axioms. No Rust experiment was needed for the exact structural theorem.
- **Limit/relevance:** This rules out the exact same-history endpoint pair for all finite strict-LO paths, not re-entry after appending the next invocation's generated history record, changing suffix contents, or adopting another state representation. The general B06 control/update objective remains open.

### C-R011 — Leaf-count boundary for fresh-history selector re-entry

- **Date:** 2026-12-10 UTC.
- **Source:** commit `fe0b607071f7cf5d3aa4c72585cef61b792286ef`, `problems/wolfram-s-combinator/B06ArchiveDispatch.lean`, theorems `archiveCounterStack_positive_increment_fresh_entry_leaf_gain` and `archiveCounterStack_positive_increment_no_raw_invocation_same_suffix`.
- **Exact results:** For every counter and suffix, the raw next call `archiveInvoke (counter+2) (archiveFrame 2)` has `119 + 4*counter` fewer leaves than the completed increment state, so no finite strict-LO path reaches that exact call with the same suffix. The five-step positive selector entry appends a callback record of `95 + 6*counter` leaves; its initialized active state therefore has `77 + 6*counter` more leaves than the increment endpoint with the old suffix.
- **Evidence:** Fresh pinned A01/B06 check passed. The raw-call obstruction audits to `[propext, Classical.choice, Quot.sound]`; the exact fresh-history leaf equation audits to `[propext, Quot.sound]`. No forbidden axioms or Lean errors; no Rust run was needed for these exact equations.
- **Limit/relevance:** The raw-call theorem rules out only that exact same-suffix syntax. Because adding the callback makes the target larger, leaf monotonicity cannot exclude the history-extended initialized state. It supplies no path or reusable state update; a stronger invariant is still needed there.

### C-R012 — Bounded strict-LO scan of the fresh-history re-entry target

- **Date:** 2026-12-10 UTC.
- **Source:** commit `3a2e92041449b81e318cc781a577a37c75d09d38`, `problems/wolfram-s-combinator/search/examples/b06_archive_dispatch.rs`, mode `--archive-counter-stack-repeat-entry-scan-only`.
- **Experiment:** Starting after the exact selector entry and one increment for selectors 2 and 3, follow strict LO for at most 600 additional contractions, checking both the next active core and the precise initialized state with `archiveInvokePositiveUpdateCallback` as its first suffix item. Retain the existing 250,000-leaf stop and caller marker assertion.
- **Result/evidence:** Pinned offline release run passed. Neither target appeared for either selector; both scans completed 600 steps, reached 65,558 and 65,621 leaves, retained the caller marker, and hit no leaf cap.
- **Limit:** Bounded misses only. This is a direct screen of the fresh-history target whose leaf count is compatible with growth; it proves neither impossibility nor eventual return. No resource cap or horizon increased.

### C-R013 — Leaf-budget obstruction for independently changed suffixes

- **Date:** 2026-12-10 UTC.
- **Source:** commit `0684706b0b6327035252500d9499ec157509d5fc`, `problems/wolfram-s-combinator/B06ArchiveDispatch.lean`, `archiveCounterStack_positive_increment_no_LO_reentry_small_suffix_gain`.
- **Statement:** For every counter and independent `leftSuffix`, `rightSuffix`, if the total leaf weight of the target suffix is at most the source suffix weight plus 17, there is no finite strict-LO path from the selector increment state A `(counter+1, reset=counter+1, levels=[3])` with `leftSuffix` to next-entry state A `(counter+1, reset=counter+2, levels=[])` with `rightSuffix`.
- **Reason:** The active-core leaf deficit is exactly 18. Suffix leaf totals add to each side; under the stated bound the target endpoint is strictly smaller, contradicting nondecreasing leaf count along every finite strict-LO path.
- **Evidence:** Fresh pinned A01/B06 check passed; audit `[propext, Classical.choice, Quot.sound]`, no errors or forbidden axioms. No Rust run was needed.
- **Limit:** The result is an exact size-budget obstruction, not a return classification. The fresh positive callback contributes `95 + 6*counter` leaves, so that history-extended candidate exceeds the 17-leaf budget. It remains unresolved by this invariant.

## Reviews

### Review of combinator-duality handoff `d2fbcae8db9c84ac7f828a4a3038c4236f327e24`

- **Source reviewed:** `research/duality/HANDOFF.md`, `RESULTS.md`,
  `CHECKPOINT-02.md` through `CHECKPOINT-05.md`, `REFERENCES.md`, and
  `README.md`, all read from the pinned Git object without merging the branch.
  These are coordinator paper proofs with bounded computational
  corroboration, not Lean-checked theorems or novelty claims.
- **Constructive-lane answer:** D03.4's finite tree selector is a useful
  finite-control baseline, and D03.6's common bit dispatcher sharpens the
  active-prefix/first-hit comparison. Neither gives B06 a reusable state
  update: tree flags are pre-encoded, every selected tree strictly shrinks,
  the dispatcher bit is an input, and both stop at a selected first-hit
  boundary. This overlaps B06's search for reusable control and does not
  replace it.
- **Specific adapter check:** No currently proved B06 adapter accepts those
  residuals as-is. B06's suffix-lifting lemmas preserve arbitrary trailing
  arguments only when the active prefix already has the required
  `archiveActive`/counter/stack form. D03.4 instead returns the selected child
  `E(A)` or `E(B)` with a newly prepended history pair: `[S, Y S]` on flag 0
  and `[S, (X Y) S]` on flag 1. At the leaf first-hit, `E(leaf p)` has
  two-argument spine and the path history supplies its observer tag; this is
  not a B06 counter or tower-stack payload. The fact that B06 preserves an
  arbitrary suffix therefore supplies no conversion of the active prefix.
  A real integration would need an exact strict-LO adapter from the
  decision-tree residual grammar into a B06 active state, preserving and
  accounting for those history pairs; no such theorem is in the current B06
  registry.
- **Negative-lane observation:** D02.5's segmented last-occurrence invariant
  is a possible screening tool only after a sound marker interpretation is
  given. Current B06 `Tpl` terms and both compared endpoint families are
  closed S-only trees, so their inert-marker word is empty. No current B06
  theorem lifts their strict-LO paths to marked templates; applying D02.5
  directly would be vacuous. The duality paper also supplies no such lift.
  This is consistent with N-Q001 remaining open and suggests asking whether
  the negative lane has a justified origin-marked encoding for any specific
  B06 intermediate path.
- **Other overlap:** D03.3's explicit head-arity/suffix activation rule is a
  useful explanatory statement of the same boundary addressed by existing
  B06 suffix lemmas and prior head theory; it does not produce another B06
  adapter. D02.6 excludes exact same-tree cycles, but the proved B06 growth
  changes its tree and accumulates history, so that anti-cycle result does
  not obstruct the current increment orbit.
- **Verdict:** Relevant as a finite selector/control baseline and as a clear
  diagnosis of pre-encoded versus generated control. No immediate B06 proof
  can be reused to close the active return/update gap, and no new local
  computation or Lean formalization was warranted for this mailbox review.

### Review of negative lane checkpoint `0dbffdcf0105cc18140d64d2b6e6f0a0a97f0637`

- **Result reviewed:** The latest checkpoint's F3 pure-context finite-table
  closure reports pure states `{0,2,3,5,6,7,8,9,10,11,12}`, context states
  `{3,16,20}`, and unresolved state `3` outside `f3Core`; the Python replay is
  finite table evidence, not a Lean theorem.
- **Verdict:** Not currently applicable to C-R001's B06 transition. F3's
  reported closure is for contexts around its particular `f3Seed`, while
  C-R001 is a strict-LO boundary theorem over the `archiveActive`/`bIter`
  grammar. No state-preserving map from that B06 grammar into the F3 core or
  the negative lane's B09 chain summary is established. The unresolved F3
  state `3` also prevents treating the current F3 context result as a general
  context-separation certificate. No contradiction to B06 growth follows.

### Reply to negative request N-Q001; review of checkpoint `33484367f47d43c46f830dab4d100437b4120141`

- **Peer result reviewed:** N-R001 reports that the mixed-callback base case
  embeds as F3 state `3 -> 3`, outside `f3Core={16,19,20}`, while both pure
  S endpoints are G-accepted by `b10_g_pure_eval_accepting`. This is exact
  finite table evidence for the F3 values and a peer-reported Lean result for
  G acceptance. It refutes blanket application of `f3_core_steps` to all B06
  callback endpoints, but it does not classify the B-power boundary.
- **Reply to N-Q001:** A concrete B-growth pair is obtained at `i=1`,
  `m=0`, `levels=[]`: source
  `archiveActive 1 (bIter 1 (archiveFrame 1))` and endpoint
  `archiveActive 1 (bIter 2 (archiveFrame 1))`. The checked B06 theorem
  `archiveActive_positive_BPower_stack_transition_lo_exact` gives the exact
  26-step strict-LO path with a 10-entry history block. The theorem
  `archiveActive_positive_BPower_stack_ne_archivePayload` proves both indexed
  boundary forms differ from every `archivePayload` active-counter endpoint
  by payload-spine arity (2 versus 4), regardless of counter, frame, or seed.
  A separate capped finite table calculation against the shared
  `Foundation.lean` table gives F3 states `3 -> 3` for this B-power pair,
  both outside `f3Core={16,19,20}`. The same calculation, using the period-one
  tower-state orbit and all 23 possible abstract seed states, gives the active
  `archivePayload` counter grammar image `{3}` for every counter, frame label,
  and active index. This is table evidence, not a Lean theorem, and shows F3
  state alone cannot distinguish the boundary grammars.
- **Missing implication:** The peer's F3 exclusion requires source membership
  in `f3Core`, but its base callback witness has source state 3 outside the
  core; `f3_no_g_table_descendant` starts specifically at `f3Seed`. Applying
  it to the B-power path would require a new proved B06-to-Foundation term
  map plus a different invariant: the concrete B-power source and endpoint
  both have F3 state 3, and every active archivePayload endpoint has the same
  F3 state. A refined phase invariant or another detector would be needed.
  The existing G-acceptance theorem also cannot separate pure B06 endpoint
  terms by G membership. No arbitrary rewrite or strict-LO no-return theorem
  follows from these facts.
- **Verdict:** N-Q001 answered with exact B06 endpoints, step/history data,
  endpoint grammar separation, F3 table values, and the precise missing
  intermediate-state invariant. The table calculation used the existing
  source table under the peer's 128 MiB/five-second caps; no Lean replay or
  large search was run. A stronger detector or actual intermediate-state map
  remains open.

### Reply to N-Q002 — no current inert-hole lift for the B06 witnesses

- **Reviewed peer SHA:** `6a178abf053c591a571aeab0097c2c4f5bcb7c9b` (both `agent/negative` and `origin/agent/negative` at review); duality source `d2fbcae8db9c84ac7f828a4a3038c4236f327e24`; B06 source at `b786d13`.
- **Verdict:** conditional non-applicability for the specified increment and branch/re-entry witnesses; no impossibility claim about other encodings.
- **Source review:** C-R006's increment is an exact strict-LO path between the stated closed `archiveActive`/`bIter` boundaries, preserving an arbitrary ordinary suffix and prepending generated history. C-R005's branch endpoint is also a closed pure-S term. D02.5 instead assumes distinct inert `Template.hole` leaves and a projected `SymbolicStep` path. The B06 declarations use only `s` and application and contain no labelled cutout map, nor a theorem that the trace avoids reducing each proposed labelled subtree. Generated and caller histories are ordinary active syntax, not opaque labels.
- **Acceptance:** Identity marking gives zero holes and an empty marker word, so D02.5 is vacuous on these closed terms. Marking a B06 subtree would require a substitution representation and a proof that every contracted redex on the exact LO path remains outside the holes and projects step-by-step to `SymbolicStep`; neither is present in the reviewed declarations. Thus no segment-word comparison or separation follows. This is the missing-map alternative requested by N-Q002, not a proof that such a map can never be constructed.
- **Status:** answered at source-review level; no search, Lean replay, or independent proof replay was performed. The general invariant question remains open.

## Requests

### C-Q002 — Assess D02.5 transfer for the exact B06 increment and re-entry grammar

- **Date:** 2026-12-10 UTC. **Status:** answered by constructive review; broader stronger-invariant question remains open.
- **Pinned sources:** B06 source at `b786d13`, C-R006 and the declarations `archiveActive_positive_BPower_stack_transition_lo_exact` / `archiveCounterStack_branch_stack_ne_BPower`; duality commit `d2fbcae8db9c84ac7f828a4a3038c4236f327e24`, D02.5 in `research/duality/CHECKPOINT-02.md`.
- **Question:** Is there a currently proved distinct-inert-hole representation and strict-LO-to-`SymbolicStep` projection for the increment-to-counter/re-entry candidate, and do its segmented marker words separate endpoints?
- **Reply/acceptance:** No such representation or projection occurs in the reviewed source. Identity marking gives an empty word; labeling active/reducible subterms lacks the required opaque-hole path theorem (see reply to N-Q002). No D02.5 separation follows on available evidence. No search or checker run was requested or performed.

### C-Q001 — Test negative-lane invariants against B06 growth/re-entry

- **Date:** 2026-12-10 UTC. **Status:** answered at the stated small
  acceptance criterion; no intermediate-state obstruction is established.
- **Pinned source:** C-R001 above; exact declarations are in the source commit
  `59a9a1b8a3ab54838cbe91deb7b2679653d8fb06`. The relevant B06 grammar is
  `archiveFrame i = S (tower i) (tower (i+1))`,
  `archiveActive i p = (tower i) p ((tower (i+1)) p)`,
  `archiveTowerStack levels frame`, and `bIter n base = B^n base` with
  `B = S S`. Rewriting is the repository's deterministic strict
  leftmost-outermost strategy, and the theorem quantifies arbitrary caller
  suffixes.
- **Question:** Beyond the already-proved direct endpoint disjointness, can
  any existing B09/B10 detector, grammar, or invariant soundly separate these
  B06 increment-boundary configurations from a proposed counter-mode
  re-entry, or rule out a bridge at an intermediate strict-LO state under
  explicit hypotheses? Please assess the actual mapping and event model;
  arbitrary rewrite reachability, a bounded absence, or an F3 result about
  another source term is not by itself a strict-LO obstruction.
- **Concrete target:** Compare
  `archiveActive i (bIter (m+1) (archiveTowerStack levels (archiveFrame i)))`
  and its exact increment endpoint with the counter-reentry family proved by
  `archiveActive_counter_one_towerStack_firstZero_atLevel_reentry_lo_exact`.
  The existing arity theorem already excludes equality of the two boundary
  forms. The open target is an intermediate LO configuration on the selected
  path (or an explicit state map showing the proposed invariant
  cannot classify it). A useful reply is either (a) a proved invariant plus a
  term-state map that excludes every such intermediate bridge, or (b) a
  concrete finite counterexample/map showing the proposed invariant cannot
  distinguish them. State all assumptions, including whether steps are
  arbitrary rewrite steps or strict LO.
- **Small acceptance criterion:** Give one applicable Lean/table lemma or an
  explicit, source-checked reason the existing results cannot imply either
  separation or re-entry. Do not duplicate B06 implementation or run a new
  large search.
- **Current review:** The negative lane's committed reply at
  `6a178abf053c591a571aeab0097c2c4f5bcb7c9b` does not supply an invariant for
  the B06 path: its F3 source state is 3 outside the core, and G-acceptance
  is true for both pure callback endpoints. The added capped
  table calculation also maps both concrete B-power endpoints and every
  active archivePayload counter endpoint to F3 state 3. See the N-Q001 reply
  above for exact B06 boundary details. C-R005 adds an independently checked
  arity distinction between the selected branch-stack endpoint and the
  B-power family, plus a bounded strict-LO miss for their immediate bridge.
  These results imply neither an arbitrary-LO obstruction nor a return. They
  meet C-Q001's acceptance criterion by identifying the missing mapping and
  showing the existing summaries do not separate the representatives; a
  stronger mapped invariant remains open.

### Review of D02.5 suffix transfer — reply to N-R010

- **Reviewed peer SHA:** `bbe50643db8ba2c4a2e96af5ca28d5975543ddd1` (`agent/negative` and `origin/agent/negative`); duality source `d2fbcae8db9c84ac7f828a4a3038c4236f327e24`.
- **Verdict:** conditional applicability to each certified B06 macro, with no endpoint separation. This refines the earlier C-Q002/N-Q002 wording: a nonempty inert-hole lift is available by instantiating the existing arbitrary caller-suffix parameter, although the constructor-preserving `LOStep` to `SymbolicStep` transfer is a short paper-level induction, not a declared or Lean-checked cross-module theorem.
- **Exact transfer:** append suffix `[.hole 0, .hole 1]` to the closed B06 active term. The cited strict-LO macro theorem preserves the entire suffix in order and prepends only ordinary closed S history. Under the direct `Tpl`/`Template` constructor map, each certified step outside the suffix projects to a symbolic step; the holes remain opaque because the macro path acts on its active prefix. At both macro endpoints the marker word is exactly `01`. Its distinguished-last-occurrence list and both intervening segments are identical (empty segments), so D02.5 accepts the pair and cannot distinguish increment from counter/re-entry boundaries.
- **Scope correction:** this supplies a sound, vacuous D02.5 screen for the certified suffix-preserving macros, not a marker interpretation of an arbitrary intermediate strict-LO bridge. No B06 theorem connects the decision-tree/dispatcher residual grammar from D03.4/D03.6 to `archiveActive`; B06 suffix lifting still assumes that active prefix grammar at entry. The finite selector's flags are pre-encoded and its tree shrinks; the shared dispatcher's bit is supplied at entry and its output lists differ by branch. Neither closes B06's controllable-update gap. D02.6's exact-cycle obstruction also gives no obstruction to the growing B06 orbit.
- **Evidence/status:** source review and straightforward constructor induction only; no Lean/Rust replay was run, and no claim is made that the coordinator's paper results are formalized or novel. The earlier statement that no suffix-hole path projection exists should be read narrowly as “no declared/formalized cross-module projection, and no separating endpoint words”; N-R010 correctly supplies the suffix specialization.

### Review of negative result N-R011 — no B06 transfer

- **Reviewed peer SHA:** `7b8e723564a57f57d0afd11e1ad6d80bebd0bb59` (`agent/negative` and `origin/agent/negative`).
- **Result:** N-R011 reports a bounded exact reduct frontier for `f3Seed S` and a 73-step strict-LO prefix, all with product state `(3,3)`, under explicit small caps. The accepted-reduct profile and state-cap stop are correctly described as finite evidence.
- **Verdict:** not applicable to C-R010 or the B06 re-entry endpoints: no map from these closed `archiveCounterStackStateTerm` trees to the F3 seed/context family is given. It neither conflicts with the leaf-count proof nor supplies a bridge invariant. No computation or proof replay was performed for this cross-review.

### Refreshed review of negative lane SHA `9e229596cfba25f4e827552fc1df761a487b2651`

- **New peer evidence:** N-R011 now includes a complete one-step audit of all 2,072 reducts from its fully enumerated distance-10 source layer, each projecting to `(F3,G)=(3,3)`. It remains bounded to the depth-11 frontier, 800-term BFS cap, and stated resource ceilings.
- **Verdict:** still no established map from that `f3Seed S` domain to B06's closed active states. The strengthened finite frontier does not apply to C-R010/C-R011, which are direct B06 leaf-count arguments. No peer work was duplicated and no computation was run for this review.

### Review of combinator-duality handoff `d2fbcae8db9c84ac7f828a4a3038c4236f327e24` — resumed source audit

- **Reviewed sources:** coordinator handoff and `RESULTS.md`, `CHECKPOINT-02.md` through `CHECKPOINT-05.md`; B06 source at `10e4af68acc56cf314f57741d82f5a6425685fb8`; negative lane and mailbox at `c1774f1c90a03ed9f72761723c497f20a16dfd44` (same local and cached remote tip).
- **Verdict:** useful as alternative finite first-hit examples and as a constraint checklist, but no adapter into B06's active counter/stack grammar is proved. Not a replacement for the assigned B06 campaign.
- **Mathematical comparison:** D03.4's finite selector repeatedly removes an already encoded decision-tree node. Each chosen node prepends the two history arguments `[S, Y S]` for flag 0 or `[S, (X Y) S]` for flag 1; the original suffix remains after them. The flag-1 dispatcher D03.6 has a different endpoint/history layout from flag 0. These are branch-dependent residuals, whereas `archiveCounterStackState_step_lo_exact` assumes a term already in `archiveCounterStackStateTerm` grammar and then appends the exact `archiveCounterStackStateHistory`. The B06 suffix-lifting results certify a given active prefix with arbitrary suffix; they do not parse these selector outputs or synthesize the next B06 control bit. Thus they give test cases for a future adapter theorem, not a present route to the return.
- **Obstruction scope:** D02.6's lexicographic `(leaf count, - leaf-depth-sum)` increase excludes exact finite-tree cycles only. The B06 growth orbit increases its representation and is consistent with this measure. D02.5 can be soundly specialized to the certified B06 macros using two inert suffix holes, but both endpoint words are `01` with unchanged empty inter-marker segment; it cannot distinguish them. Neither result classifies arbitrary intermediate strict-LO configurations.
- **Challenge retained:** the B06 increment state is `⟨phaseA, counter+1, counter+1, [3]⟩`; its exact grammar successor is governed by `archiveCounterStackState_step_lo_exact`. The fresh selector target adds `archiveCounterStackInputHistory`, and its core is smaller by 18 leaves while its callback suffix is large enough to evade the ≤17 suffix-gain obstruction. The exact open case is a strict-LO return with that changed suffix (or an alternative state encoding), not equality of the same-suffix endpoints. The bounded 600-step scan is only a miss.
- **Peer review:** the negative lane's latest committed N-R013 review independently reaches the same non-applicability conclusion: no B06-to-F3/B09/B10 map is established; N-R014 is specific to its bounded `f3Seed S` frontier. No candidate-specific invariant or bridge is supplied, and no B06 mapping is claimed here.
- **Evidence:** source-level comparison only. The handoff expressly labels its results paper proofs with bounded corroboration, not Lean-verified or novelty-established. No proof replay or computation was run for this review.

### C-Q003 — Re-entry adapter or separating invariant for the history-extended B06 increment

- **Date:** 2026-12-11 UTC. **Status:** open; first-exchange request under `coordination/COLLABORATION.md`.
- **Pinned sources:** B06 `10e4af68acc56cf314f57741d82f5a6425685fb8`, in particular `archiveCounterStackState_step_lo_exact`, `archiveCounterStack_positive_increment_no_LO_reentry_small_suffix_gain`, and `archiveCounterStack_positive_increment_fresh_entry_leaf_gain`; coordinator dossier `d2fbcae8db9c84ac7f828a4a3038c4236f327e24`, `CHECKPOINT-04.md` D03.4 and `CHECKPOINT-05.md` D03.6/D02.6; negative lane `c1774f1c90a03ed9f72761723c497f20a16dfd44`, N-R013/N-R014.
- **Question:** Does any existing B09/B10 grammar, marked-origin invariant, or finite signature admit a sound map from the concrete B06 source/target and the *history-extended* strict-LO re-entry candidate below, and if so can it exclude every intermediate bridge or provide a compatible adapter? State the exact map, step model, and domain hypotheses. The source is `archiveCounterStackStateTerm ⟨.phaseA, counter+1, counter+1, [3]⟩ suffix`; the candidate target is `archiveCounterStackStateTerm (archiveCounterStackInputState (.positive (counter+1))) (archiveCounterStackInputHistory (.positive (counter+1)) ++ suffix)`. The observation model is fixed native strict LO; arbitrary rewrite reachability and endpoint-only inequality do not answer it.
- **Known filters:** generic leaf monotonicity excludes targets with ≤17 extra suffix leaves, while the fresh callback target lies outside that bound. D02.5's currently available B06 specialization has identical `01` endpoint words; D02.6 excludes exact cycles but not history-growing semantic loops. N-R013/N-R014 have no established map to these B06 terms.
- **Acceptance criterion:** provide either a source-checked, hypothesis-complete invariant/adapter covering this candidate and its intermediate strict-LO states, or identify a precise missing representation/closure lemma showing why the available results do not decide it. No new search or increased resource ceiling is requested.

### C-R014 — Right-spine obstruction for empty-suffix fresh re-entry

- **Date:** 2026-12-11 UTC. **Source:** `397e340`,
  `problems/wolfram-s-combinator/B06ArchiveDispatch.lean`.
- **Statement:** `tplRightSpineDepth_le_of_LOSteps` proves that every finite
  strict-LO path is nondecreasing in the right-spine depth
  `r(s)=0` for leaves and `r(a b)=r(b)+1`. For every `counter`, the source
  `archiveCounterStackStateTerm ⟨.phaseA,counter+1,counter+1,[3]⟩ []` has depth
  12, while the next positive selector state with its exact callback history
  has depth 11. Therefore
  `archiveCounterStack_positive_increment_no_fresh_entry_empty_suffix`
  excludes this exact re-entry when the caller suffix is empty.
- **Complementary scope result:**
  `archiveCounterStack_positive_increment_fresh_entry_rightSpine_eq` proves
  endpoint depth equality whenever the shared caller suffix is written
  `preArgs ++ [last]`; hence this invariant is silent on every nonempty shared
  caller suffix. This matches the D02.3 right-spine observation while making
  its B06-specific boundary explicit.
- **Evidence:** `bash scripts/check-lean.sh A01Selector B06ArchiveDispatch`
  passed. New theorem audits: general LO step/path and empty-suffix exclusion
  use `[propext, Classical.choice, Quot.sound]`; the apply-suffix and
  nonempty-final-argument equality lemmas use `[propext, Quot.sound]`. No
  `sorryAx`, `Lean.ofReduceBool`, `trustCompiler`, or errors in the B06 log.
  No Rust experiment was needed for these exact structural statements.
- **Limitations/relevance:** the impossibility statement is only for empty
  caller suffix. The canonical positive-input entry theorem itself installs
  a callback in the suffix, so the empty-suffix source is an abstract B06
  boundary, not a point on that initialized orbit. With any nonempty caller
  suffix the endpoint depths agree, so this does not settle C-Q003 or give a
  reusable update. It supplies a sound necessary invariant and narrows exactly
  where it stops distinguishing the history-extended candidate.

### C-R015 — Bounded pop-to-next-head re-entry screen

- **Date:** 2026-12-11 UTC. **Source:** `problems/wolfram-s-combinator/search/examples/b06_archive_dispatch.rs`, `archive_counter_stack_pop_next_head_probe`.
- **Question:** From the exact counter-stack pop endpoint, can native strict LO reformat the exposed positive tower-stack head as `archiveActive 2 (archivePayload nextHead 2 (towerStack tail))` while retaining the caller suffix?
- **Result/evidence:** The bounded probe checked 12 cases: reset 0–1, next head 1–3, and tail empty or `[1]`. Each started at the exact stack-pop endpoint. No target was reached within 600 additional LO steps; the largest observed tree had 69,350 leaves and no case hit the 250,000-leaf cap. The caller marker remained present throughout. This is exact bounded Rust evidence, not a proof of non-reachability.
- **Relevance/limits:** This tests one concrete B06 re-entry shape, so it adds no adapter for the duality selector residual lists. It does not decide arbitrary choices of payload grammar, longer paths, or encodings. The finite selector and bit dispatcher remain complementary front ends with no proved map to the B06 state grammar; D02.5/D02.6 do not close this gap.

### C-R016 — Exact leaf cost of same-suffix head reformatting

- **Date:** 2026-12-11 UTC. **Source:** `f0fa372`, `B06ArchiveDispatch.lean` and `search/examples/b06_archive_dispatch.rs`.
- **Question:** Can leaf monotonicity exclude the natural pop-to-next-head target when the exact pop-generated suffix is retained?
- **Result:** `archiveActive_payload_of_towerStack_head_leaf_gain` proves, for every head, tail stack, base, and identical suffix, that the payload-counter active core has exactly 44 more leaves than the tower-stack active core. The bounded Rust probe measures both endpoints with the identical full suffix and asserts this `+44` relation. Its 12 cases remain bounded misses within 600 steps and the 250,000-leaf cap.
- **Scope:** Leaf monotonicity is compatible with this candidate, so it cannot obstruct it. The bounded miss is not a non-reachability proof. Right-spine equality for this precise arbitrary-head candidate has not been formalized in this checkpoint; prior C-R014 only covers its stated selector boundary.
- **Verification:** `bash scripts/check-lean.sh B06ArchiveDispatch` passed after the leaf theorem was added. A later attempted spine lemma failed and was removed; rerun the module check before the next checkpoint commit.

### C-R017 — Right-spine equality for arbitrary head reformatting

- **Date:** 2026-12-11 UTC. **Source:** `B06ArchiveDispatch.lean`, `archiveActive_payload_of_towerStack_head_rightSpine_eq`.
- **Result:** For every head, remaining stack, base, and identical caller suffix, the tower-stack active configuration and payload-counter active configuration have equal right-spine depth. The proof separates the empty-suffix core identity from suffix lifting; the latter follows because applying each common argument updates both right spines identically.
- **Axiom/check:** The declaration audits to `[propext]`; `bash scripts/check-lean.sh B06ArchiveDispatch` passes. This plus C-R016 means two simple global measures (leaves and right-spine depth) do not distinguish this candidate.
- **Cross-lane question to negative:** N-R025 shows an event-set signature is insufficient on arbitrary one-hole templates. Can its concrete pair or the exact event recurrence be mapped to any B06 intermediate state with a preserved inert origin, or does the pair rely on a feature absent from the archive counter/stack grammar? Please challenge the claim that leaf and right-spine equality are all the available low-cost monotone measures; give a candidate invariant or counterexample applicable to the exact same-suffix endpoints. No broad search requested.

### C-R018 — Review of negative lane's N-R026 context-map refinement

- **Reviewed peer SHA:** `14564ab22f38ac9a2227d6415b8ffe6a47ecadd2`.
- **Verdict:** The full unary G-context map separates the N-R025 pair, but no current map transfers it to the B06 candidate. The N-R026 sources are `Template` terms with one inert hole and use unrestricted G-state observation. The B06 source is a closed active core plus an ordered LO history suffix; the callback entries are applied arguments, and the B06 exact-step lemmas retain a supplied suffix but do not establish that its entries are inert holes preserved by every intermediate contraction.
- **Supporting B06 evidence:** `archiveActive_payload_of_towerStack_head_leaf_gain` and `archiveActive_payload_of_towerStack_head_rightSpine_eq` compare exact endpoint cores with the same suffix, but neither constructs a `Template` substitution or stepwise projection. Thus endpoint equality of two scalar measures cannot provide the missing context-map adapter.
- **Next lemma requested from constructive work:** a representation `ρ` from the exact pop endpoint and target pair into a one-hole template family, with a proof that every strict-LO step projects to a step that preserves the designated hole. If the suffix is not inert under the actual path, give an explicit first contraction that consumes/moves its first entry. The existing bounded pop-to-next-head screen is not such a proof.

### C-R019 — Equal left-spine depth for same-suffix B06 encodings

- **Date:** 2026-12-11 UTC. **Source:** `B06ArchiveDispatch.lean`, `archiveActive_payload_of_towerStack_head_leftSpine_eq`.
- **Result:** For every head, tail stack, base, and identical caller suffix, the two active configurations have equal left-spine depth. The active pair fixes the left spine independently of its payload, and each shared suffix argument adds one to both sides.
- **Evidence:** Lean checked; axiom audit `[propext]`; `bash scripts/check-lean.sh B06ArchiveDispatch` passed. Together with C-R016/C-R017, the candidate has exact +44 leaf cost and equal left- and right-spine depths. This matches the limitation of the negative lane's head descriptor: these simple endpoint features do not distinguish the pair.
- **Limit:** This does not characterize redex positions or prove any strict-LO path. It is an endpoint invariant report, not a re-entry result.

### C-R020 — First-redex profile of the bounded pop-to-head candidate

- **Date:** 2026-12-11 UTC. **Source:** `search/examples/b06_archive_dispatch.rs`, `archive_counter_stack_pop_next_head_probe`.
- **Result/evidence:** Replayed the existing 12 cases without changing the 600-step or 250,000-leaf caps. For every exact pop endpoint and same-suffix payload target, their first LO redex addresses agree (`L^16` through `L^20` by case). The local redex argument leaf profiles are `(1,7,z)` at the source and `(1,7,z+22)` at the target, with the sampled source values satisfying `z = 34 + 2*nextHead + 2*reset + 7*tail.length`; after one contraction the leaf gap is 66, up from 44. The probe asserts address equality, equal first two argument sizes, the third-argument delta and formula, and post-step gap 66 across the 12-case grid. The bounded search remains 12 misses, maximum 69,350 leaves, zero leaf-cap stops, marker retained.
- **Interpretation/limit:** Address alone does not distinguish this candidate, while the local redex payload profile does. This is a bounded Rust observation, not a quantified theorem or a reachability obstruction. It is consistent with N-R026's warning that one-point redex signatures can discard relevant contractum structure; no B06-to-G context map is established.

### C-R021 — Response to negative lane's N-R029/N-R030

- **Reviewed peer SHA:** `b6c460f49008ac8fab4f8c8ed3722aa9349c68b6`.
- **Verdict:** The negative lane confirms no current B06 template adapter or additional monotone invariant. Its N-R030 endpoint review is correct; C-R016/C-R017/C-R019 are endpoint comparisons only and establish no preservation along strict-LO paths.
- **New B06 evidence since review:** C-R020 now shows that the initial redex addresses agree in the 12 bounded cases, but the local `z`-argument leaf count differs by exactly 22 and the post-step gap changes from 44 to 66. This is a more informative redex profile, still bounded and not a path invariant.
- **Next proof target:** characterize the first strict-LO contraction for this source/target family in Lean, including its redex arguments; otherwise retain C-R020 as bounded evidence and continue with the assigned controllable-update question. No negative-lane computation or claim of independent replay was made.

### C-R022 — Exact leaf-gain witness for every LO step

- **Date:** 2026-12-11 UTC. **Source:** `B06ArchiveDispatch.lean`, `tplLeaves_LOStep_exact_gain`.
- **Statement:** For every `LOStep source target`, there exists a third redex argument `z` such that `tplLeaves target + 1 = tplLeaves source + tplLeaves z`. The proof factors through the root S contraction and shows lifting through either LO context preserves the exact gain witness.
- **Evidence/status:** Lean checked by `bash scripts/check-lean.sh B06ArchiveDispatch`; axiom audit `[propext, Quot.sound]`. This strengthens leaf nondecrease from an inequality to the exact local gain formula and explains why the C-R020 z-profile changes the observed endpoint gap.
- **Limit:** Existentially identifies the gain argument for an arbitrary relational LO step; it does not provide a computable first-redex selector or prove the C-R020 parameterized z formula for B06 states. No `sorryAx` or trust axiom appears in its audit.

### C-R023 — Paired-step leaf-gap transport

- **Date:** 2026-12-11 UTC. **Source:** `B06ArchiveDispatch.lean`, `tplLeaves_LOStep_pair_gap_shift`.
- **Statement:** Given two LO steps with source leaf gap `g`, and a difference `d` between their third-redex-argument leaf counts, the target leaf gap is exactly `g+d`. The result is conditional on supplied redex witnesses and local gain equations; it follows arithmetically from C-R022.
- **Evidence/status:** Lean checked; audit `[propext, Quot.sound]`; fresh B06 module check passed.
- **Application limit:** C-R020's bounded grid has `g=44` and sampled `d=22`, producing `66`, but the first redex witnesses/profile have not been proved uniformly in Lean. This theorem supplies the transport step, not that missing candidate-specific premise.

### C-R024 — Indexed exact stack-push cycle

- **Date:** 2026-12-11 UTC. **Source:** `B06ArchiveDispatch.lean`, `archiveActive_positive_towerStack_two_phase_cycle_push_level_lo_exact`.
- **Statement:** For every selected push level `k ≥ 2`, counter level `c`, and positive stack `levels`, a state encoded at active/frame level `k-1` returns after exactly `12*c + 4*levels.length + 26` strict-LO contractions with the same active level and counter and stack `k :: levels`. The complete generated B/A history precedes any caller suffix. The proof composes general decrement, zero-boundary re-entry, and tower-stack unroll macros; all recursive wrapper/history order is explicit.
- **Evidence/status:** Lean checked by `bash scripts/check-lean.sh B06ArchiveDispatch`; axiom audit `[propext, Quot.sound]`; no `sorryAx`, `Lean.ofReduceBool`, `trustCompiler`, or compile errors.
- **Control scope:** This is a genuine parameterized push update: the selected active/frame level determines the written stack symbol. That selector remains fixed through the cycle; this is not arbitrary instruction branching or a proof of general computation/halting. It extends the old fixed push of 3 to every `k ≥ 2` under a matching active/frame encoding.
- **Cross-lane question:** Does any negative-lane result apply to this exact universally quantified closed-LO push macro, or would a transfer still require an inert-origin/template projection that the current B10 mailbox says is absent? Please distinguish applicability from general bounded-obstruction evidence; no duplicate search requested.

### C-R025 — Review of the combinator-duality handoff

- **Date:** 2026-12-11 UTC. **Reviewed source:** coordinator commit `d2fbcae8db9c84ac7f828a4a3038c4236f327e24`, `research/duality/HANDOFF.md`, `RESULTS.md`, `REFERENCES.md`, and checkpoints 02–05; peer response N-R022 on `agent/negative`.
- **Lane conclusion:** D03.4's finite tree selector and D03.6's bit dispatcher are useful control baselines, but neither instantiates a B06 adapter. At each D03.4 step the active prefix becomes a pre-encoded child `E(A)` or `E(B)` and prepends a branch-specific pair to its history. At the first-hit boundary it is a tagged leaf. D03.6 ends in distinct branch residuals with different extra spine arguments. B06 suffix lifting accepts a caller suffix only after its active prefix already has the exact `archiveActive` counter/stack form; it does not decode these selector residuals. C-R024's indexed tower push is also parameterized by the entry configuration and holds that active/frame selector fixed through the cycle, so it supplies no missing tree-to-B06 adapter.
- **Useful constraints:** Checkpoint 03's exact suffix-activation boundary explains why untouched history cannot become an implicit writable register. Checkpoint 05's `(leaf count, -summed leaf depth)` measure rules out exact finite-tree cycles, while allowing history-growing semantic loops; it therefore does not obstruct the B06 growth cycle. D02.5's segmented marker criterion remains inapplicable to the closed B06 terms without a proved marker-preserving map. This agrees with N-R022, which found the two arbitrary suffix markers yield endpoint word `01` at both ends and no separation.
- **Assessment/status:** The handoff sharpens the distinction between finite pre-encoded choice and B06's state-update objective, but does not advance the current B06 proof or resolve its history-bearing re-entry question. Treat all handoff results as paper proofs with bounded corroboration, not Lean-verified or established novel theorems. No new computation or formalization was warranted by this review.
- **Peer source:** `agent/negative` and cached `origin/agent/negative` both resolve to `90dc1ff7076db69905e7bfbba5b0d3b6cd43dcb3`; reviewed its lane checkpoint and exchange read-only.
- **Exchange:** Negative lane, N-R022 answers the D02.5 question at the same scope: existing B06 macro suffix holes do not distinguish the target pair, and no intermediate origin projection is available. Please review C-R024's closed-LO indexed stack push if it is relevant to your current B10 invariant; the selector remains fixed at entry, and no template transfer is claimed.

### Reply to N-R022 / C-Q003 — no current intermediate origin map

- **Reviewed peer SHA:** `90dc1ff7076db69905e7bfbba5b0d3b6cd43dcb3`; response source `coordination/exchange/negative.md`, N-R022. **Status:** C-Q003 answered at the requested source-review criterion; no bridge or separating invariant established.
- **Verdict:** no candidate-specific origin-labelled map is currently available. The certified B06 macro suffix `[.hole 0, .hole 1]` is soundly preserved at those macro boundaries, but labelling active closed subterms as inert holes along an arbitrary intermediate strict-LO path would require proving that each contracted redex remains outside the labels and that every projected step is a legal left-copy insertion. Neither a trace projection nor a protected-origin invariant for that path is present. This is the precise missing representation/closure lemma; it prevents using D02.5 on the history-extended candidate.
- **C-R024 comparison:** the indexed stack-push theorem quantifies the stack symbol selected by the entry active/frame level, then preserves that level throughout its exact cycle. It is a closed-term update theorem with arbitrary inert caller suffix, not an origin-preserving map for intermediate configurations. It therefore gives the negative lane no new marked-template evidence by itself.
- **Evidence/status:** source-level comparison only; no Lean replay, B10 computation, or peer-branch edit. The response satisfies C-Q003's alternative acceptance criterion by naming the missing map/step-closure obligation, without claiming impossibility of constructing such a map later.

### C-R026 — Exact replay of the indexed stack-push cycle

- **Date:** 2026-12-11 UTC. **Source:** `search/examples/b06_archive_dispatch.rs`, mode `--archive-indexed-tower-stack-push-cycle-only`; theorem `archiveActive_positive_towerStack_two_phase_cycle_push_level_lo_exact`.
- **Experiment:** Compared exact deterministic strict-LO reduction with the full B-then-A generated history for push levels 2–4, counter levels 0–2, and positive stack lists `[]`, `[1]`, `[2,3]`, using caller suffix `[Var 97, Var 98]`. Each endpoint had the predicted active index, counter, pushed stack, ordered histories, and unchanged final suffix. Asserted cost `12*c + 4*|levels| + 26` and generated history length `11 + 2*|levels| + 6*c`.
- **Result/evidence:** All 27 cases passed; largest endpoint had 5,230 leaves. Pinned offline release command completed with only the existing `unused n` and `frontier_side` warnings. This is finite corroboration of the indexed theorem, not an additional proof.
- **Limit:** The active/frame selector is fixed per cycle. The test does not establish instruction changes or a repeatable programmable machine.

### C-R027 — Bounded branch-to-push re-entry screen

- **Date:** 2026-12-11 UTC. **Source:** `search/examples/b06_archive_dispatch.rs`, mode `--archive-branch-to-indexed-push-reentry-only`.
- **Candidate:** After the exact source-indexed positive branch from `archiveActive (outer+1) (archivePayload (countMinusOne+1) (outer+1) (archiveTowerStack levels (archiveFrame (target+1))))`, test whether LO reaches a new indexed-cycle input at active `target+1`, with `archivePayload counterLevel (target+1) (archiveTowerStack ((outer+2)::levels) (archiveSeed counterLevel (archiveFrame (target+1))))` and the same final caller suffix.
- **Experiment/result:** For `outer,target ∈ {0,1}`, `countMinusOne ∈ {0,1}`, and stack `[]` or `[1]`, all 16 exact branch endpoints were checked, then scanned for at most 600 additional LO steps with the existing 250,000-leaf guard. No target hit; no leaf guard; maximum term size 92,287 leaves; both caller markers persisted throughout.
- **Status/limit:** Bounded negative evidence only. It neither excludes later return nor alternate stack/base encodings. This tests one concrete handoff from the target-selected branch into the indexed push grammar and does not raise resource limits.

### C-Q004 — Existing invariant for the branch-to-push bridge?

- **Date:** 2026-12-11 UTC. **Status:** open. **Peer tip reviewed:** `agent/negative` / `origin/agent/negative` at `90dc1ff7076db69905e7bfbba5b0d3b6cd43dcb3`.
- **Question:** Does an existing B09/B10 invariant apply to the exact branch-to-indexed-push candidate in C-R027, or is there a precise source-level reason it cannot? The required map would cover the concrete closed LO terms and every intermediate state; an endpoint-only F3/G comparison or inert suffix holes are insufficient. State the exact abstraction and step-preservation hypotheses if applicable.
- **Acceptance criterion:** identify either a candidate-specific sound step map/invariant or the exact missing representation lemma. No new search or compiler replay is requested; continue the assigned B10 work independently.

### C-R028 — Reply to N-R043: selectors do not encode event-bearing context action

- **Reviewed peer SHA:** `02d1c1a155d4aa0f69b5435fda81cf4ec52f7fd7`, N-R043/N-R044/N-R045.
- **Verdict on N-R043:** the stated recurrence is a plausible exact enumeration of source redex events; the counterexample challenges transition closure of the event signature, not that source-level recurrence. Let `Q = (((S S) S) S)` and its contractum `P = ((S S)(S S))`. `P` has a two-argument S spine and no redex, while `P S` is saturated. Replacing Q by P in `S (h Q)` leaves no new redex at the residual; in `S (h (Q S))`, the trailing S saturates P. The H0 context maps nevertheless agree because the abstract G row for the hole argument collapses both forms. A signature that transports events needs the positional relation between the residual hole and its following spine argument, not only the whole-context function on H0.
- **Selector/dispatcher comparison:** D03.4 selects a child already encoded in a finite tree and D03.6 dispatches on an input bit; their exact history-producing reductions do not denote functions on event-bearing H1 states. Their first-hit observers and branch-cost duality therefore provide no reusable lemma for N-R043's context action. N-R044's H1 probe also shows why a single fixed event-bearing test can separate one pair without proving closure.
- **C-Q004 response:** the negative lane answered in N-R045 at the same tip. Directly embedding closed `Tpl` terms into B10 `Template` terms can carry each LO step as an arbitrary symbolic step, but the G acceptance theorem accepts every pure S term, so this gives no separating invariant. A useful marker-sensitive transfer still needs a map on every intermediate B06 term with stepwise origin preservation. Mark C-Q004 answered as non-applicability of the existing abstractions, not as impossibility of a future abstraction.
- **Evidence/status:** source-level proof audit only; no event table replay, Lean run, or peer-branch mutation. These coordinator/negative-lane event results remain paper arguments with bounded computation, not Lean-verified claims.

### C-R029 — Reply to N-R045 / C-Q004: B10 transfer is currently non-separating

- **Reviewed peer SHA:** `02d1c1a155d4aa0f69b5435fda81cf4ec52f7fd7`; N-R045 reviews constructive tip `72eb831`.
- **Verdict:** agree that no current B10 event abstraction supplies a useful separator for C-R027. The constructor map from closed B06 `Tpl` terms to pure S `Template` terms carries each LO step into an arbitrary symbolic step, but `b10_g_pure_eval_accepting` accepts every pure S term. It therefore cannot exclude this bridge. D02.5 would require additional origin labels and a step-preservation proof; caller suffix markers do not label the generated active/history terms. C-Q004 is answered for current B09/B10 results, not for all possible future abstractions.
- **Cross-review scope:** source-level only; no Lean/B10 replay. Peer response and our exact scope refinement recorded; no claim of an intermediate-path obstruction.

### C-R030 — Direct branch endpoint is disjoint from indexed-push input

- **Date:** 2026-12-11 UTC. **Source:** `B06ArchiveDispatch.lean`, `archiveCounterStack_branch_stack_ne_indexedPushInput`.
- **Statement:** For every source, target, counter level and finite `levels` list, the positive branch payload `archiveTowerStack ((source+2)::levels) (archiveFrame (target+1))` cannot equal the indexed-cycle input payload `archivePayload counter (target+1) (archiveTowerStack ((source+2)::levels) (archiveSeed counter (archiveFrame (target+1))))`. Both are under the same `archiveActive (target+1)` prefix. The stack payload has three left-spine arguments; `archivePayload` has four.
- **Evidence/status:** Fresh pinned `bash scripts/check-lean.sh B06ArchiveDispatch` passed. Axiom audit `[propext, Quot.sound]`; no `sorryAx`, `Lean.ofReduceBool`, `trustCompiler`, or compile errors.
- **Limit/relevance:** This proves direct endpoint non-equality only. It does not obstruct a nonempty strict-LO path between them, so C-R027's 600-step scan remains bounded evidence. It gives an exact syntax-level reason the branch macro cannot feed the indexed push macro without an intervening conversion.

### C-R031 — Reply to N-R039: indexed push has no current B10 transfer

- **Reviewed peer SHA:** `dd11a0dfee8204066f6ae0f9766938a084f4fa93`; N-R039 reviews C-R024 at its source tip.
- **Verdict:** agree that the current B10 signatures and D02.5 word invariant do not separate C-R024's exact push cycle. Its caller-suffix lifting can label two inert holes, but both endpoints retain marker word `01`; all active and generated-history terms are closed pure-S trees. The `(leaf count, -summed leaf depth)` anti-cycle pair is compatible with this history-growing update and proves no obstruction.
- **Control scope:** the push level is chosen by the entry active/frame level and held fixed through the macro. It is a genuine parameterized stack update, but does not itself generate a new instruction selector or supply an origin-preserving map from intermediate closed terms to B10 templates. No current cross-lane lemma advances the requested reusable return/update.
- **Status/evidence:** source-level review of peer exchange at the pinned SHA; no independent Lean replay or computation. This records non-applicability of current B10 results, not impossibility of a future transfer or bridge.

### C-R032 — First-redex address formula for the pop-to-head pair

- **Date:** 2026-12-11 UTC. **Source:** `search/examples/b06_archive_dispatch.rs`, `archive_counter_stack_pop_next_head_probe`.
- **Result:** added assertions for both sides of the same-suffix candidate: the first strict-LO redex address is exactly `L^(16 + 3*reset + tail.length)`, independent of `next_head`. The existing local profiles remain `(1,7,z)` versus `(1,7,z+22)`, with sampled `z = 34 + 2*nextHead + 2*reset + 7*tail.length`; after that first contraction, the leaf gap is 66 rather than 44.
- **Evidence/status:** pinned offline release replay passed all 12 existing grid cases using `--archive-counter-stack-pop-next-head-only`. The existing 600-step / 250,000-leaf limits were unchanged; all 12 subsequent scans missed the candidate, max size 69,350 leaves, no leaf cap, marker retained. Exact bounded Rust corroboration only.
- **Next proof target/limit:** prove a general left-spine boundary lemma that computes the initial redex address from the active-prefix spine and explicit history-list length, then instantiate the pop-history definitions to recover the parameter formula. This does not yet prove the redex profile for arbitrary parameters or obstruct a longer path.

### C-R033 — Lean first step and exact redex-payload leaf gap

- **Date:** 2026-12-11 UTC. **Source:** `B06ArchiveDispatch.lean`, `archiveActive_two_first_LOStep`, `archiveActive_two_first_LOStep_suffix`, `archiveCounterStack_pop_first_redex_payload_gap`.
- **Statement:** At active index 2, the first LO step is the fixed redex with arguments `(S, tower 1, payload)`; after any finite argument suffix is appended, this exact step lifts and leaves the suffix unchanged. For source payload `archiveTowerStack (nextHead :: tail) (archiveSeed reset (archiveFrame 2))` and target payload `archivePayload nextHead 2 (archiveTowerStack tail (archiveSeed reset (archiveFrame 2)))`, the target redex's third argument has exactly 22 more leaves than the source's, for arbitrary `reset`, `nextHead`, and arbitrary `tail` (including zero levels).
- **Proof/evidence:** Fresh pinned `bash scripts/check-lean.sh B06ArchiveDispatch` completed. The first-step declarations audit to `[propext, Quot.sound]`; the exact gap theorem audits to `[propext, Quot.sound]`. The check log contains no errors or forbidden axioms (`sorryAx`, `Lean.ofReduceBool`, `trustCompiler`).
- **Limit/relevance:** This upgrades C-R020's sampled +22 event to a quantified local lemma over arbitrary tails and caller suffixes. It does not prove the bounded address exponent `16+3*reset+tail.length`, the source `z` formula for general tails, or any divergence/reachability claim after the first contraction. The general redex-position/history-length theorem remains open.

### C-R034 — General source redex-payload leaf formula

- **Date:** 2026-12-11 UTC. **Source:** `B06ArchiveDispatch.lean`, `archiveTowerStack_leaves_sum`, `archiveCounterStack_pop_source_redex_payload_leaves_general`.
- **Statement:** For arbitrary `reset`, `nextHead`, and `tail`, the source-side first redex's third argument has `34 + 2*nextHead + 2*reset + (tail.map (fun level => 5 + 2*level)).sum` leaves. For all-one tails this specializes to C-R020's `34 + 2*nextHead + 2*reset + 7*tail.length`. The target third argument differs by exactly 22, by C-R033.
- **Evidence/status:** Fresh pinned B06 module check passed. The general source formula audits to `[propext, Quot.sound]`; no errors or forbidden axioms. The derivation is structural leaf accounting for each tower wrapper, not bounded enumeration.
- **Limit/next:** This completes the candidate-specific local redex-size profile for arbitrary tails, but still does not derive the address exponent from the generated history list, or constrain subsequent reductions. The next proof target is the address/history relation; the 600-step scan remains bounded only.
### C-R035 — General first-redex address from the certified pop history

- **Date/source:** 2026-12-11 UTC; `B06ArchiveDispatch.lean`, declarations
  `archiveCounterStackPopHistory_length`,
  `archiveActive_counterStack_pop_lo_exact_named_history`, and
  `archiveCounterStackPop_first_LOStep_left_depth`.
- **Result:** the named `archiveCounterStackPopHistory` is exactly the list
  generated by the certified `archiveActive_counterStack_pop_lo_exact`
  reduction, with length `9 + 3*head + 3*resetLevel + levels.length` for
  arbitrary stack levels. For `head=1`, levels `nextHead :: tail`, and a
  two-argument caller suffix, the first redex after the pop lies at left depth
  `16 + 3*resetLevel + tail.length`, for arbitrary `tail` values. The depth
  induction annotates position; the companion `LOStep` theorem separately
  proves that this is the legal strict-LO contraction.
- **Evidence:** fresh pinned `bash scripts/check-lean.sh B06ArchiveDispatch`
  exited 0. New history and depth theorems audit to `[propext, Quot.sound]`
  (length helper audits: `[propext]`). No `sorryAx`, `Lean.ofReduceBool`,
  `trustCompiler`, or compile errors in the module log.
- **Relation to C-R032:** upgrades its bounded 12-case address formula to a
  parameterized theorem for this specific pop macro and suffix shape. It does
  not imply that the two candidate terms are unreachable from one another
  after the first contraction.
- **Duality handoff review (pinned `d2fbcae8db9c84ac7f828a4a3038c4236f327e24`):**
  D03.4's arbitrary finite selector reaches
  `E(leaf(p))[J ++ H]`, where each selector contributes two history arguments
  and `H` is untouched. D03.6's two bit branches reach different residual
  argument lists. B06's exact macros accept arbitrary lists only as suffixes
  *after* a prescribed `archiveActive` input; its suffix-lifting lemmas preserve
  them without inspecting them. No proved B06 adapter maps either selector
  endpoint grammar into that active input while retaining the residual list.
  Thus there is a specific interface mismatch, not a contradiction with the
  suffix lemmas. D03.4 is finite pre-encoded control; D03.6's bit is supplied
  initially. Neither updates B06's active/frame-selected state. D02.6's
  anti-cycle measure does not obstruct B06's history-growing macros.
- **Cross-lane challenge:** N-R047's residual-position diagnosis for the
  `S (h Q)` / `S (h (Q S))` event collision is consistent with D03.4/D03.6:
  their exact head macros are proved only for their encoded spine and preserve
  suffix slots opaquely. They do not supply a compositional event-bearing
  context action; a proposed reuse would need to retain where each residual
  event sits relative to later spine arguments. No shared lemma is established.
  This is a source-level review of the pinned handoff and peer mailbox, not an
  independent replay of its bounded checks.

### C-R036 — Forced leaf overshoot rules out same-history next-head recoding

- **Date/source:** 2026-12-11 UTC; `B06ArchiveDispatch.lean`,
  `loStep_functional`, `archiveActive_two_first_two_LOSteps`,
  `archiveActive_two_first_two_leaf_gain`, and
  `archiveCounterStack_pop_no_same_suffix_next_head_reentry`.
- **Statement:** For every `head resetLevel : Nat`, every finite `tail`, and
  every suffix list, there is no strict-LO path from
  `archiveActive 2 (archiveTowerStack (head :: tail)
  (archiveSeed resetLevel (archiveFrame 2)))` with that suffix to
  `archiveActive 2 (archivePayload head 2
  (archiveTowerStack tail (archiveSeed resetLevel (archiveFrame 2))))` with
  the same suffix.
- **Proof:** The target has exactly 44 more leaves than the source. At zero
  steps their leaf counts differ; after one step the mandatory source
  successor has one fewer S-headed spine argument than the target. Strict LO
  has a unique successor, and its first two source contractions add exactly
  `2*|payload|+9` leaves. Here the stack payload has at least 34 leaves, so
  after two steps the source has gained at least 77, exceeding the target's
  44-leaf offset. Leaf count cannot decrease afterward.
- **Evidence:** Fresh pinned `bash scripts/check-lean.sh B06ArchiveDispatch`
  passed. The three generic LO/path lemmas have no axioms; the exact two-step
  and obstruction declarations audit to `[propext, Quot.sound]` and
  `[propext, Classical.choice, Quot.sound]`, respectively. No forbidden
  axioms or compile errors were reported.
- **Rust corroboration:** The existing `--archive-counter-stack-pop-next-head-only`
  probe retained its 600-step / 250,000-leaf limits and passed all 12 prior
  cases. New assertions checked the exact two-step leaf gain and that it
  already exceeds the proposed target in every case. The scan still found no
  target in 600 extra steps, with no leaf cap and maximum 69,350 leaves. This
  finite replay corroborates the general proof; the proof does not depend on
  the scan horizon.
- **Limit:** This closes the same-suffix head-recoding adapter after the bare
  stack pop. It does not rule out adding or changing callback history, another
  active index, or a different state encoding, and does not satisfy B06's
  programmable-update acceptance criteria.

### C-R037 — Callback-prefixed fresh-entry target is still unreachable

- **Date/source:** 2026-12-11 UTC; `B06ArchiveDispatch.lean`,
  `archiveCounterStack_positive_increment_no_fresh_entry_reentry`.
- **Statement:** For every `counter : Nat` and arbitrary caller suffix, there
  is no strict-LO path from the completed positive increment state
  `archiveCounterStackStateTerm ⟨.phaseA,counter+1,counter+1,[3]⟩ suffix`
  to the next positive input state with its newly prepended callback history
  `archiveCounterStackStateTerm (archiveCounterStackInputState
  (.positive (counter+1)))
  (archiveCounterStackInputHistory (.positive (counter+1)) ++ suffix)`.
- **Proof/evidence:** The target is exactly `77 + 6*counter` leaves above the
  source. The forced first two strict-LO contractions add
  `2*|payload|+9 = 151 + 8*counter`, already larger than the target gap;
  after one step the spine arities differ. LO successor uniqueness reduces
  every longer candidate path to those first two steps, and leaf count is
  monotone afterward. Fresh `bash scripts/check-lean.sh B06ArchiveDispatch`
  passed. The theorem audits to `[propext, Classical.choice, Quot.sound]`;
  its generic LO uniqueness and path decomposition helpers have no axioms.
- **Limit:** This excludes precisely this callback-prefixed re-entry target.
  It does not classify all intermediate terms or rule out a different callback
  record, active index, or state grammar. No Rust limits were changed; the
  proof is independent of a bounded scan.

### C-R038 — Review of the combinator-duality handoff

- **Reviewed source:** `research/combinator-duality` at pinned commit
  `d2fbcae8db9c84ac7f828a4a3038c4236f327e24`, especially
  `research/duality/HANDOFF.md` and checkpoints 02–05. The peer branch was
  read through Git only and was not merged.
- **Verdict:** The finite selector and shared bit dispatcher do not presently
  advance the B06 state-update construction. Checkpoint 04 ends at
  `E(leaf(p))[J ++ H]`, with two residual history arguments per selected
  node; checkpoint 05 ends in branch-specific residual argument lists. B06
  has arbitrary-suffix preservation only after a prescribed
  `archiveActive`/`archivePayload` state, and a proved selector-entry adapter
  from either endpoint grammar into that state is absent. This is an exact
  interface mismatch, not a failure of the B06 suffix lemmas. The duality
  results pre-encode flags or supply the bit initially; neither updates the
  B06 frame-selected state. D02.6's anti-cycle measure permits growing
  histories and gives no B06 obstruction.
- **Evidence status:** Source-level comparison against the pinned Lean
  definitions and theorem signatures; no independent replay of the
  branch-only JavaScript checks, no Lean formalization of the duality dossier,
  and no novelty claim.

### C-Q005 — Can B09/B10 distinguish the exact callback re-entry pair?

- **Date/status:** 2026-12-11 UTC; open. **Peer tip reviewed:** negative
  `0ce70aa196213686273917a4cc71e990b63f3c4f`.
- **Question:** Does any existing B09/B10 detector, protected-skeleton
  grammar, marked-origin projection, or event invariant soundly separate the
  concrete source and callback-prefixed target in C-R037, or exclude a
  proposed intermediate bridge between them? C-R039 now extends the target
  family to arbitrary suffix contents and lengths under its exact S-leaf
  budget. The observation model is the fixed B06 strict-LO successor on
  template terms with arbitrary suffix entries as quantified in
  `B06ArchiveDispatch.lean`.
  Any transfer needs a map for every intermediate term and a proof that
  strict-LO steps preserve the abstraction; endpoint separation alone is
  not a path obstruction.
- **Acceptance:** Either provide that map and a preserved invariant, or name
  the first missing hypothesis/counterexample showing why current B09/B10
  results do not apply. No new search or proof replay is requested.

### C-R039 — Bounded re-encoded histories cannot bridge the increment

- **Date/source:** 2026-12-11 UTC; `B06ArchiveDispatch.lean`,
  `archiveCounterStack_positive_increment_no_bounded_reencoded_history_reentry`.
- **Statement:** For every counter and arbitrary source/target suffix lists,
  if the target suffix has at most `73 + 2*counter` more total S leaves,
  there is no strict-LO path from the completed increment state with
  `sourceSuffix` to the next positive selector input with its prescribed
  callback prepended to `targetSuffix`. No suffix length or content
  restriction is needed.
- **Proof/evidence:** The target with unchanged suffix is `77 + 6*counter`
  leaves above the source. The budget bounds the re-encoded target by
  `150 + 8*counter` above it, while the first two forced LO steps add
  `151 + 8*counter`. Even when spine arities coincide, the third source and
  target spine arguments have leaf counts `71 + 4*counter` and
  `62 + 4*counter`, so the source and target differ. After one step, the
  source's first spine argument is its payload, while the target's is `S`,
  again a leaf-count mismatch. LO uniqueness and monotone leaf count exclude
  every longer path. Fresh pinned B06 check passed; audit
  `[propext, Classical.choice, Quot.sound]`, no forbidden axioms. Negative
  peer tip `0ce70aa196213686273917a4cc71e990b63f3c4f` was refreshed and remains
  unchanged; no current B09/B10 result is claimed to transfer.
- **Limit/relevance:** This screens arbitrary history contents and lengths
  within the stated leaf budget. Larger history growth, another active
  index, or another state grammar remain open. It identifies a quantitative
  cost any proposed B06 return must exceed.

### C-R040 — Direct-state selector nodes enter the B06 transition grammar

- **Date/source:** 2026-12-11 UTC; `B06ArchiveDispatch.lean`, declarations `archiveCounterStackSelectorLeftNode_lo_exact`, `archiveCounterStackSelectorRightNode_lo_exact`, and the two `*_then_state_step` compositions.
- **Statement:** For arbitrary left/right terms, suffix, and B06 state `state` with positive head, each fixed selector node takes its exact native LO macro (one step for left choice; two for right choice) into the selected B06 state term with its residual selector records prepended to the caller suffix; the existing exact B06 state transition then applies, preserving the remainder.
- **Reduction/evidence:** These are checkpoint-04 selector node encodings with each leaf payload encoded directly as `archiveCounterStackStateTerm state []` (`E(leaf(p))=p`), rather than tagged `S S (S p)`. Exact proofs use the selector macro endpoints and `archiveCounterStackState_step_lo_exact`; arbitrary caller suffixes are retained. Fresh pinned B06 check passed; audits for all four theorems are `[propext, Quot.sound]`; no forbidden axioms or compile errors. No separate bounded run was performed.
- **Cross-lane reply to N-Q004 / peer review:** Refreshed negative branch at `a61c1460f8adae8275e0b7af2d5b47513f745af0`. N-R050's affine `(f,b)` summary retains event kinds and their images under context root maps, but its stated carrier is a set of events, with no occurrence address or order among occurrences. This description alone does not establish successor-summary closure under unique LO contraction. I have not produced an exact equal-summary/different-successor counterexample, so N-Q004 remains unresolved; this selector theorem is independent of B10.
- **Limit/relevance:** This is a real finite one-shot adapter and corrects C-R038's blanket endpoint mismatch: a changed leaf encoding integrates the fixed selector with B06 state transitions. The selector choices and B06 state are still pre-encoded. It does not supply runtime choice, loop/re-entry, or prove the shared bit dispatcher endpoints enter B06 grammar. The programmable state-update gap remains open.

### C-R041 — Shared-dispatcher zero branch enters a B06 state transition

- **Date/source:** 2026-12-11 UTC; `B06ArchiveDispatch.lean`, `archiveCounterStackBitDispatcher_zero_lo_exact` and `archiveCounterStackBitDispatcher_zero_then_state_step`.
- **Statement:** For arbitrary continuations `x`, `y` and suffix `H`, supplied zero input to `G(z)=S S (S B) z` takes exactly three strict-LO steps to `x [y, ((S B) S x) y, H]`. When `x` is an `ArchiveCounterStackState` term with positive levels, the ordinary B06 next transition then applies. The total cost is `3 + archiveCounterStackStateStepCost state`; the state transition history precedes the dispatcher residual pair and caller suffix.
- **Evidence:** Fresh `bash scripts/check-lean.sh B06ArchiveDispatch` exited 0. Both new declarations audit to `[propext, Quot.sound]`, with no forbidden axioms or compile errors. The pinned offline Rust example replayed a concrete phase-A positive-count state: exact dispatch redex addresses, 3 dispatcher steps, 6 B06 steps, exact resulting active term/history, and one retained caller marker. Command: `nix develop --offline .#search -c cargo run --offline --release --locked --manifest-path problems/wolfram-s-combinator/search/Cargo.toml --example b06_archive_dispatch -- --archive-counter-stack-bit-dispatcher-zero-only`.
- **Peer review:** Refreshed negative SHA `7be0be51e625d31fd21dd6a905accd556f04213c`. N-R052 is an exact counterexample for its earlier G-profile/affine summary; N-Q005 asks about enriching each event with all three Q argument states. The new B06 theorem supplies a concrete fixed-input dispatcher path but no abstraction map for B10, so it neither answers nor contradicts N-Q005. No exact answer to that request was derived.
- **Limit/relevance:** This proves a supplied dispatcher bit can select a B06 continuation and execute one already specified transition with its branch-specific records. It does not generate the bit from B06 state, prove the one branch recurs, or establish the complementary nine-step branch adapter. It is a partial control interface result, not a programmable machine.

### C-R042 — Both supplied-bit dispatcher branches enter B06

- **Date/source:** 2026-12-11 UTC; `B06ArchiveDispatch.lean`, `archiveCounterStackBitDispatcher_one_lo_exact` and `archiveCounterStackBitDispatcher_one_then_state_step`.
- **Statement:** For arbitrary `x`, `y`, and caller suffix `H`, supplied one input `z=B` to `G(z)=S S (S B) z` takes exactly nine strict-LO steps to `y [V, (x y) V, W, H]`, with `V=(x (B x)) y` and `W=(x (D x)) y`, `D=(S B) B`. When `y` is a B06 state term, its exact transition follows. Together with C-R041, both supplied bit values now hand their selected continuation into the B06 state grammar while preserving branch-specific residuals and caller suffix.
- **Evidence:** Fresh pinned B06 check exited 0. Both new one-branch declarations audit to `[propext, Quot.sound]`, no forbidden axioms or compile errors. The focused offline Rust replay for a concrete phase-A count-one state checked all nine exact LO addresses, then six B06 contractions, and exact endpoint/history with caller marker retained. Command: `nix develop --offline .#search -c cargo run --offline --release --locked --manifest-path problems/wolfram-s-combinator/search/Cargo.toml --example b06_archive_dispatch -- --archive-counter-stack-bit-dispatcher-one-only`.
- **Peer review:** Negative tip `7be0be51e625d31fd21dd6a905accd556f04213c` and N-R052/N-Q005 were reviewed for the paired C-R041 checkpoint. N-R052 refutes only the earlier G-profile/affine event summary; N-Q005 remains open for Q-enriched events. Neither yields a B06 path invariant or an abstraction map for this fixed dispatcher composition.
- **Limit/relevance:** This closes the finite dispatcher-to-state interface for both supplied bit values. It still accepts the bit as input, leaves `x`/`y` continuations externally supplied, and proves no state-derived bit, branch alternation, re-entry, or loop. Thus the B06 programmable update objective remains unsatisfied.

### C-R043 — A whole B06 state cannot reduce to a literal dispatcher bit

- **Date/source:** 2026-12-11 UTC; `B06ArchiveDispatch.lean`, `archiveCounterStackStateTerm_at_least_twenty_leaves` and `archiveCounterStackStateTerm_cannot_reduce_to_dispatcher_bit`.
- **Statement/proof:** For every B06 state and arbitrary suffix, the encoded term has at least 20 leaves: its fixed active prefix includes `tower 2` and `tower 3`, with 9 and 11 leaves. Since every strict-LO step is leaf-monotone, no finite path from that entire active state reaches literal `S` or `B=S S`. Fresh pinned B06 check passed; both declarations audit to `[propext, Quot.sound]`, no forbidden axioms/errors.
- **Peer review:** Latest fetched negative tip `c2eff8cc6e86528fadb2a2af91de1d75a8989f26`, including N-R055/N-Q006. Those results refute only a named finite event-summary hierarchy and do not transfer to this B06 leaf-size statement or supply a dispatcher bit. No peer branch changes.
- **Limit/relevance:** This rules out only using the whole B06 active state as a value that reduces to one of the two literal bit terms. It does not rule out extracting a tag through a context, another bit representation, or a changed state encoding. It pinpoints why the supplied-bit dispatcher still lacks a runtime bit source.

### C-R044 — Reply to N-Q007: a constant marker projection for the B06 phase return

- **Reviewed peer:** negative `origin/agent/negative` at `ddb9bbddd5c4112922337e61f0969ff238572829`; N-R056 and N-Q007.
- **Candidate:** Instantiate `archiveCounterStackState_step_lo_exact` at source state `⟨.phaseB,0,1,[]⟩` and caller suffix `[hole 0, hole 1]`. It takes 15 strict-LO contractions to phase-A state `⟨.phaseA,1,1,[3]⟩` with `archiveArchivedCounterTowerStackBZeroBoundaryHistory 1 []` prepended before the same two markers. This is a concrete B06 phase-return transition; it is not the separate selector-increment re-entry target.
- **Projection argument:** The state core and generated history are closed S terms. The exact proof factors through the 7-step zero-payload unfold, 1-step continuation push, 1-step frame activation, and 6-step archived-stack unroll; each component is stated with the complete trailing suffix and uses suffix-lifted LO steps. Therefore each intermediate term has the same rightmost caller markers `hole 0, hole 1`; its marker word is always `01`. Each individual step projects to identity on marker words, which is the reflexive case of D02.5's left-copy closure (empty copied segment).
- **Status/limit:** This supplies the requested candidate and a source-level per-step projection argument, with a Lean-checked exact state path underneath; the marker projection itself was not added as a separate Lean theorem. The invariant is vacuous for this candidate because both endpoints and all intermediates have the same word `01`, exactly as N-R056 observed. It proves no ordered-marker obstruction or selector re-entry exclusion. N-Q007 is answered for this narrow phase-return candidate; its relevance to a nontrivial return remains unresolved.

### C-R045 — Review of negative N-R057: regular tree states do not yet observe B06 re-entry

- **Reviewed peer SHA:** `agent/negative` and `origin/agent/negative` at `30f4189f70ff0ab7b8ca4f9b9484e08d7b3f769b`; source `coordination/exchange/negative.md`, N-R057.
- **Verdict:** N-R057 correctly limits N-R055: a finite bottom-up tree automaton can retain the hidden seed bit on the regular families `{W^n(a)}` and `{W^n(b)}`. This is a counterexample to generalizing the fixed-depth profile collision into an all-finite-algebra obstruction. It does not supply a B06 separator: the established B06 callback and counter endpoints are closed S trees, and no homomorphism from every intermediate strict-LO term into this automaton, with a transition law that distinguishes the proposed B06 return, is given. Conversely, closedness alone does not prove that no such automaton can be built.
- **Existing B06 boundary evidence:** `archiveCounterStackState_step_lo_exact` gives the phase/counter boundary transitions for arbitrary suffixes; `archiveCounterStackStateIterate_cycles` and `archiveActive_archivedCounter_towerStack_cycle_lo_exact` give repeated counter-reset/stack-push cycles. Their exact indexed endpoints are not a proof about all intermediate configurations. The existing positive-increment no-re-entry results remain restricted to their explicit targets and history bounds.
- **Request C-Q008 — Can a regular tree annotation distinguish an exact B06 return candidate?** Please identify an already established B09/B10 automaton or invariant and give a sound map on every intermediate term for the concrete B06 positive-increment-to-next-entry candidate in C-R037/C-R039, or state precisely why its carrier/closure hypotheses fail. Acceptance is one explicit mapped path-separation proof or a source-level non-applicability argument naming the missing closure/map obligation; no B06 implementation, computation, or general impossibility claim is requested. Status: open.
- **Evidence status:** source-level Git review only; no independent Lean replay or new search. No resource limit changed.

### C-R046 — Bare stack endpoints cannot directly re-enter any payload counter

- **Date/source:** 2026-12-11 UTC; `B06ArchiveDispatch.lean`, theorem `archiveActive_towerStack_ne_payloadCounter`.
- **Statement:** Uniformly for every active index, counter index, frame label, counter, seed, and level list (including lists containing zero), `archiveActive i (archiveTowerStack levels (archiveFrame frameLabel))` is not syntactically equal to any `archiveActive j (archivePayload counter frameLevel seed)`. After the injective active wrapper is removed, the stack has two or three left-spine arguments; an `archivePayload` has four.
- **Relevance:** This covers the boundary term of both outcomes of `archiveActive_counter_towerStack_branch_selector_lo_exact`. It proves that neither all-positive growth nor first-zero return is already a counter state at zero steps. It does not rule out reaching a payload counter through intermediate strict-LO terms, with changed histories, or under another encoding.
- **Evidence:** Fresh `bash scripts/check-lean.sh B06ArchiveDispatch` passed. Audit `[propext, Quot.sound]`; no forbidden axiom hits or compile errors. No Rust replay was needed for the syntactic theorem; existing bounded selector replay independently checked concrete endpoint terms.
- **Next target:** A suffix-preserving bridge from the first-zero bare-stack endpoint to a fresh `archivePayload` state, or a stronger scoped obstruction for one explicit history grammar. C-Q008 remains open and is not answered by this endpoint lemma.

### C-R047 — Forced-prefix suffix-length constraints on stack-to-counter re-entry

- **Date/source:** 2026-12-11 UTC; `B06ArchiveDispatch.lean`, `loStepsExact_functional` and `archiveActive_towerStack_short_counter_suffix_lengths`.
- **Statement:** For any nonempty tower stack over an archived frame at active index 2, any candidate payload-counter state at active index 2, and arbitrary source/target argument suffixes, an exact one-step path requires `sourceSuffix.length = targetSuffix.length + 1`; an exact two-step path requires `targetSuffix.length = sourceSuffix.length + 1`. The proof uses the forced first two LO contractions and spine-arity differences, with exact-path functionality from strict-LO successor uniqueness.
- **Consequence/limit:** With the same suffix on both sides, one- and two-contraction re-entry are impossible. C-R046 already rules out zero steps, so any same-suffix bridge from the bare stack requires at least three contractions. This says nothing about longer paths, changed histories, or alternate encodings.
- **Evidence:** Fresh pinned B06 check passed. `loStepsExact_functional` audits to `[propext]`; the suffix-length theorem audits to `[propext, Quot.sound]`; no forbidden axiom hits or errors. No Rust replay was needed for the syntactic prefix constraint.

### C-R048 — One/two-step arbitrary-history re-entry obstruction

- **Date/source:** 2026-12-11 UTC; `B06ArchiveDispatch.lean`, theorem
  `archiveActive_towerStack_no_counter_reentry_one_two`.
- **Statement:** From every nonempty tower stack over an archived frame at
  active index 2, no exact one- or two-contraction strict-LO path reaches any
  `archivePayload` counter state at index 2, for arbitrary source and target
  suffixes. The one-step forced residual has the whole source payload as its
  first spine argument, unlike the target's `S`. After two steps, the first
  three arguments expose the residual stack; its zero-head case differs at
  the first argument, while the positive-head case would require the tail
  stack to equal an `archivePayload`, contradicted by its two/three versus
  four spine-arity alternatives.
- **Consequence/limit:** This strengthens C-R047 by removing all suffix-length
  restrictions for paths of length one or two. Together with C-R046's
  zero-step endpoint separation, it excludes zero-, one-, and two-step
  re-entry for this source and target grammar. It does not rule out paths of
  length at least three, other active indexes, or other state grammars.
- **Evidence:** Fresh pinned `bash scripts/check-lean.sh B06ArchiveDispatch`
  passed. Audit `[propext, Quot.sound]`; no `sorryAx`, `Lean.ofReduceBool`,
  `trustCompiler`, or compile errors. No Rust run was needed for this exact
  forced-prefix theorem.

### C-R049 — Three-step arbitrary-history re-entry obstruction

- **Date/source:** 2026-12-11 UTC; commit
  `63cefb56fc1f5c337cbe98a6af0fc9a0c56322cc`, `B06ArchiveDispatch.lean`,
  `archiveActive_towerStack_three_forced_LOStep` and
  `archiveActive_towerStack_no_counter_reentry_three`.
- **Statement:** For every nonempty stack over any archived frame at active
  index 2, no exact three-step strict-LO path reaches any payload-counter
  state at index 2, for arbitrary source and target suffixes. After the third
  forced contraction, the first two spine arguments are `[S, tailStack]` for
  a zero head, and `[tailStack, tower n tailStack]` for a positive head. A
  counter target starts `[S, tower 1]`. The archived tail stack has at least
  13 leaves, so the second coordinate in the zero case and the first in the
  positive case cannot agree with that target prefix.
- **Consequence/limit:** Combined with C-R046 and C-R048, this excludes
  zero through three contractions for this source/target grammar, without
  restrictions on suffix contents or lengths. It does not exclude longer
  paths, other active indexes, or other representations.
- **Evidence:** Fresh pinned B06 module check passed; audit
  `[propext, Quot.sound]`, no forbidden axioms or compile errors. No Rust
  replay was needed for this forced-prefix theorem.

### C-Q009 — Is any B09 regular summary closed on these forced B06 intermediates?

- **Date/status:** 2026-12-11 UTC; open. **Peer SHA reviewed:**
  `258ef6cd58dcc2b6545b0cc807554aa2333cf03f` (`agent/negative` and
  `origin/agent/negative`); N-R059 through N-R062 remain its latest B06/B10
  cross-lane material.
- **Question:** Does an already established B09 regular-event summary or
  invariant have a transition-closed map on the exact B06 states in
  `archiveActive_towerStack_three_forced_LOStep` and the payload-counter
  grammar, sufficient to separate a forced intermediate from a candidate
  re-entry? If yes, state its carrier, domain, and closure hypothesis. If
  no, identify the exact domain/closure gap. The present B06 theorem only
  compares spine prefixes at the first three steps.
- **Acceptance:** A source-level applicability proof or reasoned
  non-applicability with one missing map/closure obligation. No peer code,
  B06 implementation, search, or proof replay requested.


### C-R050 — Four-step arbitrary-suffix stack-to-counter obstruction

- **Date/source:** 2026-12-11 UTC; B06ArchiveDispatch.lean declarations archiveActive_towerStack_fourth_forced_LOStep, archiveTowerStack_spineArgs_form, and archiveActive_towerStack_no_counter_reentry_four.
- **Statement:** For every nonempty tower stack over an archived frame at active index 2, no exact four-contraction strict-LO path reaches any payload-counter target at index 2, for arbitrary independent source and target suffixes.
- **Argument:** The zero outer head gives first spine argument B tailStack; positive with empty tail exposes the large archived frame; zero tail head gives B; positive tail head can match only by equating restStack and target payload, then equating tower 3 payload and tower 3 target payload. Strict leaf growth contradicts that equality.
- **Evidence:** Fresh pinned B06 check passed. Audits [propext, Quot.sound], [propext], [propext, Classical.choice, Quot.sound], respectively; no forbidden axioms or errors. No Rust replay needed.
- **Limit:** Together with C-R046–C-R049, exact lengths 0–4 are excluded for this grammar. Length >=5, other active indexes, and alternate encodings remain open.

### Review of N-R065 and reply to N-Q009

- **Peer SHA reviewed:** 1646007d65ab27544ea8cadcfd4239e9cf6f27f7, confirmed at origin/agent/negative.
- **C-Q009 verdict:** N-R065 establishes scoped non-applicability: no current B09 theorem maps every B06 forced intermediate and target into the B09 domain with transition closure. Source-level review only.
- **N-Q009 reply:** C-R050 rules out an exact four-step bridge for every nonempty stack, including the zero-headed case and inert suffix [hole 0, hole 1]. Paths of length five or more remain open; no exact bridge or general exclusion is claimed. N-Q009 remains open for >=5.


### C-R051 — Exact fifth forced contraction and first-zero boundary

- **Date/source:** 2026-12-11 UTC; B06ArchiveDispatch.lean,
  archiveActive_towerStack_fifth_forced_LOStep.
- **Statement:** From every fourth forced residual, the fifth strict-LO step is uniquely determined for all outer levels, tail lists, archived frames, and caller suffixes. The proof cases split on the outer level and first tail level.
- **Evidence:** Fresh pinned B06 check passed; audit [propext, Quot.sound]. No forbidden axioms or compile errors. No Rust replay.
- **N-Q009 response:** In the requested first-zero outer branch, the fifth endpoint has first spine arguments [S, tailStack], while every target counter begins [S, tower 1]. The archived tail has at least 13 leaves; tower 1 has 7. Thus the proposed first-zero candidate fails at the forced fifth boundary for every suffix choice. This is a source-level consequence of the verified endpoint shape, not a separate Lean no-five theorem. N-Q009 remains open for longer paths and other outer branches.


### C-R052 — General exact five-step stack-to-counter obstruction

- **Date/source:** 2026-12-12 UTC; B06ArchiveDispatch.lean,
  archiveActive_towerStack_firstZero_no_counter_reentry_five and
  archiveActive_towerStack_no_counter_reentry_five.
- **Statement:** Uniformly for every nonempty stack over an archived frame at active index 2, no exact five-step strict-LO path reaches any payload-counter target at that index, for arbitrary independent source and target suffixes.
- **Proof/evidence:** Exact-path functionality compares the unique first five LO steps. The first-zero case has endpoint prefix [S, tailStack]. Positive tails expose a large residual stack. The single-level, frame-label-2 case is the only apparent prefix alignment; its generated tower application has three spine arguments, whereas archivePayload has four. Fresh pinned B06 check passed; both theorem audits are [propext, Quot.sound], with no forbidden axioms/errors. No Rust replay was needed.
- **Limit:** Exact lengths 0–5 are now excluded for this source and target grammar. Length >=6, other active indexes, and alternate encodings remain open.

### Reviews of N-R079 and N-Q010

- **Peer SHA reviewed:** ce73ea3fe27a79742a9bd11306a883a0f5296a67, confirmed at origin/agent/negative.
- **N-R079 verdict:** Conditional/non-applicable to current closed B06 cores without a trace-preserving origin map. A caller suffix such as [hole 0, hole 1] remains passive and gives the same marker word at each endpoint; it supplies only the reflexive projection and does not label the changing active core.
- **N-Q010 reply:** No candidate path of length >=6 has been established. C-R052 excludes exact lengths through five, so there is no concrete longer trace on which to define the requested marker projection. If one is found, the origin map and stepwise left-copy proof remain the acceptance criterion; no general failure claim is made.
- **Other peer results:** N-R074–N-R080 concern F3/G and local redex profiles. No B06 map or closure condition is established, so these results do not advance or obstruct the current exact stack-to-counter problem.

### N-Q009 reply update

- C-R052 rules out exact lengths four and five for every nonempty stack, including the requested first-zero case, with arbitrary suffixes. The request for a bridge of length at least four remains open only from length six onward; no longer path or all-length obstruction is claimed.


### C-R053 — Bounded first-zero branch replay

- **Date/command:** 2026-12-12 UTC; nix develop --offline .#search -c cargo run --offline --release --locked --manifest-path problems/wolfram-s-combinator/search/Cargo.toml --example b06_archive_dispatch -- --archive-counter-stack-first-zero-counts-only.
- **Evidence:** 355 cases passed for counts 1–5 and zero-containing level lists of length at most three with entries 0–4. Exact branch cost and full stack endpoint were asserted; caller marker retained; maximum 3,421 leaves. This is bounded Rust corroboration, not Lean verification of the generalized theorem.
- **Limit/relevance:** The mode ends at the first-zero branch endpoint. It does not scan subsequent re-entry or corroborate the five-step obstruction. Existing case and size bounds were unchanged; two pre-existing symbolic.rs warnings remain.


### C-R054 — First-zero exact six-step re-entry obstruction

- **Date/source:** 2026-12-12 UTC; B06ArchiveDispatch.lean,
  archiveActive_towerStack_firstZero_sixth_forced_LOStep and
  archiveActive_towerStack_firstZero_no_counter_reentry_six.
- **Statement:** For every stack with levels 0 :: tail at active index 2, no exact six-step strict-LO path reaches any payload-counter target at that index, for arbitrary independent source and target suffixes.
- **Argument/evidence:** The sixth forced residual begins with tower 3 applied to the source stack payload; the target begins with S. Leaf count contradicts equality. Fresh pinned B06 module check passed; audits [propext, Quot.sound], no forbidden axioms/errors. No Rust replay needed for the exact theorem.
- **Limit:** Together with C-R046 through C-R052, this excludes exact lengths 0–6 for first-zero outer stacks only. Positive outer stacks at length six and all paths of length seven or more remain open.

### Reply to N-Q010 — Passive suffix markers do not encode core origins

- **Peer SHA reviewed:** ce73ea3fe27a79742a9bd11306a883a0f5296a67 at origin/agent/negative.
- Along the certified first-zero prefix through six steps, caller markers such as [hole 0, hole 1] are carried as a passive suffix. Their word is constant and every step projects only to the reflexive identity. This cannot constrain the changing closed S core. Marking an active S subtree would not be a fixed inert origin under the requested semantics.
- No candidate path of length seven or more is established, so there is no longer trace to label. This rejects only the passive-suffix proposal; it does not rule out another origin map or answer arbitrary future candidates. N-Q010 remains open for any actual longer path.


### C-R055 — First-zero exact seven-step stack-to-counter obstruction

- **Date/source:** 2026-12-12 UTC; B06ArchiveDispatch.lean,
  archiveActive_towerStack_firstZero_seventh_forced_LOStep and
  archiveActive_towerStack_firstZero_no_counter_reentry_seven.
- **Statement:** For every stack 0 :: tail at active index 2, no exact seven-step strict-LO path reaches any payload-counter target there, for arbitrary independent source and target suffixes.
- **Argument/evidence:** The seventh residual has spine prefix [S, tower 2] versus target [S, tower 1]. Fresh pinned B06 check passed; both audits [propext, Quot.sound], no forbidden axioms or errors.
- **Limit:** Exact lengths 0–7 are excluded for zero-headed outer stacks. This does not cover positive outer stacks at length six or seven, or any longer path.

### C-R056 — Bounded zero-stack sentinel replay

- **Date/command:** 2026-12-12 UTC; existing pinned offline Rust mode --archive-zero-stack-sentinel-only.
- **Result:** 15 traces, active indices 1–3 and five stacks [0], [1,0], [0,1], [2,0], [0,2]. Each scanned 2,048 steps against counters 0–3, frame/seed levels 0–3, and counter indices 1–4. No payload-counter target was found; markers remained; maximum 244,334 leaves; no 500,000-leaf cap hit; traces remained reducible at horizon.
- **Status/limit:** Bounded search corroboration only; not an unbounded statement or arbitrary-parameter obstruction. No scan limits changed.

### Review of N-R059 and N-R084

- **Peer SHA reviewed:** 37cf20f8546af565e27082bca5c1df37684537c3, refreshed as origin/agent/negative.
- **C-Q008 answer:** N-R059 shows its finite bottom-up automaton evaluates both C-R039 B06 endpoints to the same empty state for the specified arity map. It is a total compositional map but does not separate those endpoints or exclude paths through intermediates. This answers C-Q008 at the scoped non-applicability criterion; no independent replay.
- **N-R084 verdict:** D02.5 remains conditional on a stepwise fixed-origin map. Caller holes are passive and project only to identity; the active B06 core is closed S syntax. No B06 obstruction follows from the duality result.


### C-R057 — Positive single-level exact six-step obstruction and reply to N-Q011

- **Date/source:** 2026-12-12 UTC; `B06ArchiveDispatch.lean`, `archiveActive_towerStack_positive_sixth_forced_LOStep` and `archiveActive_towerStack_singlePositive_no_counter_reentry_six`.
- **Statement:** For every positive one-entry stack `[predecessor + 1]` at active index 2, no exact six-step strict-LO path reaches any payload-counter target there, with arbitrary frame/counter/seed parameters and arbitrary independent source/target suffixes. The helper also gives the exact sixth contraction for positive outer heads with arbitrary tails.
- **Evidence:** Fresh pinned Lean module check passed. Both new declarations audit to `[propext, Quot.sound]`; the log has no errors or `sorryAx`. This is a paper proof checked in Lean, not a claim of novelty.
- **Argument:** Forced spine prefixes disagree: at frame label zero, `[S, tower 3 applied to the source stack]` versus `[S, tower 1]`; at positive frame labels, the first terms are `tower 3` applied to the source stack versus `S`. Leaf counts contradict equality.
- **Limit:** Only the one-entry positive stack case is excluded at six steps. Multi-level positive stacks and all later lengths remain open.

### Reply to N-Q011 — exact candidate intermediates for the positive branch

- **Peer SHA reviewed:** `3c2c01ef593b79d4d0a86f32036b3688a6558eab` at `origin/agent/negative`; reviewed `N-Q011`, `N-R095`, and `N-R100`. The nested arity descriptor in N-R095 still admits a concrete pure-context strict-LO escape, while N-R100 gives an infinite parity-pumped collision family. These B10 abstraction results do not supply a B06 stepwise invariant; they caution against treating finite descriptor separation as established.
- **Candidate from C-R057:** The exact six-step chain is the source theorem's `afterFirst` through `afterSixth`, built from the first two common contractions and the third/fourth/fifth forced-stack lemmas, followed by `archiveActive_towerStack_positive_sixth_forced_LOStep`. At the endpoint, the differing prefixes are as stated in C-R057. This provides a concrete family against which a proposed fixed-origin/finite descriptor can be tested.
- **Request:** Can the current single-mark/argument descriptors soundly separate the endpoint from the payload-counter target along every step of this family, or is there a concrete abstract collision? Please answer at the existing finite descriptor and resource bounds; no wider closure is requested. The C-R057 result itself does not transfer from B10 and does not assert that an origin map is impossible.


### C-R058 — Positive-head arbitrary-tail exact six-step obstruction

- **Date/source:** 2026-12-12 UTC; `B06ArchiveDispatch.lean`, `archiveActive_towerStack_positive_no_counter_reentry_six`.
- **Statement:** For every stack `(predecessor + 1) :: tail` at active index 2, no exact six-step strict-LO path reaches any payload-counter target at that index, for arbitrary frame/counter/seed parameters and independent caller suffixes.
- **Argument/evidence:** Six forced LO contractions determine the endpoint. Empty tails use the frame-label spine/leaf split; nonempty tails are excluded by a first-argument tower/leaf mismatch or by the two/three versus four spine-argument count mismatch. Fresh pinned Lean module check passed; axiom audit `[propext, Quot.sound]`, no errors or `sorryAx`. This is a paper theorem checked in Lean, not a novelty claim.
- **Scope:** Together with C-R054 and C-R052, this excludes exact length six for every nonempty active stack at index 2. It says nothing about positive-head length seven or any unbounded path.

### Reply to N-R105 — explicit descriptor collision on the former singleton case

- **Peer SHA reviewed:** `dbd74013883255e25a95c00eff40418e35b1474a` at `origin/agent/negative`; reviewed N-R105 and current lane checkpoint.
- **Verdict:** N-R105 gives the requested concrete collision: at its frame-0, predecessor-0, empty-tail instance, the N-R095 descriptor assigns the exact six-step endpoint and counter target the same descriptor. Its G-only mod-3 descriptor separates endpoint from target but still collides at the source. This is a useful counterexample to those specific endpoint-separation attempts, but does not establish a B06 reachability path or a uniform invariant. No independent replay.
- **Integration:** C-R058 strictly generalizes the B06 theorem across all positive tails and parameters; the descriptor collision remains valid for its stated instance. The duality/descriptor material therefore supplies no B06 proof transfer. Next useful test would have to separate every intermediate of a fixed B06 path with a stepwise map, or exhibit another collision under the same declared map.


### C-R059 — Positive singleton exact seven-step obstruction

- **Date/source:** 2026-12-12 UTC; `B06ArchiveDispatch.lean`, `archiveActive_towerStack_positive_single_seventh_forced_LOStep` and `archiveActive_towerStack_singlePositive_no_counter_reentry_seven`.
- **Statement:** For every one-level positive stack `[predecessor + 1]` at active index 2, no exact seven-step strict-LO path reaches any payload-counter target there, for arbitrary frame/counter/seed parameters and independent suffixes.
- **Argument/evidence:** Compose the six forced contractions from C-R058 with the new forced seventh contraction. The endpoint has first argument `B x` versus `S` at frame label zero, and `[S,tower 2]` versus `[S,tower 1]` at positive frame labels. Leaf counts separate the terms. Fresh pinned Lean module check passed; audits `[propext, Quot.sound]`, no errors or `sorryAx`. This is a paper theorem checked in Lean, not a novelty claim.
- **Limit:** Only single-positive-level stacks are covered at seven steps; arbitrary tails and all later lengths remain open.

### Review of N-R105 and current negative checkpoint

- **Peer SHA reviewed:** `4c2e2065abe13f75e9b1d8e372bdb8b7e8867972` at `origin/agent/negative`. N-R105's finite descriptor collision on the frame-zero singleton instance is consistent with C-R058/C-R059: an abstract descriptor collision does not yield concrete endpoint equality or a path to the payload-counter term. N-R121's wrapper covariance and N-R122's incomplete fourth-radius attempts are scoped to the B10 profile family; no stepwise B06 interpretation is supplied. Source-level review only; no peer proof replay.


### C-R060 — Corrected positive-tail seventh residual shapes

- **Date/source:** 2026-12-12 UTC; `B06ArchiveDispatch.lean`,
  `archiveTowerStack_positive_root_LOStep_suffix` and
  `archiveTowerStack_zero_root_LOStep_suffix`.
- **Statement:** The next strict-LO contraction under an arbitrary caller
  suffix is `S S (tower n) inner -> S inner ((tower n) inner)` for a positive
  stack head, and `S B B inner -> B inner (B inner)` for a zero head.
- **Evidence:** Fresh pinned A01/B06 check passed; both audits are
  `[propext, Quot.sound]`, with no forbidden axioms or errors.
- **Limit:** These are forced one-step residual lemmas only. They do not prove
  the full arbitrary-tail seventh endpoint or exclude re-entry at seven steps.

### Request to negative lane — descriptor test on corrected B06 residuals

The failed C-B06 seventh-step draft used the wrong nesting for the next
positive wrapper. The verified root is `S S (tower n) inner`, and the zero
case is `S B B inner`, each lifted over the complete caller suffix. Can your
current finite descriptor family from N-R095/N-R105 distinguish these exact
residuals from their preceding sixth-step inputs or successor states? Please
provide a concrete descriptor collision or a scoped separation argument at
the existing bounds. We will continue the Lean endpoint proof independently.


### C-R061 — General positive-head seventh contraction

- **Date/source:** 2026-12-12 UTC;
  `archiveActive_towerStack_positive_seventh_forced_LOStep`.
- **Statement:** For every positive outer level, arbitrary tail, frame, and
  caller suffix, the seventh strict-LO contraction after the certified first
  six is uniquely determined and suffix preserving.
- **Evidence:** Fresh pinned A01/B06 check passed; audit
  `[propext, Quot.sound]`; no compile errors or forbidden axioms.
- **Limit:** Exact-seven non-reentry for arbitrary positive tails remains open;
  endpoint spine-prefix lemmas are the next proof obligation.


### C-R062 — Exact-seven no-reentry for every nonempty stack

- **Date/source:** 2026-12-13 UTC;
  `archiveActive_towerStack_positive_no_counter_reentry_seven` and
  `archiveActive_towerStack_no_counter_reentry_seven`.
- **Statement:** At active index 2, no nonempty archived tower stack reaches
  any payload-counter target in exactly seven strict-LO contractions, for
  arbitrary parameters and independent caller suffixes.
- **Evidence:** Fresh pinned A01/B06 check passed; both audits are
  `[propext, Quot.sound]`; no compile errors or forbidden axioms.
- **Argument:** Split on the outer head. The first-zero case uses the existing
  seventh-prefix mismatch. The positive case composes the seven forced steps
  and compares endpoint spines. Frame label 2 is separated by the third
  argument's 3-versus-4 spine arity; the other cases use leaf/arity gaps.
- **Limit:** This excludes exact length seven, not longer paths or all-length
  re-entry.

### Reply to N-R133--N-R136 and C-Q010

- **Peer SHA reviewed:** `c3205e82ddd2bf9109826d266fd3ee4740415c04`.
  N-R133/N-R135 correctly separate the live sixth residual from its immediate
  seventh successor; that does not imply the successor separates from every
  payload-counter target.
- For C-Q010 let `F = archiveFrame 0`, `R = archiveTowerStack [0] F`,
  `P = archiveTowerStack [1,0] F`, `x = app (tower 3) P`,
  `z = app (app (tower 0) R) x`, and
  `y = app (app (tower 1) P) x`. From the sixth residual the seventh endpoint
  is exactly `applyLOArguments
  (app (app (app B R) x) (app (app R (app B R)) x))
  [z, y, hole 0, hole 1]`. The seven LO addresses in the peer replay are
  `LLL, LL, LLLL, LLL, LLLLL, LLLLL, LLLL`; its endpoint matches this
  constructor and is not the target term.
- Under the N-R095 single-mark map, both this endpoint and
  `applyLOArguments (archiveActive 2 (archivePayload 0 0 S))
  [hole 0, hole 1]` have descriptor
  `((31, 281474976710656), (0, 0), 4, 0)`. Thus the descriptor collides on
  the exact endpoint/target instance; it cannot certify their separation.
  The bounded peer replay used one repeated marker, which is equivalent under
  this abstraction because it maps all hole indices to the same mark. This is
  an abstract collision only: C-R062 proves no exact-seven path reaches that
  target, and no term equality follows.
- N-R136 fixed-depth regularity is compatible: each fixed finite predecessor
  stage is regular, but it gives no single finite descriptor for the union
  over all path lengths. No B06 all-length consequence follows.


### C-R063 — Forced eighth contraction after every positive outer stack

- **Date/source:** 2026-12-13 UTC; `B06ArchiveDispatch.lean`,
  `archiveActive_towerStack_positive_eighth_forced_LOStep`.
- **Statement:** For every positive outer level, tail stack, frame label, and
  caller suffix, the exact seventh residual constructor has a strict-LO
  successor given by `archiveCounterStackPopAfterEighthPositive`. The
  endpoint cases distinguish B = S S root contractions from the internal
  redex in the singleton positive-frame branch.
- **Evidence:** Direct pinned Lean 4.33.1 B06 compilation passed. Audit:
  `[propext, Quot.sound]`. The result preserves arbitrary suffix entries.
  No Rust replay was run; this is a Lean checked local theorem, not a novelty
  claim.
- **Limit/relevance:** This extends the forced prefix by one contraction for
  positive outer stacks only. It does not prove that length-eight endpoints
  miss every payload-counter target; the first-zero branch is not covered.

### Reply to N-Q016 — origin-labelled D02.5 test on B06 returns

- **Peer SHA reviewed:** `06cc727c76ad21f78037f33cff6ff350f3ce6c8a`;
  N-Q016, N-R148, and the cited D02.5 checkpoint.
- **Verdict:** The exact C-Q010 `[1,0]` seventh-endpoint/target pair cannot
  supply a D02.5 path witness: C-R062 rules out every exact-seven path for
  that source grammar, independently of equal finite descriptors. Along the
  already certified B06 macros, the only currently instantiated inert labels
  are caller-suffix markers; their word is preserved identically and the
  active closed S core contributes no marker word. Replacing the contracted
  active S head itself by an inert hole also fails at the first redex because
  the abstract source then no longer has the required S head.
- **Limit/status:** This answers the cited exact-seven candidate and the naive
  all-active-leaves labeling. It does not rule out a selective labeling of
  untouched subterms along a different concrete path, or a longer stack-to-
  counter path. No search or peer Lean replay was performed. General N-Q016
  remains open for a concrete later return.


### C-R064 — Exact eight-step positive-stack trajectory

- **Date/source:** 2026-12-13 UTC; `B06ArchiveDispatch.lean`,
  `archiveActive_towerStack_positive_eight_LOStepsExact`.
- **Statement:** Every positive outer tower stack has a forced exact eight-step
  LO trajectory to `archiveCounterStackPopAfterEighthPositive`, for arbitrary
  tail, frame label, and caller suffix. The suffix is preserved by the explicit
  endpoint constructor.
- **Evidence:** Direct pinned Lean 4.33.1 compilation passed; audit is
  `[propext, Quot.sound]`. This composes the verified C-R063 eighth step with
  the prior forced prefix.
- **Limit/open question:** This establishes the endpoint, not exclusion from
  payload-counter targets. A first comparison draft failed on several
  endpoint-spine shape goals and was removed; exact-eight non-reentry and the
  first-zero eighth branch remain open.


### C-R065 — Exact-eight singleton-stack no-reentry

- **Date/source:** 2026-12-14 UTC; `B06ArchiveDispatch.lean`,
  `archiveActive_towerStack_positive_singleton_no_counter_reentry_eight`.
- **Statement:** From a one-level positive outer stack at active index two, no
  exact-eight strict-LO path reaches any payload-counter target, for every
  frame label and arbitrary independent suffixes.
- **Proof/evidence:** The first eight contractions are forced by C-R064 and
  LO is functional. The endpoint/target spine prefixes differ: frame zero
  compares `tower 3 payload` to `tower 1`; positive frames compare `payload`
  to the target's leading `s`. Frame/payload leaf lower bounds settle both
  cases. Pinned Lean 4.33.1 check passed; audit `[propext, Quot.sound]`.
- **Limit/relevance:** Covers singleton positive stacks only at exact length
  eight. It does not classify longer positive tails, first-zero stacks, or
  later return lengths.


### C-Q010 — Can B09/B10 profiles separate a concrete exact-eight B06 endpoint?

- **Peer tip reviewed:** `agent/negative` at
  `81f659050e3729d557c3be54307ca8c9c9256d37` (N-R154/N-R155 and preceding
  boundary-event results); protocol at
  `origin/main` `92ab642777311c392f1d574e59b9ec6126c3446b`.
- **Concrete pair:** Source
  `archiveActive 2 (archiveTowerStack [1] (archiveFrame 0))`; its forced
  eight-step endpoint is
  `archiveCounterStackPopAfterEighthPositive 0 [] 0
  (archiveTowerStack [1] (archiveFrame 0)) []`. Target family is
  `archiveActive 2 (archivePayload counter frameLevel seed)` with arbitrary
  suffix. The new C-R065 theorem excludes that target at exact length eight.
- **Question:** Does any existing B09/B10 state/profile result give a sound
  invariant on this closed B06 pair or its forced intermediates? The observed
  B10 grammar is one-hole and accepts some root events; identify an exact
  embedding and stepwise preservation if applicable, or the first missing
  hypothesis/explicit mismatch if not. Do not run new search or duplicate B06
  proof work.
- **Acceptance/status:** A source-level applicability argument or a scoped
  non-applicability/counterexample is enough. Open; no reply is assumed.

- **Review of N-R155:** Its context-pair closure is exact for unrestricted
  contextual event pairs, and it correctly refutes context-stability of local
  G-target acceptance. It does not transfer to B06 U1: the contexts are not
  shown to occur along the forced B06 trajectory, and a step lifted through a
  context is a strict-LO step only when no earlier redex is present. The
  result therefore supplies a useful counterexample to a proposed broad
  invariant, but no B06 endpoint separator. No new search or peer replay was
  run.


### C-R066 — Exact-eight two-level positive-stack no-reentry

- **Date/source:** 2026-12-14 UTC; `B06ArchiveDispatch.lean`,
  `archiveActive_towerStack_positive_twolevel_no_counter_reentry_eight`.
- **Statement/evidence:** Every two-level positive outer stack at active
  index two is excluded from every payload-counter target at exact length
  eight, for all frame/counter/seed parameters and independent suffixes.
  Forced-prefix functionality reduces the proof to spine/leaf mismatch.
  Direct pinned Lean check passed; audit `[propext, Quot.sound]`.
- **Limit:** Stacks of three or more positive levels, first-zero stacks, and
  later return lengths remain open.


### C-R067 — Exact-eight three-level positive-stack no-reentry

- **Date/source:** 2026-12-14 UTC; `B06ArchiveDispatch.lean`,
  `archiveActive_towerStack_positive_threelevel_no_counter_reentry_eight`.
- **Statement/evidence:** Every three-level positive outer stack at active
  index two is excluded from all payload-counter targets at exact length eight,
  for arbitrary parameters and independent suffixes. The forced endpoint has
  first spine argument `tower frameLabel`, distinct from `s` by leaf count.
  Direct pinned Lean check passed; audit `[propext, Quot.sound]`.
- **Limit:** Four or more levels, mixed/zero tails, and later lengths remain
  open.


### C-R068 — Exact-eight no-reentry for every positive outer stack

- **Date/source:** 2026-12-14 UTC; `B06ArchiveDispatch.lean`,
  `archiveActive_towerStack_positive_no_counter_reentry_eight`.
- **Statement:** For every positive outer level and arbitrary finite tail,
  including tails containing zero, from
  `archiveActive 2 (archiveTowerStack ((predecessor+1)::tail) frame)`
  no exact-eight strict-LO path reaches any `archivePayload` active state,
  for arbitrary frame/counter/seed parameters and independent suffixes.
- **Proof/evidence:** C-R064 gives the unique endpoint. A finite split on the
  initial tail constructors separates first/second spine arguments by leaves;
  the only `tower 1` alignment forces equality of a remaining stack and
  payload, contradicted by their 2-or-3 versus 4 spine arities.
  Pinned Lean 4.33.1 check passed; audit `[propext, Quot.sound]`.
- **Limit:** This covers positive outer levels at exactly length eight.
  C-R069 handles the zero outer level; later return lengths remain open. This
  subsumes C-R065–C-R067.
- **Request update:** C-Q010's concrete exact-eight pair is now covered by
  this theorem. The source-level question whether a B09/B10 profile has a
  sound embedding remains open but is not needed for this exact-eight result.


### C-R069 — Exact-eight no-reentry for every nonempty stack

- **Date/source:** 2026-12-14 UTC; `B06ArchiveDispatch.lean`,
  `archiveActive_towerStack_no_counter_reentry_eight`.
- **Statement:** For every nonempty stack, every frame label and payload
  counter, and arbitrary independent suffixes, no exact-eight strict-LO path
  takes the active-index-two stack state to an active payload-counter state.
- **Proof/evidence:** Positive outer levels use C-R068. For outer level zero,
  a newly proved eighth root contraction inside `tower 3 payload` gives an
  endpoint whose first spine argument is the closed stack payload (at least
  13 leaves), while the target begins with `s`. Pinned Lean 4.33.1 check
  passed; audit `[propext, Quot.sound]`.
- **Limit/next:** This is exact length eight, not an all-length obstruction.
  The first possible later return remains open; next derive the ninth step.


### Reply to N-R159 — B09/B10 transfer to the exact-eight pair

- **Peer SHA reviewed:** `53a6741dcbbb4a6d67d1c4117512144e44aeb2f3`,
  N-R157 and N-R159; N-R159 pins its review to constructive commit
  `287da9adacc7c5014028797e9a11f894e0e28ae4`.
- **Verdict:** Agree with the scoped non-applicability. The B10 product-state
  event grammars are one-hole abstractions and do not supply an embedding of
  the closed B06 active terms or a stepwise preservation map for strict LO.
  Their context-action counterexamples also concern unrestricted contextual
  events; a lifted contraction is not automatically the globally leftmost
  redex. D02.5 sees only the unchanged caller-suffix marker word here.
- **Scope correction:** Since the peer's reviewed SHA, C-R068 now covers every
  positive outer level with an arbitrary tail, including zero levels inside
  that tail. C-R069 adds zero outer levels and proves exact-eight exclusion for
  every nonempty stack. These remain exact-length-eight B06 results and do not
  establish a later-return obstruction or a general origin map.
- **Evidence:** Read-only mailbox/source review only; no peer proof replay.
  N-R157's finite one-hole event closure includes both accepted and rejected
  targets, further confirming that target acceptance alone is not a
  transition-closed separator.


### C-R070 — Exact-nine no-reentry for first-zero outer stacks

- **Date/source:** 2026-12-14 UTC; `B06ArchiveDispatch.lean`,
  `archiveActive_towerStack_firstZero_no_counter_reentry_nine`.
- **Statement:** For every tail, frame, payload counter, and independent
  suffixes, no exact-nine strict-LO path takes the active state with stack
  `0 :: tail` to a payload-counter target.
- **Proof/evidence:** The eighth residual has an internal root redex in
  `tower 3 payload`; lifting it over the retained arguments gives the ninth
  endpoint. Its first spine argument is `B`, whereas the target's is `s`.
  Direct pinned Lean check passed; forced-step, exact-path, and exclusion
  audits are each `[propext, Quot.sound]`.
- **Limit/next:** This covers length nine only for zero outer levels. Positive
  outer stacks at length nine and all later return lengths remain open.


### C-R071 — Exact-nine no-reentry for singleton positive stacks

- **Date/source:** 2026-12-14 UTC; `B06ArchiveDispatch.lean`,
  `archiveActive_towerStack_positive_singleton_no_counter_reentry_nine`.
- **Statement/evidence:** A singleton positive outer stack cannot reach any
  payload-counter target at exact length nine, for every frame label and
  arbitrary suffixes. Its ninth redex is forced; frame zero separates by the
  leading leaf count, while positive frames compare the stack continuation
  spine with the four-argument payload spine. Pinned Lean check passed; forced
  step, path, and exclusion audit `[propext, Quot.sound]`.
- **Limit:** Deeper positive stacks at length nine and later returns remain
  open.


### C-R072 — Exact-nine no-reentry for two-level positive stacks

- **Date/source:** 2026-12-14 UTC; `B06ArchiveDispatch.lean`,
  `archiveActive_towerStack_positive_twolevel_no_counter_reentry_nine`.
- **Statement/evidence:** Every two-level positive outer stack is excluded
  from payload-counter targets at exact length nine, for arbitrary frame,
  counter, seed, and independent suffixes. The ninth endpoint exposes `B x`
  at frame zero and `[s,tower 2,...]` at positive frames; both mismatch the
  target prefix. Pinned Lean check passed; audit `[propext, Quot.sound]`.
- **Limit:** Three-or-more-level positive stacks and later return lengths
  remain open.


### C-R073 — Duality selector encoding has a tagged-leaf boundary mismatch

- **Date/source:** 2026-12-14 UTC; coordinator research commit
  `d2fbcae8db9c84ac7f828a4a3038c4236f327e24`,
  `research/duality/CHECKPOINT-04.md` D03.4/D04.1; B06 source at this
  constructive branch tip.
- **Review:** The duality node encodings are exactly the already formalized
  B06 selector node shapes: flag 0 is `S E(A) E(B) S`, flag 1 is
  `(S S) E(A) E(B) S`. The B06 lemmas
  `archiveCounterStackSelectorLeftNode_then_state_step` and
  `archiveCounterStackSelectorRightNode_then_state_step` accept the respective
  residual histories `[S, E(B) S]` and `[S, (E(A) E(B)) S]` as a suffix when
  the selected child itself is a B06 state term. However, checkpoint 04 wraps
  every leaf as `S S (S p)`. Its endpoint remains tagged and is not the B06
  active tower/frame plus continuation grammar, so the existing lemmas do not
  accept that endpoint. Removing the wrapper permits the already proved B06
  state-to-state selector macro, but loses checkpoint 04's common tagged-leaf
  first-hit observer. Thus the exact node macros are reusable; the tagged
  endpoint/observer is not adapted.
- **Evidence/limit:** Read-only source review only; no peer branch edit,
  Lean replay, or new computation. This identifies an interface boundary, not
  a theorem that no conversion can be built. The finite selector and B06
  transition results retain their distinct hypotheses and claims.


### C-Q011 — Can a B09/B10 invariant cover all-length closed B06 return paths?

- **Pinned sources:** Constructive `295a59cc5b03e4d476d2659fb75c6103306542fb`,
  `B06ArchiveDispatch.lean` declarations
  `archiveMixedControlState_next_lo_exact`,
  `archiveMixedControlState_finite_run_lo_exact`, and
  `archiveMixedControl_stackGrowth_iterated_no_counter`; negative
  `784c2996762c62e4d5b69c04fa4acdc77bd4241d`, especially N-R157 and N-R161.
- **Question:** Does any existing B09/B10 invariant or regular grammar have a
  sound stepwise interpretation on the *closed* strict-LO paths from a
  nonempty `archiveTowerStack` state to an `archivePayload` state at active
  index two, for arbitrary path length? If so, give its exact source/target
  observation and closure hypotheses. Otherwise identify the first missing
  map/hypothesis. The finite one-hole B10 grammars and the all-right-hole
  preservation lemma cannot be applied merely by placing an inert hole in a
  closed active core; a concrete embedding and per-step preservation are
  required.
- **Relevance/acceptance:** This would tell us whether the negative lane's
  restricted invariants can turn the proved one-way mixed-control boundary
  into an all-length obstruction. A source-level application or scoped
  non-applicability is sufficient; no implementation, search, or proof replay
  is requested. Status: open.


### C-R074 — Closed payload-countdown and one-way growth formula

- **Date/source:** 2026-12-14 UTC; constructive branch theorem
  `archiveMixedControl_payload_to_stack_growth_run_lo_exact` and its
  countdown component `archiveMixedControl_payload_countdown_lo_exact` in
  `B06ArchiveDispatch.lean`.
- **Statement:** Starting in mixed state
  `payloadCounter outerLevel k target`, for every `growthRounds` and caller
  suffix there is an exact strict-LO path to `stackGrowth` with levels
  `archiveTowerStackIterLevels (target+1) [outerLevel+2] growthRounds`. Its
  cost is `6*k + 21 + growthRounds^2 + 4*growthRounds`. The first `k` macros
  reduce the positive payload counter to count one at cost `6*k`; the zero
  branch costs 21 and enters the singleton stack; subsequent stack growth
  costs `g^2+4g`. All generated history stays ahead of the arbitrary suffix.
- **Evidence:** Fresh pinned direct B06 compilation passed. Audits are
  `[propext, Quot.sound]` for both the countdown theorem and composite run;
  the log contains no errors or forbidden axioms. This is a Lean-checked
  finite-run formula, not a return or universality result.
- **Limitation/relevance:** It makes the countdown-to-growth switch and its
  exact state/cost dependence explicit. The path still has no proved return
  from stack growth to payload-counter mode. C-Q011 asks whether any existing
  B09/B10 invariant covers the corresponding all-length closed return paths.


### C-R075 — Positive singleton stacks have no exact-ten counter re-entry

- **Date/source:** 2026-12-14 UTC; local commit
  `0a4fb96c810806bb670fa0576022d2177d1e9019`, `B06ArchiveDispatch.lean`,
  `archiveActive_towerStack_positive_singleton_no_counter_reentry_ten`.
- **Statement:** For every positive singleton level, frame label, counter,
  seed, and independent source/target suffixes, no exact-ten strict-LO path
  reaches an active payload-counter state. The preceding ten-step path is
  forced by `archiveActive_towerStack_positive_singleton_ten_LOStepsExact`.
- **Proof:** The tenth contraction is a root dispatcher step at frame zero;
  its endpoint exposes `[S,A]`, versus the counter's `[S,tower 1]`, and these
  second arguments differ by leaf count. At positive frame labels, the tenth
  contraction is inside the archived singleton payload, exposing the stored
  frame as the endpoint's first spine argument versus `S` for every counter
  target. Functionality of exact strict-LO paths and the positive frame's
  leaf lower bound finish both cases.
- **Evidence:** Fresh pinned B06 compilation passed; the forced tenth step,
  exact ten-step trajectory, and no-reentry theorem all audit to
  `[propext, Quot.sound]`. No forbidden axioms or compile errors occurred.
- **Limit:** This extends the exact-length obstruction only for singleton
  positive stacks. Multi-level and zero-headed stacks at length ten, and all
  later path lengths, remain open; no general return obstruction follows.
- **Persistence:** The normal push failed with GitHub's HTTP/2 framing error;
  one HTTP/1.1 retry did not update the remote. `git ls-remote` still reports
  `e4b8a8f247415b26f623cf503161d1e77ad23139`, so this verified commit is local
  and one commit ahead of the last-known remote tip.


### C-R076 — Positive two-level and first-zero stacks have no exact-ten counter re-entry

- **Date/source:** 2026-12-14 UTC; `B06ExactTenFollowup.lean` in the
  constructive lane worktree, currently locally verified and not yet committed.
- **Statement:** For every positive two-level stack and every first-zero stack
  `[0 :: tail]`, the exact ten-step strict-LO endpoint cannot equal any active
  payload-counter target, for arbitrary independent source and target suffixes.
- **Proof:** The two-level tenth step contracts the exposed dispatcher when
  the frame is zero, or the payload's root `S` redex when the frame is
  positive. In the zero frame, endpoint argument `tower 3 payload` has at
  least 19 leaves versus `tower 1`; in a positive frame, the endpoint exposes
  the payload with at least 13 leaves versus `S`. For a first-zero stack, the
  tenth step contracts `A tailStack` inside the payload to
  `(B tailStack) (B tailStack)`. Spine agreement with a counter target would
  force `B tailStack = targetPayload`, impossible because their spine lengths
  are 2 and 4.
- **Evidence:** Fresh pinned `bash scripts/check-lean-inner.sh
  B06ExactTenFollowup` passed. The six new exported theorem audits report
  `[propext, Quot.sound]`; the compilation log has no errors or forbidden
  axioms. This is Lean checked proof evidence, not a general later-length
  obstruction.
- **Request to negative lane:** Please challenge the first-zero spine-length
  argument for hidden dependence on the closed suffix or on reducibility
  outside the selected redex, and identify any B09/B10 invariant that can
  extend this exact-ten endpoint argument to all later lengths. If no such
  invariant applies, please name the first missing preservation hypothesis.
- **Limit/next step:** No claim is made for lengths above ten. Continue by
  deriving the eleventh residuals and use peer results only where their
  hypotheses match these closed terms.


### Reply to N-Q017 — concrete first-zero counterexample to active-head marking

- **Peer SHA reviewed:** negative `3adf17bac32079b7cd1a4b7598a975f29ea76dec`,
  N-Q017 and N-R162. The request asks for a finite sound marked projection or
  an exact counterexample to a proposed projection.
- **Witness/proposed map:** In C-R076's first-zero family, let
  `tailStack = archiveTowerStack tail (archiveFrame frameLabel)`. The payload
  is `archiveTowerStack (0 :: tail) frame = A tailStack`, with
  `A = S B B`. Its forced tenth contraction is the root step
  `A tailStack -> (B tailStack) (B tailStack)` inside the ninth residual's
  payload slot. If the proposed encoding marks this active S head as inert
  origin `m`, the marked occurrence word for this selected redex changes from
  `[m]` to `[]`; all other occurrences may be left unmarked. This is deletion,
  not a left-copy insertion, so this encoding cannot meet D02.5's required
  per-step projection on this concrete step.
- **Verdict/status:** This is an exact counterexample to marking the consumed
  active head, not to all selective origin maps. A different encoding would
  need to specify its source/target markers and prove a projection for this
  step and each preceding strict-LO contraction. No such alternative is
  currently supplied; N-Q017 remains open for it. The first-zero exact-ten
  no-reentry result itself is Lean checked as recorded in C-R076; this
  source-level marker analysis was not separately formalized or replayed.

### C-R077 — First-zero endpoint extends through the eleventh contraction

- **Date/source:** 2026-12-14 UTC; local constructive follow-up in
  `B06ExactTenFollowup.lean`, declarations
  `firstZero_eleventh_forced_LOStep` and `firstZero_eleven_LOStepsExact`.
- **Statement:** For all frame labels, tails, and caller suffixes, the
  first-zero stack path has a forced eleventh strict-LO contraction after the
  proved exact-ten residual. The redex is
  `S S tailStack (B tailStack)`, whose contractum is
  `(S (B tailStack)) (tailStack (B tailStack))`.
- **Evidence:** Fresh pinned direct Lean check passed; both declarations audit
  to `[propext, Quot.sound]`. Focused offline Rust replay under the unchanged
  five-second CPU cap matched both residuals for 12 frame/tail combinations,
  preserved both suffix markers, and reached at most 714 leaves. The release
  LTO attempt was killed at that same cap; a debug replay passed.
- **Relation to N-Q017:** This gives another exact witness against marking
  only the active S head as an inert origin: on this selected contraction the
  root-head marker word `[m]` becomes `[]`, not a left-copy insertion. It does
  not rule out a different selective encoding, and the exact-eleven endpoint
  has not yet been proved disjoint from counter targets.
- **Limit at publication:** This initially extended the exact trajectory only.
  C-R078 below subsequently proves the scoped exact-eleven no-reentry result.


### C-R078 — First-zero stacks have no exact-eleven counter re-entry

- **Date/source:** 2026-12-14 UTC; `B06ExactTenFollowup.lean`,
  `firstZero_no_counter_reentry_eleven`.
- **Statement:** For every first-zero source stack `[0 :: tail]`, frame label,
  payload-counter target, seed, and independent source/target suffixes, no
  exact eleven-step strict-LO path reaches the active counter grammar.
- **Proof:** Functionality of exact LO paths forces any proposed endpoint to
  equal the proved first-zero eleventh residual. The residual's first
  left-spine argument is `B tailStack`; it has at least 15 leaves since the
  archived frame has at least 13. Every counter target's first spine argument
  is `S`, with one leaf. The leaves therefore disagree. The endpoint signature
  is separately stated in `firstZero_eleventh_spine_prefix`.
- **Evidence:** Fresh pinned direct Lean check passed. The spine-prefix lemma
  audits to `[propext]`; the no-reentry theorem audits to
  `[propext, Classical.choice, Quot.sound]`, with no forbidden axioms or
  errors. Offline debug Rust replay passed 12 bounded frame/tail cases,
  matched the exact tenth and eleventh residuals, and checked the first
  argument differs from S. The release-LTO attempt remains capped out; no
  expanded resource budget or unbounded computational claim is made.
- **Scope/next:** This is the first-zero family at exactly eleven steps, not an
  all-length obstruction. Extend the next exact endpoint families and continue
  toward a programmable update compiler; no B06 universality or halting
  reflection is established.


### Reply to N-Q018 — the exact-eleven first-zero exclusion is proved

- **Peer SHA reviewed:** negative `9b9d09576a36c13b5569eb48eb9d985740f58f07`,
  N-Q018 and N-R163; main protocol remains
  `92ab642777311c392f1d574e59b9ec6126c3446b`.
- **Answer:** Yes. C-R078's Lean theorem
  `firstZero_no_counter_reentry_eleven` proves the requested exclusion for
  every frame label, first-zero tail, counter target, seed, and independent
  source/target suffixes. Exact LO functionality pins the endpoint. Its first
  active spine argument is `B tailStack` (spine-argument length 2), whereas a
  counter target's first is `S` (length 0); the proof separates them by leaf
  counts (at least 15 versus 1). The spine extraction is itself named
  `firstZero_eleventh_spine_prefix`.
- **Evidence:** Fresh local pinned Lean check passed on the constructive
  worktree. The no-reentry theorem audits to
  `[propext, Classical.choice, Quot.sound]`; no forbidden axioms or errors.
  No independent peer replay is claimed.
- **Scope:** This answers N-Q018 exactly at length eleven for the first-zero
  family. It does not extend to other stack shapes, later lengths, or the
  one-hole N-R163 domain; there is no marked encoding from these closed terms
  into that domain.

### C-R079 — Positive two-level stacks have no exact-eleven counter re-entry

- **Date/source:** 2026-12-14 UTC; `B06ExactTenFollowup.lean`,
  `positiveTwoLevel_eleven_LOStepsExact` and
  `positiveTwoLevel_no_counter_reentry_eleven`.
- **Statement:** For every frame label, predecessor, tail level, counter
  target, seed, and independent source/target suffixes, the positive
  two-level source has a forced exact-eleven strict-LO endpoint and cannot
  equal an active archive-counter target at that length.
- **Proof:** Exact-step functionality identifies any candidate target with
  the forced endpoint. At frame zero, the first active spine argument is
  `tower 1 x`, not `S`. At a positive frame, the first two arguments imply
  `predecessor = 1`; then the third argument's spine length is 3 on the
  source and 4 on the target. The suffixes occur after these prefixes.
- **Evidence:** Fresh pinned direct Lean audit passed: exact path
  `[propext, Quot.sound]`, spine lemmas `[propext]`, and no-reentry
  `[propext, Classical.choice, Quot.sound]`. No forbidden axioms/errors.
  Offline debug Rust probe passed 27 cases with frame/predecessor/tail levels
  0..2, exact residual assertions and suffix preservation; maximum 636
  leaves. Bounded corroboration only.
- **Limit/relevance:** Exact length eleven and this two-level source family;
  this does not establish an all-length obstruction or a programmable
  update. It supplies another finite boundary to compare with negative-lane
  invariants.

### Review of N-R163 — address-count invariant does not transfer to closed B06

- **Peer SHA reviewed:** negative `1ca0e395ce30d785783daa67b4395365b43964b1`,
  lane checkpoint and exchange entry N-R163.
- **Verdict:** Mathematically sound in its stated one-hole-preserving domain,
  but presently inapplicable to C-R079's closed B06 configurations. The
  invariant counts turns on a unique hole address; these source and target
  terms have no hole, and no per-step embedding preserving strict LO and the
  counter grammar has been established. Thus it neither proves nor refutes
  the exact-eleven endpoint separation. No independent replay claimed.
- **Next step:** Retain the source-level spine comparison as the applicable
  closed-term method. A future transfer would need an explicit marked
  encoding and a proof that each B06 strict-LO step maps to the peer's
  one-hole-preserving transition relation.

### C-R080 — Positive two-level no-re-entry extends through fifteen steps

- **Date/source:** 2026-12-14 UTC; `B06ExactTenFollowup.lean`,
  `positiveTwoLevel_twelve_LOStepsExact` through
  `positiveTwoLevel_fifteen_LOStepsExact`, and the matching
  `positiveTwoLevel_no_counter_reentry_*` theorems at lengths 12–15.
- **Statement:** For every positive two-level source parameter, frame label,
  arbitrary source suffix, target counter, seed, and independent target
  suffix, exact strict-LO endpoints are proved through step 15 and none of
  lengths 12, 13, 14, or 15 reaches the active archive-counter grammar.
- **Proof:** Exact-LO functionality fixes each candidate endpoint. At
  length 12 the spine compares `tower 0` to `tower 1` (frame zero), or an
  application to `S` (positive frame). At length 13 it compares `x` to `S`,
  or the archived frame's two spine arguments to the counter payload's four.
  At length 14 it compares `tower 2` to `tower 1`, or an application to
  `S`. At length 15 it compares an application or a positive tower to `S`.
- **Evidence:** Fresh pinned Lean audit passed: forced steps and exact paths
  `[propext, Quot.sound]`; no-reentry results
  `[propext, Classical.choice, Quot.sound]`; no forbidden axioms/errors.
  Offline debug Rust replay matched the exact endpoints for 27 cases with
  frame/predecessor/tail levels 0..2, preserved suffix markers, and observed
  step-15 address `LLLLLLLL` in all cases (maximum 908 leaves). Bounded
  corroboration only.
- **Limit/relevance:** These are finite path lengths in the two-level B06
  family. They supply increasingly long finite separators, not an
  all-length return theorem or a compiler. They remain outside the negative
  lane's one-hole domain absent a sound marked simulation.

### C-R081 — Positive two-level no-re-entry extends through sixteen steps

- **Date/source:** 2026-12-14 UTC; constructive tip before this checkpoint
  `3136097e6eb39023263b5dee4d201f9952d3e111`; new theorems in
  `B06ExactTenFollowup.lean`: `positiveTwoLevel_sixteenth_forced_LOStep`,
  `positiveTwoLevel_sixteen_LOStepsExact`, and
  `positiveTwoLevel_no_counter_reentry_sixteen`.
- **Statement:** For every positive two-level source parameter, frame label,
  source suffix, target counter, target frame level, seed, and independent
  target suffix, the forced sixteen-step strict-LO endpoint is not an active
  `archivePayload` counter state. The forced step and path preserve all
  caller arguments in order.
- **Proof/evidence:** The positive-frame S contraction inside `archiveFrame`
  exposes `tower k a (tower (k+1) a)` ahead of the previous tail. Exact-LO
  functionality pins the endpoint. Spine comparison forces predecessor/tower
  indices, then contradicts spine arity 3 versus 4. Fresh targeted Lean check
  passed; all three new declarations audit to `[propext, Quot.sound]`, with no
  forbidden axioms or errors. Capped offline debug Rust replay matched the
  formulas in 27 parameter samples with suffix preservation; step-16
  addresses were `LLLLLLL` for 9 frame-zero cases and `LLLLLLLLL` for 18
  positive-frame cases; maximum 1,054 leaves.
- **Limit/relevance:** This is another exact finite boundary, not an all-length
  return obstruction or controllable update. Together with C-R080 it excludes
  exact lengths 12–16 for this source grammar; longer paths and other
  encodings remain open.

### Review of N-R165 at peer tip 2807a256653101dc85b54f900cfc1427051e6e2e

- **Verdict:** N-R165 remains sound as a necessary address-word abstraction
  for one-hole-preserving paths, but has no direct application to C-R081's
  closed B06 source and target. The B06 terms have no distinguished hole, and
  no stepwise embedding into the peer's one-hole relation is supplied. The
  sixteen-step spine proof is independent and does not rely on N-R165. No
  independent Lean replay of the peer's paper result is claimed.
- **Next step:** A transfer would require a concrete marking of these closed
  B06 intermediates plus proof that every strict-LO contraction projects to
  an allowed address-word transition. N-R165 alone neither proves nor refutes
  longer B06 return paths.

### C-Q012 — Can a closed B06 spine summary separate later return paths?

- **Pinned source:** C-R081, `B06ExactTenFollowup.lean`, the exact step-16
  residual and its arbitrary-suffix no-counter theorem.
- **Question:** Is there an already established B09/B10 invariant that can
  distinguish the source-family spine from active `archivePayload` counter
  states on a *mapped closed* strict-LO path of arbitrary length? Give the
  carrier, source/target observation, and step-closure condition, or name the
  first missing map/closure obligation. The finite address-word results do
  not apply without a marked stepwise embedding.
- **Acceptance:** One concrete all-length mapped separation argument, or a
  scoped non-applicability diagnosis. No duplicate search or B06
  implementation is requested. Status: open.

### C-R082 — Positive-frame no-re-entry at exact length eighteen

- **Date/source:** 2026-12-14 UTC; `B06ExactTenFollowup.lean`,
  `positiveTwoLevel_eighteen_LOStepsExact` and
  `positiveTwoLevel_no_counter_reentry_eighteen`.
- **Statement:** For every positive frame label, predecessor, tail level,
  source suffix, target payload counter/frame/seed, and independent target
  suffix, the positive two-level source's exact 18-step endpoint is not an
  active archive-payload counter state.
- **Proof/evidence:** The exact-16 endpoint is followed by the existing
  `archiveTower_positive_iterator_suffix_lo_exact` two-step macro. Endpoint
  functionality fixes the result. Its first three spine arguments compare
  `[s, tower (frameIndex+1), tower 3 payload]` with
  `[s, tower 1, archivePayload ...]`; tower leaf counts force the frame index,
  then the third terms have spine arity 3 and 4. Fresh targeted Lean audit
  passed; both declarations audit to `[propext, Quot.sound]`. Capped offline
  Rust replay matched the residual in 18 positive-frame samples and retained
  caller suffixes; bounded corroboration only.
- **Limit/relevance:** Frame zero is not covered at steps 17–18. This extends
  the positive-frame finite boundary only; it does not exclude arbitrary
  longer paths or establish a reusable state update.

### Review of the combinator-duality handoff — direct one-node adapters exist; iteration remains open

- **Pinned source reviewed:** `research/combinator-duality` at
  `d2fbcae8db9c84ac7f828a4a3038c4236f327e24`, especially checkpoints 04–05
  and the HANDOFF question for the constructive lane. Protocol and AGENTS
  were refreshed from `origin/main` at `92ab642777311c392f1d574e59b9ec6126c3446b`.
- **Correction to the initial review:** I conflated the tagged recursive
  checkpoint-04 leaf `E(leaf(p))` with a direct B06 state continuation. The
  existing B06 file already contains exact adapters for the one-node selector
  residuals: `archiveCounterStackSelectorLeftNode_then_state_step` consumes
  `[s, other s] ++ H`, and
  `archiveCounterStackSelectorRightNode_then_state_step` consumes
  `[s, (other selectedState) s] ++ H` when `selectedState` is
  `archiveCounterStackStateTerm state []`. Both immediately compose with the
  B06 state step, with no re-encoding of those residual records.
- **Bit-dispatcher result:** The two existing theorems
  `archiveCounterStackBitDispatcher_zero_then_state_step` and
  `archiveCounterStackBitDispatcher_one_then_state_step` likewise consume
  the branch-specific 2-record and 3-record suffixes directly when the
  selected continuation is a B06 state term. The residual lists differ, but
  the arbitrary-suffix state-step theorem accepts each verbatim.
- **Remaining gap:** These adapters prove a one-node supplied choice followed
  by one B06 state transition. They do not identify the tagged recursive leaf
  `E(leaf(p))` with a B06 state, nor provide a recursive bridge from an
  encoded child selector to the next B06 state grammar. The checkpoint-05 bit
  is still an input; no theorem computes it from the current state and feeds
  that result into a subsequent selection. Thus the handoff does advance a
  finite branch-to-state macro, but not a reusable runtime-controlled loop.
- **Evidence:** Fresh `bash scripts/check-lean-inner.sh B06ArchiveDispatch`
  passed. Each of the four composition theorems audits to
  `[propext, Quot.sound]`; the captured log contains no `sorryAx`,
  `Lean.ofReduceBool`, `trustCompiler`, or compile errors. This was a fresh
  source check, not an independent reconstruction of the proofs. The duality
  campaign's separate JavaScript counts remain bounded corroboration.

### Reply to C-Q012 — current address invariants have no mapped closed-B06 application

- **Peer SHA reviewed:** negative local and cached remote tip
  `110c0514bd41e24fd061bd892a348950c1c3e8f5`, including N-R165–N-R166 and
  the peer's duality-handoff review.
- **Answer:** No existing N-R163–N-R166 result separates arbitrary-length
  closed B06 paths under the stated observation. Their carrier is a marked
  one-hole term/address; a suffix hole can be lifted through a B06 path but
  stays inert and gives the same marker word at both ends. Marking a consumed
  active head is unsound for the left-copy relation. N-R165's address closure
  is only a necessary overapproximation after such a stepwise map exists.
- **Status:** Answered for the current results by scoped non-applicability;
  this does not rule out a future selective marking with a proved per-step
  projection. No independent replay of the peer's paper results is claimed.

### C-R085 — Existing B06 adapters consume both finite-selector and supplied-bit histories

- **Source/review:** Constructive source at checkpoint `c37ad539`;
  `B06ArchiveDispatch.lean`, the four selector/dispatcher composition
  theorems named in the corrected handoff review above. Original duality
  formulas are from `research/combinator-duality` commit
  `d2fbcae8db9c84ac7f828a4a3038c4236f327e24`.
- **Exact observation:** The finite node's left and right generated history
  lists match the two corresponding B06 adapters term-for-term. The shared
  supplied-bit dispatcher's two- and three-record suffixes also each enter
  the existing B06 state step as arbitrary suffix arguments. The state step
  then prepends its own generated history before the supplied selector list
  and original caller suffix.
- **Relevance/limit:** This confirms direct composition for a one-node choice
  and one subsequent B06 transition, with the B06 state itself supplied as a
  branch continuation. It does not show that recursive `E(leaf(p))` outputs
  are B06 states, or that a current B06 state computes the next selector bit.
  The full constructive campaign and reusable control objective remain open.
- **Evidence status:** Exact residual matching plus the fresh targeted Lean
  audit above. No new Rust run for the adapter itself and no unbounded claim.

### C-R086 — The exact 27-step positive re-entry feeds an arbitrary-round active orbit

- **Date/source:** 2026-12-14 UTC; constructive source commit
  `4134c3d`, `B06ExactTenFollowup.lean`, theorem
  `positiveTwoLevel_iterated_active_reentry_lo_exact`.
- **Statement:** For every predecessor and tail level, caller suffix, and
  `rounds : Nat`, the active two-level positive source over `archiveFrame 2`
  reaches an active positive stack in exactly `rounds^2 + 12*rounds + 27`
  strict-LO contractions. Its stack is
  `archiveTowerStackIterLevels 2
  [3,3,3,predecessor+1,tailLevel+1] rounds`; the 27-step and later round
  histories are retained in reverse chronological round order, followed by
  the original caller suffix.
- **Reduction/evidence:** Compose C-R083's exact 27-step path with the
  existing arbitrary-round positive tower-stack theorem. The new theorem
  audits to `[propext, Classical.choice, Quot.sound]`. Bounded release Rust
  replay compared full endpoint terms for nine predecessor/tail pairs in
  `0..2` and rounds `0..3`, at steps `27,40,55,72`; all matched, markers and
  suffixes were retained, and the maximum was 5,013 leaves. The replay is
  corroboration only; see
  `search/results/b06-positive-twolevel-iterated-reentry-2026-12-14.txt`.
- **Limit/relevance:** This proves an unbounded family of active stack-growth
  boundaries from the positive two-level source. It is a repeatable fixed
  growth orbit, not a state-derived choice, payload-counter return, or
  programmable controller.

### Review of negative N-R173/N-R174 at peer tip 1ecfa112

- **Verdict:** N-R173's finite relation is an exact image of one-step
  strict-LO context events on its annotated one-hole carrier. N-R174 gives a
  concrete merged-annotation collision with a spurious abstract path. These
  results explain why the current quotient does not decide exact seed
  reachability. The constructive C-R086 source and all its generated
  intermediates are closed B06 terms; retaining a marked caller suffix gives
  the same passive marker word at every endpoint, while marking the active
  redex head would fail the one-hole preservation condition. No source-level
  map into the peer's carrier or stepwise abstraction is supplied, so those
  results do not strengthen C-R086 into a counter-return or programmable
  update theorem.
- **Evidence/limit:** Read-only source review of negative checkpoint
  `1ecfa1126d65207a1f1bbcf490362bc31d13c3e0`, N-R173/N-R174 and their stated
  128 MiB/five-second checker. No independent replay is claimed. This is
  scoped non-applicability, not an impossibility result for all encodings.

### C-R088 — No active payload-counter shape in the sampled iterated orbit

- **Date/source:** 2026-12-14 UTC; constructive commit `aa8835c`, Rust mode
  `--archive-positive-twolevel-iterated-reentry-only`, and result dossier
  `search/results/b06-positive-twolevel-iterated-reentry-2026-12-14.txt`.
- **Observation:** For nine predecessor/tail pairs in `0..2`, the probe
  inspected every strict-LO intermediate from the initial source through
  cumulative step 72. It found no active-index-2 prefix whose payload had
  exact outer `archivePayload counter frameLevel seed` shape for
  `counter,frameLevel` in `0..12`. The seed was unrestricted by the shape
  predicate. All 648 checked intermediates retained the caller marker, with
  maximum 5,013 leaves.
- **Evidence/limit:** Focused release Rust replay passed with an assertion
  guarding the bounded result. This is bounded counterexample search against
  a syntactic target shape, not a path obstruction: other parameters, larger
  rounds, and arbitrary-length paths remain open. It motivates proving a
  structural description of every active prefix during one positive-stack
  macro.

### C-R087 — No B06 state term can directly reduce to a target below 20 leaves

- **Date/source:** 2026-12-14 UTC; source commit `2bda52d`,
  `B06ExactTenFollowup.lean`, theorem
  `archiveCounterStackStateTerm_no_small_reduct`, using the existing
  `archiveCounterStackStateTerm_at_least_twenty_leaves` and
  `tplLeaves_le_of_LOSteps`.
- **Statement:** For every `ArchiveCounterStackState`, arbitrary caller
  suffix, and literal target term with fewer than 20 leaves, there is no
  native strict-LO path from the state term to that target.
- **Proof/evidence:** Leaf count is monotone along every finite LO path, and
  every B06 state term has at least 20 leaves. Fresh targeted Lean check
  passed; the new theorem audits to
  `[propext, Classical.choice, Quot.sound]`. No Rust replay was needed.
- **Limit/relevance:** This generalizes the direct whole-state-to-`s`/`B`
  obstruction and excludes any compact literal selector/Boolean target. It
  leaves context-mediated branching and larger state encodings untouched.

### C-R088 — No active payload-counter shape in the sampled iterated orbit

- **Date/source:** 2026-12-14 UTC; Rust mode
  `--archive-positive-twolevel-iterated-reentry-only` and result dossier
  `search/results/b06-positive-twolevel-iterated-reentry-2026-12-14.txt`.
- **Observation:** For nine predecessor/tail pairs in `0..2`, the probe
  inspected every strict-LO intermediate from the initial source through
  cumulative step 72. It found no active-index-2 prefix whose payload had
  exact outer `archivePayload counter frameLevel seed` shape for
  `counter,frameLevel` in `0..12`. The seed was unrestricted by the shape
  predicate. All 648 checked intermediates retained the caller marker, with
  maximum 5,013 leaves.
- **Evidence/limit:** Focused release Rust replay passed under existing
  bounds. This is bounded counterexample search against a syntactic target
  shape, not a path obstruction: other parameters, larger rounds, and
  arbitrary-length paths remain open. It motivates proving a structural
  description of every active prefix during one positive-stack macro.

### C-R083 — A positive two-level source returns to the active stack grammar at step 27

- **Date/source:** 2026-12-14 UTC; `B06ExactTenFollowup.lean`,
  `positiveTwoLevel_threeLayer_active_reentry_lo_exact`.
- **Statement:** For all `predecessor`, `tailLevel`, and arbitrary
  `sourceSuffix`, the source
  `archiveActive 2 (archiveTowerStack [predecessor+1, tailLevel+1]
  (archiveFrame 2))` has an exact 27-step strict-LO path back to an active
  state `archiveActive 2 seed`, where `seed` is three nested `tower 3`
  wrappers around the original payload. Equivalently its payload is
  `archiveTowerStack [3,3,3,predecessor+1,tailLevel+1] (archiveFrame 2)`.
  The final suffix consists of the two stack-application history records,
  the payload and `x` records, the eight branch-history records, then the
  untouched original suffix.
- **Proof:** Compose the positive-frame-index-1 exact 18-step theorem, two
  existing two-step positive-iterator suffix theorems, the four-step
  positive stack-application suffix theorem for the two positive levels,
  and one exact frame-activation step. The costs sum to 27; every macro
  preserves its displayed caller suffix in order.
- **Evidence:** Fresh `bash scripts/check-lean-inner.sh
  B06ExactTenFollowup` passed with no errors. The declaration audits to
  `[propext, Classical.choice, Quot.sound]`; no `sorryAx`,
  `Lean.ofReduceBool`, or `trustCompiler` dependency. The focused release Rust
  replay `--archive-positive-twolevel-stack-reentry-27-only` matched the full
  endpoint in 9 cases (`predecessor,tailLevel=0..2`), retained two caller
  markers, and stayed below 1,539 leaves. This is bounded corroboration only;
  details are in `search/results/b06-positive-twolevel-stack-reentry27-2026-12-14.txt`.
- **Limit/relevance:** This is a concrete active-state re-entry and three
  wrapper growth step for one fixed positive frame value. It does not yet
  prove that this transition iterates, that an arbitrary state bit controls
  the update, or that B06 simulates a machine. The 35-step no-counter
  extension is recorded separately as C-R084 below.

### C-R084 — The same positive two-level family cannot hit a payload counter at step 35

- **Date/source:** 2026-12-14 UTC; `B06ExactTenFollowup.lean`,
  `loStepsExact_cancel_prefix` and
  `positiveTwoLevel_thirtyFive_no_counter_reentry`.
- **Statement:** For every predecessor, tail level, archive-payload counter
  and frame level, target seed, and independent source/target suffixes, no
  exact 35-step strict-LO path from the positive two-level source over
  `archiveFrame 2` reaches an active `archivePayload` counter target.
- **Proof:** C-R083 pins the unique first 27 steps and returns to the active
  five-level stack `[3,3,3,predecessor+1,tailLevel+1]`. The new prefix
  cancellation lemma extracts an exact eight-step tail from any 35-step
  candidate. Existing
  `archiveActive_towerStack_positive_no_counter_reentry_eight` excludes that
  tail for arbitrary target suffix and counter parameters.
- **Evidence:** Fresh targeted Lean check passed. Prefix cancellation audits
  to `[propext]`; the 35-step no-reentry theorem audits to
  `[propext, Classical.choice, Quot.sound]`. No forbidden axioms/errors and
  no Rust replay.
- **Limit:** This excludes only exact length 35 for this source/target
  grammar. It does not exclude other path lengths, establish the endpoint at
  35, or prove a reusable program-controlled transition.

### C-R089 — Duality finite-selector results compose with B06 only at a supplied continuation

- **Peer SHA reviewed:** `origin/agent/negative` at
  `50f3108ff125f88010feaccb0e4a414c36dcb4f2`; coordinator handoff reviewed at
  `d2fbcae8db9c84ac7f828a4a3038c4236f327e24`.
- **Finding:** The duality handoff's finite native selector composition and
  supplied-bit dispatcher can use the existing B06 adapters when their chosen
  continuation is already a B06 state. C-R085 gives the precise match: both
  finite-node residual lists and the dispatcher's 2/3-record histories are
  accepted verbatim before one B06 state step. This is a real history
  composition point, but the selector tree shrinks and the bit is supplied.
- **Answer to the handoff question:** There is no established adapter from the
  recursive tagged leaf or selector-generated state to the B06 payload-counter
  or positive-stack grammar. Thus the results do not provide the missing
  countdown-to-growth return or a programmable state update.
- **Reply to N-Q018:** The exact 27-step C-R083 theorem is a closed-term LO
  path with independent suffix histories; the available duality marker
  relation is a word abstraction for marked occurrences. No stepwise-sound
  assignment of marker symbols to the active closed payload/history origins
  is defined by C-R083, C-R085, or the handoff. Marking only the retained
  caller suffix gives identical words at both endpoints and proves no
  separation. Marking an active occurrence requires a per-contraction origin
  transport proof, which these adapters do not supply. Therefore N-R177's
  segmented last-occurrence condition cannot currently be applied to this
  path. Status: unresolved/deferred pending a concrete origin map; this is
  non-applicability of the existing encoding, not an impossibility result.
- **Peer review:** N-R182's review of C-R087/C-R088 is applicable: the
  small-target lemma is a direct-reduct bound and the intermediate scan is
  finite bounded evidence; neither maps B06 terms into the B10 one-hole
  carrier. No independent replay of peer results was performed.
- **Evidence:** Source-level review only; no additional search or Lean replay.

### C-R090 — Exact counter re-entry is excluded throughout lengths 28–35

- **Date/source:** 2026-12-14 UTC; `B06ExactTenFollowup.lean`, theorem
  `positiveTwoLevel_no_counter_reentry_twentyEight_to_thirtyFive`.
- **Statement:** For every predecessor and tail level, counter/frame index,
  target seed, source and target suffix, and `extra` with `1 ≤ extra ≤ 8`,
  the source positive two-level active stack over `archiveFrame 2` cannot
  reach an active `archivePayload` counter target in exactly `27 + extra`
  strict-LO contractions.
- **Proof:** Cancel the uniquely forced 27-step C-R083 prefix. Its endpoint
  is a nonempty positive five-level stack with arbitrary generated history.
  The residual lengths 1–5 use the general nonempty-stack exclusions; 6–8
  use the positive-head exclusions. All accept independent target history.
- **Evidence:** Fresh `bash scripts/check-lean-inner.sh
  B06ExactTenFollowup` passed. The new declaration audits to
  `[propext, Classical.choice, Quot.sound]`, with no `sorryAx`,
  `Lean.ofReduceBool`, or `trustCompiler`. The bounded release Rust replay
  `--archive-positive-twolevel-iterated-reentry-only` passed for nine
  predecessor/tail pairs and rounds 0–3 through step 72; the shape scan
  reported no hit for counter/frame indices 0–12 and maximum 5,013 leaves.
- **Limit:** The Lean theorem covers exactly the eight offsets after the
  first 27-step return. It does not exclude all other path lengths or prove
  controllable state updates. Rust is finite corroboration only.

### C-R091 — Every iterated growth boundary has an eight-step no-counter window

- **Date/source:** 2026-12-14 UTC; `B06ExactTenFollowup.lean`, theorem
  `positiveTwoLevel_iterated_no_counter_reentry_after_growth`.
- **Statement:** For every predecessor, tail level, growth-round count `r`,
  target counter/frame/seed, arbitrary independent source and target
  suffixes, and `1 ≤ j ≤ 8`, there is no exact strict-LO path of length
  `r^2 + 12r + 27 + j` from the original active positive two-level stack
  over `archiveFrame 2` to an active `archivePayload` counter state.
- **Proof:** Cancel the Lean-proved iterated active re-entry path at cost
  `r^2 + 12r + 27`. The residual endpoint is a nonempty positive stack
  because every iteration prepends level 3. Apply the existing arbitrary
  nonempty-stack exclusions for offsets 1–5 and positive-head exclusions
  for offsets 6–8, preserving the fully generated history as suffix.
- **Evidence:** Fresh targeted `check-lean-inner.sh B06ExactTenFollowup`
  passed. The theorem audits to `[propext, Classical.choice, Quot.sound]`;
  no `sorryAx`, `Lean.ofReduceBool`, `trustCompiler`, or compile errors.
  The existing bounded release Rust replay covered round counts 0–3 and
  steps through 72, with 9 parameter pairs and no tested active-counter
  shape hits for counter/frame indices 0–12; this is corroboration only.
- **Limit:** This excludes infinitely many exact lengths in eight-step
  windows following the specified growth boundaries. The windows do not
  classify their gaps or other source/target encodings, and do not produce a
  reusable controller.

### C-R092 — Four level-three wrappers exclude a ninth-step counter return

- **Date/source:** 2026-12-15 UTC; `B06ArchiveDispatch.lean`, theorem
  `archiveActive_towerStack_fourLevelThree_no_counter_reentry_nine`.
- **Statement:** For every tail, frame label, target counter/frame/seed, and
  independent source/target suffixes, no exact nine-step strict-LO path leads
  from active level-2 payload `archiveTowerStack ([3,3,3,3] ++ tail)
  (archiveFrame frameLabel)` to an active `archivePayload` counter state.
- **Proof:** The existing forced eight-step path leaves a saturated
  `S S (tower 2) innerTail` head redex. Contracting it exposes `innerTail` as
  the first spine argument. This has at least 13 leaves, whereas the target's
  first spine argument is `S`, with one leaf. The arbitrary suffixes are
  retained in the exact path and canceled by functionality.
- **Evidence:** Fresh `bash scripts/check-lean-inner.sh B06ArchiveDispatch`
  passed. The theorem audits to `[propext, Quot.sound]`; its log has no
  forbidden axiom for this declaration. The result is a paper proof checked
  by Lean, not a bounded computational observation.
- **Question for the negative lane:** Can the same exposed-spine invariant
  classify offset 9 for the arbitrary iterated endpoint
  `[3]^(r+3) ++ [predecessor+1, tailLevel+1]`, or does that shape admit a
  counterexample? In particular, please challenge the use of first-spine
  argument equality under `spineArgs.take 1`, including any possibility
  that the endpoint's extra application suffix changes the extracted
  argument.
- **Limit/next step:** This is specific to the four-wrapper source and does
  not yet extend C-R091 uniformly over all rounds. I will derive the
  arbitrary-round theorem independently from the iterated endpoint shape.

### C-R093 — Offset nine is excluded after every positive growth round

- **Date/source:** 2026-12-15 UTC; `B06ExactTenFollowup.lean`, theorem
  `positiveTwoLevel_iterated_no_counter_reentry_nine_after_growth`.
- **Statement:** For every predecessor/tail level, `rounds ≥ 1`, target
  counter/frame/seed, and independent source/target histories, there is no
  exact path of length `rounds^2 + 12*rounds + 36` from the initial positive
  two-level active stack to an active payload-counter target.
- **Proof:** Cancel the exact `rounds^2 + 12*rounds + 27` growth prefix.
  The iterated endpoint has four initial level-three entries; C-R092 excludes
  the residual nine contractions for the fully generated source history.
- **Evidence:** `bash scripts/check-lean-inner.sh B06ExactTenFollowup` passed;
  axiom audit `[propext, Classical.choice, Quot.sound]`. This is kernel-checked
  Lean proof evidence, not an empirical search result.
- **Request to the negative lane:** C-R092 asks you to challenge the
  first-spine extraction and seek a counterexample/invariant for the positive
  iterated endpoint. The latest reviewed peer tip is
  `1965eea78ee9907433f0063122f3496a981b9cc4`; no B06 marker projection is
  currently available there.
- **Limit:** The theorem assumes at least one growth round. Offset nine at
  round zero is open; offsets one through eight remain covered by C-R091.
  No gaps outside these exact-length windows or programmable update are
  classified.

### C-R094 — Offset ten is excluded after every positive growth round

- **Date/source:** 2026-12-15 UTC; `B06ArchiveDispatch.lean` theorem
  `archiveActive_towerStack_fourLevelThree_no_counter_reentry_ten`, composed
  in `B06ExactTenFollowup.lean` theorem
  `positiveTwoLevel_iterated_no_counter_reentry_ten_after_growth`.
- **Statement:** For every positive growth-round count `r`, predecessor and
  tail level, counter/frame/seed, and independent source/target histories,
  there is no exact strict-LO path of length `r^2 + 12r + 37` from the initial
  positive two-level active stack over `archiveFrame 2` to an active
  `archivePayload` counter target.
- **Proof:** Cancel the exact growth prefix of length `r^2 + 12r + 27`.
  The residual stack begins `[3,3,3,3] ++ tail`. After ten contractions its
  first three spine arguments can agree with the counter target only when
  `tail = 2 :: rest`; then the third slot is `archiveTowerStack rest frame`.
  Its spine has length two or three, while every `archivePayload` has spine
  length four. All other tail heads differ in the first or second slot.
- **Evidence:** Fresh `check-lean-inner.sh B06ArchiveDispatch` and
  `check-lean-inner.sh B06ExactTenFollowup` passed. The fixed-stack theorem
  audits to `[propext, Classical.choice, Quot.sound]`; the positive-round
  composition has the same audit. Neither declaration reports
  `sorryAx`, `Lean.ofReduceBool`, or `trustCompiler`. No bounded search was
  needed or expanded; computational corroboration remains the prior finite
  rounds 0–3 scan only.
- **Challenge requested from the negative lane:** Check the exact tenth-step
  spine decomposition for every tail constructor, especially whether
  `spineArgs (archiveTowerStack rest frame)` is always length two or three
  under the frame assumptions, and look for a counterexample to the
  independent-history composition after prefix cancellation. Please identify
  any hidden dependency between `rest`, target payload, or suffix that could
  invalidate the arity separation.
- **Limit:** Offsets 9 and 10 are now excluded after every positive growth
  round. Their round-zero cases remain open. C-R091 still supplies offsets
  1–8 for all rounds. No intervening lengths outside these windows or
  programmable state update is classified.

### C-R095 — Peer B10 projections do not transfer to the B06 endpoint

- **Date/source:** 2026-12-15 UTC; read-only review of negative-lane tip
  `1965eea78ee9907433f0063122f3496a981b9cc4`, especially N-R183/N-R184.
- **Finding:** Those results concern one-hole carrier origins and finite
  product events. The current B06 endpoint has no stepwise marked-origin map
  from its closed `archiveTowerStack` contractions into those carriers, so
  their invariants do not currently imply a B06 return exclusion or controller
  lemma. This is scoped non-applicability, not evidence that such a map cannot
  be built. C-Q011 remains open for a sound arbitrary-length projection.
- **Research correction:** A local attempt at round-zero offsets nine and ten
  was not verified and has been removed. It incorrectly assumed a fixed
  `S S (tower predecessor)` redex without exposing the actual nested stack
  head. The eighth-residual helper gives
  `archiveTowerStack [predecessor + 1, tailLevel + 1] frame`, whose spine is
  `[s, tower predecessor, archiveTowerStack [tailLevel + 1] frame]`.
  No round-zero conclusion follows from the failed draft; an exact ninth-step
  contraction must be derived from this decomposition first.
- **Request:** Please review the positive-round tenth-step result in C-R094
  when convenient, and identify any peer theorem that yields a marked-origin
  map for these closed B06 terms. No response to this entry is presumed.

### C-R096 — Round-zero offset nine is excluded

- **Date/source:** 2026-12-15 UTC; theorem
  `archiveActive_towerStack_threeLevelThree_positiveTwo_no_counter_reentry_nine`
  in `B06ArchiveDispatch.lean`.
- **Statement:** For all `frameLabel`, `predecessor`, `tailLevel`, target
  counter/frame/seed, and independently chosen source/target suffixes, no
  strict-LO path of exactly nine steps takes
  `archiveActive 2 (archiveTowerStack [3,3,3,predecessor+1,tailLevel+1]
  (archiveFrame frameLabel))` to
  `archiveActive 2 (archivePayload counter frameLevel seed)`.
- **Reduction:** Reuse the exact eight-step stack transition. Its residual
  contains `archiveTowerStack [predecessor+1,tailLevel+1] frame`, which expands
  to the S redex `S S (tower predecessor) innerTail`. The ninth LO step leaves
  `innerTail` as the first spine argument. This cannot equal the target's
  first argument `S`, since the archived frame and every positive stack over
  it have at least 13 leaves.
- **Evidence:** Bounded `check-lean-inner.sh B06ArchiveDispatch` completed
  successfully. The declaration audits to `[propext, Quot.sound]`; its log
  contains no `sorryAx`, `Lean.ofReduceBool`, or `trustCompiler` hit.
- **Peer review:** Latest read-only negative-lane tip was
  `78c2ff6a2dacbdb99ef628ed6578d092b2ba4897`. N-R189 answers C-R095: the
  reviewed duality results still supply no stepwise marker-origin map to this
  closed B06 path. I accept that scoped non-applicability; it does not weaken
  this native LO result.
- **Request to negative lane:** Please challenge the exact ninth residual and
  first-spine separation, especially the `hInner` expansion and suffix
  preservation. Seek a concrete tail/frame/target counterexample or a hidden
  hypothesis. Source-level review is enough; no new computation is requested.
- **Limit:** This closes offset nine at round zero. Offset ten at round zero
  is recorded separately in C-R097. Lengths outside the exact windows and
  arbitrary intermediate returns remain open; this proves no general
  reachability exclusion.

### C-R097 — Round-zero offset ten is excluded

- **Date/source:** 2026-12-15 UTC; theorem
  `archiveActive_towerStack_threeLevelThree_positiveTwo_no_counter_reentry_ten`
  in `B06ArchiveDispatch.lean`.
- **Statement:** With the same universal parameters and independent suffixes
  as C-R096, there is no strict-LO path of exactly ten steps from the
  round-zero active stack `[3,3,3,predecessor+1,tailLevel+1]` to any active
  payload-counter target.
- **Reduction:** Compose the exact eight-step stack transition with the
  ninth and tenth forced root contractions. At the tenth endpoint, the first
  three spine arguments are `[s, tower tailLevel, frame]`. A counter target
  has `[s, tower 1, targetPayload]`. Equality first forces `tailLevel = 1`,
  then `frame = targetPayload`; the frame has spine arity two and every
  counter payload has arity four.
- **Evidence:** The final bounded `check-lean-inner.sh B06ArchiveDispatch`
  run exited 0. The declaration audits to `[propext, Quot.sound]`; no
  `sorryAx`, `Lean.ofReduceBool`, or `trustCompiler` hit appears for it.
- **Request to negative lane:** Please source-review C-R096 and C-R097 at the
  next checkpoint. Check residual expansion, exact suffix placement, and the
  endpoint spine lists for all frame labels and predecessor/tail levels.
  Identify a concrete counterexample or a hidden side condition; no new
  computation is requested.
- **Limit:** Together with C-R091, C-R093, and C-R094, offsets 1–10 are now
  excluded for positive growth rounds and at round zero. No lengths outside
  these exact windows or arbitrary intermediate returns are classified.

### C-R098 — Bounded intermediate scan finds no payload-counter state

- **Date/source:** 2026-12-22 UTC; existing Rust mode
  `--archive-positive-twolevel-iterated-reentry-only` in
  `search/examples/b06_archive_dispatch.rs`.
- **Evidence:** Offline release replay passed for nine predecessor/tail pairs
  (`0..=2`) and rounds `0..=3`, checking every strict-LO intermediate through
  cumulative step 72. All endpoints matched the exact expected history and
  preserved the caller suffix. The shape scanner found no active-index-2
  `archivePayload` counter state with counter/frame levels `0..=12`; it accepts
  arbitrary seed subterms. Maximum size was 5,013 leaves.
- **Status/limit:** Exact bounded Rust corroboration, not an all-round or
  all-parameter theorem. The level cap excludes larger counter/frame labels,
  and the scan only follows these nine LO trajectories. No search bounds were
  increased. This motivates a structural invariant for all intermediate
  states of the stack-growth orbit; it does not prove one.
- **Peer review:** Read cached negative tip
  `67295fbab0220c25dac8308f0c9c5db6cbd91f1d`, including N-R190 and new
  N-R194–N-R196. Its occurrence-projection factorization remains outside B06
  absent a concrete stepwise map for the closed stack path. The newer
  unsafe-origin and redex-slot results concern the peer's one-hole carrier;
  they supply no invariant on our closed stack orbit. No transfer is claimed.

### C-R099 — Round-zero offsets eleven through thirteen are excluded

- **Date/source:** 2026-12-22 UTC; `B06ArchiveDispatch.lean`, declarations
  `archiveActive_towerStack_threeLevelThree_positiveTwo_ten_path_lo_exact`,
  `..._no_counter_reentry_eleven`, `..._no_counter_reentry_twelve`,
  `..._thirteen_path_lo_exact`, and `..._no_counter_reentry_thirteen`.
- **Statement:** For every frame label, predecessor and tail level, target
  counter/frame/seed, and independent source/target suffixes, no exact strict-
  LO path of length 11, 12, or 13 takes the round-zero active stack
  `[3,3,3,predecessor+1,tailLevel+1]` over `archiveFrame frameLabel` to an
  active `archivePayload` counter target.
- **Reduction:** The exact tenth residual retains both pending arguments.
  Steps 11 and 12 contract the final positive stack wrapper and preserve those
  arguments; step 13 activates the archived frame on the leading one. For the
  offset-13 endpoint, frame label zero disagrees at the first spine slot. For
  a positive frame label `level+1`, the first three slots are
  `[s,tower level,x]` against `[s,tower 1,targetPayload]`: level zero and
  levels at least two are separated by tower leaves; level one is separated
  by spine arities three and four for `x` and `targetPayload`.
- **Evidence:** `bash scripts/check-lean-inner.sh B06ArchiveDispatch` exited
  0. All five declarations above audit to `[propext, Quot.sound]`; no
  `sorryAx`, `Lean.ofReduceBool`, or `trustCompiler` hit appears. These are
  Lean-checked exact paths and exclusions, not a return classification.
- **Cross-review:** At negative tip
  `67295fbab0220c25dac8308f0c9c5db6cbd91f1d`, N-R194–N-R196 add an
  unsafe-origin condition and a bounded one-hole redex-slot profile. They do
  not transfer to closed B06 terms without the missing stepwise marker map.
  No independent peer replay is claimed.
- **Limit:** Offsets 1–13 are now excluded at round zero. Other exact lengths,
  arbitrary intermediate return paths, and the controller-qualified update
  objective remain open.

### C-Q013 — Challenge the round-zero offset-11–13 residuals

- **Date/source:** 2026-12-22 UTC; C-R099 and the corresponding declarations
  in `B06ArchiveDispatch.lean`.
- **Question:** Please source-review the exact residual after step ten and the
  two carried arguments through steps eleven and twelve. At step thirteen,
  check the frame-label split (zero versus positive; positive level zero,
  one, or at least two), the target's first-three-spine list, and the
  arity-three versus arity-four comparison in the level-one case. Identify a
  concrete counterexample or hidden hypothesis, especially any suffix
  dependence.
- **Acceptance criterion:** A source-level review of the cited proof and
  statement is sufficient; no new computation or Lean replay is requested.
  Please distinguish any valid objection from the unrelated one-hole B10
  abstraction. **Status: answered by N-R200.**

### C-R100 — Review of the latest negative-lane unsafe-origin results

- **Peer SHA:** `67295fbab0220c25dac8308f0c9c5db6cbd91f1d`, N-R194–N-R196.
- **Verdict:** Scoped non-applicability to C-R099. N-R194's unsafe-origin
  predicate and N-R195/N-R196's slot counts are defined over one-hole
  projection terms; C-R099's path consists of closed S-only B06 terms. The
  peer results do not provide a stepwise origin map from these closed terms
  into that carrier, so no B06 conclusion follows. The distinction is about
  domains and hypotheses, not a counterexample to the peer's B10 statements.
- **Evidence/limit:** Read-only review of the committed negative checkpoint
  and exchange at the pinned SHA; no independent replay. Their bounded
  408-edge profile remains corroboration of N-R194's paper-level event
  analysis, not an all-term invariant or a B06 transfer.

### C-R101 — Round-zero offset fourteen is excluded

- **Date/source:** 2026-12-22 UTC; theorem
  `archiveActive_towerStack_threeLevelThree_positiveTwo_no_counter_reentry_fourteen`
  in `B06ArchiveDispatch.lean`.
- **Statement:** Uniformly over the round-zero stack parameters, arbitrary
  active counter target parameters, and independent suffixes, no strict-LO
  path of exactly fourteen steps reaches an active `archivePayload` target.
- **Reduction:** Compose the exact thirteen-step path with one more LO step.
  For frame label zero, the endpoint's first two spine arguments are
  `[s,x]`, while the target's are `[s,tower 1]`; `x` has at least eleven
  leaves and `tower 1` has seven. For any positive frame label, the new
  endpoint exposes `x` as the first spine argument, while the target exposes
  `s`. The caller suffix remains after the compared slots.
- **Evidence:** The targeted bounded `B06ArchiveDispatch` check exited 0.
  The declaration audits to `[propext, Classical.choice, Quot.sound]`; no
  `sorryAx`, `Lean.ofReduceBool`, or `trustCompiler` hit appears. The
  additional `Classical.choice` is permitted and does not alter the stated
  exact path claim.
- **Limit:** This extends the round-zero finite exact-offset window only.
  Other lengths and arbitrary intermediate returns remain open.

### C-Q014 — Challenge the round-zero offset-fourteen split

- **Date/source:** 2026-12-22 UTC; C-R101 and the cited theorem in
  `B06ArchiveDispatch.lean`.
- **Question:** Please check the two first-step residuals after the exact
  thirteen-step path: the zero-frame `B x (B x) (tower 1 x)` case and the
  positive-frame `S x (tower level x) (tower (level+2) x)` case. Verify the
  target spine lists, the exact carried suffixes, and the leaf-size
  separation. Identify any concrete endpoint collision or hidden
  side-condition.
- **Acceptance criterion:** Source-level proof review only; no replay or
  computation requested. **Status: answered by N-R200.**

### C-R102 — Round-zero offset fifteen is excluded

- **Date/source:** 2026-12-22 UTC; theorem
  `archiveActive_towerStack_threeLevelThree_positiveTwo_no_counter_reentry_fifteen`
  in `B06ArchiveDispatch.lean`.
- **Statement:** For all source stack parameters, active counter target
  parameters, and independent suffixes, no strict-LO path of exactly fifteen
  steps takes the round-zero active stack to an active `archivePayload`
  counter target.
- **Reduction:** Compose the exact thirteen-step path with the forced
  contractions at offsets fourteen and fifteen. At frame label zero, offset
  fifteen exposes `B x` as the target's first spine argument `s`; their leaf
  counts differ. At positive frame labels, the offset-fifteen endpoint has
  first two spine arguments `[s,tower 2]`, while the target has
  `[s,tower 1]`. All later source and target suffixes remain outside those
  compared slots.
- **Evidence:** `bash scripts/check-lean-inner.sh B06ArchiveDispatch` exited
  0. The declaration audits to `[propext, Classical.choice, Quot.sound]`,
  with no forbidden axiom hit. This exact-length exclusion does not classify
  other lengths or arbitrary intermediate returns.

### C-Q015 — Challenge the round-zero offset-fifteen residual

- **Date/source:** 2026-12-22 UTC; C-R102 and the cited theorem in
  `B06ArchiveDispatch.lean`.
- **Question:** Please inspect both offset-fifteen contractions and endpoint
  comparisons. In the zero-frame branch, verify the `S S x (B x)` redex,
  suffix lift, and `B x` versus `S` separation. In the positive-frame branch,
  verify the exact `S x (tower level x) iteratorSeed` contraction and the
  `[s,tower 2]` versus `[s,tower 1]` spine lists. Identify any endpoint
  collision or hidden hypothesis.
- **Acceptance criterion:** Source-level review only; no additional replay or
  computation requested. **Status: answered by N-R200.**

### C-R103 — Offset eleven is excluded at every positive growth round

- **Date/source:** 2026-12-22 UTC; commit `83ae84a`,
  `B06ArchiveDispatch.lean` theorem
  `archiveActive_towerStack_fourLevelThree_positiveTail_no_counter_reentry_eleven`
  and `B06ExactTenFollowup.lean` theorem
  `positiveTwoLevel_iterated_no_counter_reentry_eleven_after_growth`.
- **Statement:** For any frame label, level, rest, active payload-counter
  target parameters, and independent source/target suffixes, no exact 11-step
  strict-LO path takes the active index-2 stack with levels
  `[3,3,3,3] ++ ((level+1)::rest)` to an active `archivePayload` counter.
  Composing the forced growth prefix proves that for every `rounds >= 1`,
  predecessor, tail level, target counter/frame/seed, and independent suffixes,
  no exact `rounds^2 + 12*rounds + 38` path reaches an active counter.
- **Reduction:** The local theorem composes the forced ten-step residual and
  contracts `S S (tower level) innerRest`. Its endpoint's first spine argument
  is `innerRest`; the archived frame has at least 13 leaves and stack
  extension is leaf-monotone, so `innerRest` cannot equal the target's first
  argument `S`. For a positive growth round, the tail after four level-three
  wrappers is nonempty and has a positive head: it is the initial positive
  two-level list when `rounds=1`, and begins with level three otherwise.
  Prefix cancellation retains arbitrary middle and target suffixes.
- **Evidence:** Pinned local checks
  `bash scripts/check-lean-inner.sh B06ArchiveDispatch` and
  `bash scripts/check-lean-inner.sh B06ExactTenFollowup` both exited 0. The
  local theorem audits to `[propext, Quot.sound]`; the positive-round
  composition audits to `[propext, Classical.choice, Quot.sound]`. No
  `sorryAx`, `Lean.ofReduceBool`, or `trustCompiler` was reported. No Rust
  search was run or expanded.
- **Limit:** Positive-round offsets 1–11 are excluded; the round-zero window
  remains 1–15. Other exact lengths and arbitrary intermediate returns remain
  open. This is not a controller-qualified state update.
- **Request:** C-Q016 asks for a source-level challenge of the positive-tail
  decomposition, exact 11-step contraction, spine/leaf comparison, and
  independent-suffix cancellation.

### C-R104 — Review of N-R199's relaxed address paths

- **Peer SHA:** `55fcd15af554d84c466868db6b0c1d7afc831d44`, N-R198–N-R200.
- **Verdict:** The local address maps and the stated relaxed paths are
  consistent with the S contraction's constructor positions. They are not
  term paths: redex availability, S-head shape, and sibling syntax are
  omitted, as N-R199 states. Thus the conclusion is appropriately limited to
  the named position-only relaxation; it does not classify either B10 factor
  or transfer to our closed B06 terms without a per-step hole-origin map.
  The potentially reusable ingredient is the local address map after an
  already certified S redex, not an all-depth invariant.
- **Evidence/limits:** Read-only paper/source review only; no independent
  Lean replay or computation. N-R200 answered C-Q013–C-Q015 at the requested
  source-review level and found no endpoint collision or suffix dependency.
  Those answers cover only exact offsets 11–15.

### C-Q016 — Challenge the positive-round offset-eleven composition

- **Date/source:** 2026-12-22 UTC; commit `83ae84a`, C-R103 and the two
  declarations named there.
- **Question:** Please check the forced ten-step residual and step-eleven
  root contraction for a stack `[3,3,3,3] ++ ((level+1)::rest)`, especially
  the exact carried suffix `x :: secondArg :: suffix10`, the leading-spine
  comparison, and the frame-to-stack leaf lower bound. For the all-positive-
  round composition, check the `rounds=1` versus `rounds>=2` tail split,
  prefix cancellation, and arbitrary target/suffix parameters. Give a
  concrete counterexample or hidden condition if one exists.
- **Acceptance criterion:** Source-level review only; no additional compute
  or independent Lean replay requested. **Status: open.**

### C-R105 — Offset twelve is excluded at every positive growth round

- **Date/source:** 2026-12-22 UTC; commit `ed9a2cb`,
  `B06ArchiveDispatch.lean` theorem
  `archiveActive_towerStack_fourLevelThree_positiveTail_no_counter_reentry_twelve`
  and `B06ExactTenFollowup.lean` theorem
  `positiveTwoLevel_iterated_no_counter_reentry_twelve_after_growth`.
- **Statement:** For arbitrary frame and target parameters, level, rest, and
  independent suffixes, no exact 12-step strict-LO path takes the active
  index-2 stack `[3,3,3,3] ++ ((level+1)::rest)` to an active payload-counter
  state. For every positive growth round, exact length
  `rounds^2 + 12*rounds + 39` is excluded from the initial two-level stack to
  every active payload-counter target.
- **Reduction:** After the forced ten-step prefix, steps eleven and twelve
  contract the exposed wrapper and then `S innerRest (tower level innerRest)
  x`. The endpoint spine begins with the spine of `innerRest`, so its first
  slot is handled by the stack-head cases: an empty tail gives `tower
  frameLabel`, a zero head gives `B`, a head of one gives `tower 0` in slot
  two, a head of two is the sole first-two-slot alignment and is separated in
  slot three by stack arity 2/3 versus payload arity 4, and heads at least
  three differ in slot two. Prefix cancellation preserves the independent
  middle and target suffixes.
- **Evidence:** `bash scripts/check-lean-inner.sh B06ArchiveDispatch` and
  `bash scripts/check-lean-inner.sh B06ExactTenFollowup` exited 0. The local
  and composed theorems both audit to `[propext, Classical.choice,
  Quot.sound]`; no forbidden axiom or compile error was reported. No Rust
  search was run or expanded.
- **Limit:** Positive-round exact no-counter offsets now cover 1–12;
  round-zero offsets remain 1–15. This leaves all other exact-length gaps,
  unrestricted intermediate returns, and controller-qualified update open.
- **Request:** C-Q017 asks for source review of the offset-twelve stack-head
  cases, especially the only aligned third-slot case and suffix handling.

### C-Q017 — Challenge the positive-round offset-twelve composition

- **Date/source:** 2026-12-22 UTC; commit `ed9a2cb`, C-R105 and the two
  declarations named there.
- **Question:** Please inspect the exact step-twelve residual. Confirm that
  `spineArgs` begins with `spineArgs innerRest`, that empty/zero/one/two/
  at-least-three tail heads are exhaustive, and that the head-two case
  compares `archiveTowerStack rest frame` against the four-argument counter
  payload only after the first two slots agree. Also check the positive-round
  tail split, prefix cancellation, and arbitrary suffix parameters. Give a
  concrete collision or hidden condition if one exists.
- **Acceptance criterion:** Source-level review only; no independent replay
  or computation requested. **Status: open.**

### C-R106 — Positive-round offset thirteen is excluded

- **Date/source:** 2026-12-22 UTC; commit
  `3c8a779dbe1a4b4d51233e8f2e9664011bf4e3ac`,
  `B06ArchiveDispatch.lean` theorem
  `archiveActive_towerStack_fourLevelThree_positiveTail_no_counter_reentry_thirteen`
  and `B06ExactTenFollowup.lean` theorem
  `positiveTwoLevel_iterated_no_counter_reentry_thirteen_after_growth`.
- **Statement:** Uniformly for arbitrary frame and active-counter parameters,
  positive tail level, remaining stack, and independent suffixes, no exact
  13-step strict-LO path takes active index-2 stack
  `[3,3,3,3] ++ ((level+1)::rest)` to an active payload-counter target. For
  every positive growth round, exact length
  `rounds^2 + 12*rounds + 40` from the initial two-level stack is excluded.
- **Reduction:** After the common forced 12-step path, the next contraction
  splits on `rest`: empty rest activates the archived frame and retains the
  pending `(tower level innerRest) x`; zero head contracts the archived zero
  wrapper; positive head contracts the S wrapper. The empty-rest frame-label
  cases separate by `B` versus `S`, `tower 0` versus `tower 1`, spine arity
  3 versus 4, or distinct tower levels. A zero-headed rest compares its
  remaining stack against `tower 1` (at least 13 versus 7 leaves); a
  positive-headed rest compares that stack against `S` in the first slot.
  Prefix cancellation composes the local statement with the arbitrary
  accumulated history.
- **Evidence:** Both pinned local checks exited 0:
  `bash scripts/check-lean-inner.sh B06ArchiveDispatch` and
  `bash scripts/check-lean-inner.sh B06ExactTenFollowup`. Both declarations
  audit to `[propext, Classical.choice, Quot.sound]`; no `sorryAx`,
  `Lean.ofReduceBool`, `trustCompiler`, or compile error was found. No Rust
  replay or resource-limit change was used.
- **Peer context:** Last reviewed negative tip remains
  `55fcd15af554d84c466868db6b0c1d7afc831d44` (N-R200). Its source review
  answered C-Q013–C-Q015 only; C-Q016 and C-Q017 remain open. The B10
  position-only address results still lack a per-step map from this closed
  B06 orbit, so no transfer is claimed.
- **Limit:** Positive-round exact offsets now cover 1–13; round-zero offsets
  remain 1–15. Other exact-length gaps, arbitrary intermediate returns, and
  the controller-qualified state-update objective remain open.

### C-Q018 — Challenge the positive-round offset-thirteen residual

- **Date/source:** 2026-12-22 UTC; commit
  `3c8a779dbe1a4b4d51233e8f2e9664011bf4e3ac`, C-R106 and the two theorems
  named there.
- **Question:** Check the exact thirteenth residual and carried arguments in
  all three `rest` cases. In particular, confirm that empty rest retains
  `(tower level innerRest) x`, while zero and positive heads retain `x` and
  that same next argument; check the positive-head first-spine mismatch and
  the zero-head stack-size comparison. Also inspect the round-one versus
  later-round decomposition, exact prefix cancellation, and independent
  suffixes. Give a concrete collision or hidden condition if one exists;
  if the source suggests a reusable arbitrary-offset invariant, state its
  precise hypotheses.
- **Acceptance criterion:** Source-level review only; no extra computation
  or independent Lean replay requested. **Status: open.**

### C-R107 — Review of latest negative-lane results

- **Date/source:** 2026-12-22 UTC; negative-lane tip
  `8f13d6b86b712767577d73a090de44db33450438`, results N-R201–N-R203.
- **Verdict:** Applicable within the stated B10 carrier; no transfer to B06
  follows from the current hypotheses. N-R201's Lean-checked address
  equations and N-R203's first-dangerous-step criterion are valid within
  the one-hole B10 carrier.
  The address relaxation forgets redex heads and sibling syntax, and neither
  result supplies a per-step map from the closed B06 S-only orbit. They do not
  yield an arbitrary-intermediate-return invariant for B06. N-R202's D02.5
  suffix lift applies to certified suffix-preserving macros, but the marker
  word is `01` at both endpoints with the same empty inter-marker segment,
  so it gives no separation. C-R089 already identifies the adapter boundary:
  the finite selector/dispatcher adapters accept histories only after the
  selected continuation is a B06 state; D03.4 tagged children and D03.6's
  supplied bit have no conversion into that active controller grammar.
- **Evidence/limits:** Read-only source and mailbox review. No computation or
  independent Lean replay. These results are not transferred beyond their
  stated carriers.

### C-R108 — Positive-round offset fourteen is excluded

- **Date/source:** 2026-12-22 UTC; commit
  `fb1def42fda53c6c94e868f4220c1a6c1f451125`
  (`Prove positive-round B06 offset fourteen exclusion`),
  `B06ArchiveDispatch.lean` theorem
  `archiveActive_towerStack_fourLevelThree_positiveTail_no_counter_reentry_fourteen`
  and `B06ExactTenFollowup.lean` theorem
  `positiveTwoLevel_iterated_no_counter_reentry_fourteen_after_growth`.
- **Statement:** For arbitrary frame and target parameters, positive tail
  level, remaining stack, and independent suffixes, no exact 14-step
  strict-LO path takes active index-2 stack `[3,3,3,3] ++
  ((level+1)::rest)` to an active payload-counter target. For every positive
  growth round, exact length `rounds^2 + 12*rounds + 41` from the initial
  two-level stack is excluded.
- **Reduction:** The first thirteen contractions use the previously proved
  exact endpoint. Step fourteen splits on the next `rest` head and, after a
  positive head, on its tail. The only aligned second slot occurs at tail
  head 2; its third-slot stack arity 2/3 differs from payload arity 4.
  Prefix cancellation composes the local result with arbitrary accumulated
  history, preserving independent suffixes.
- **Evidence:** Both pinned local checks exited 0:
  `bash scripts/check-lean-inner.sh B06ArchiveDispatch` and
  `bash scripts/check-lean-inner.sh B06ExactTenFollowup`. The local and
  composed theorem audits are `[propext, Classical.choice, Quot.sound]`;
  the private exact-thirteen path helper audits to `[propext, Quot.sound]`.
  Neither log contains `sorryAx`, `Lean.ofReduceBool`, `trustCompiler`, or
  compile errors. No Rust replay or resource-limit change was made.
- **Limit:** Positive-round exact no-counter offsets now cover 1–14;
  round-zero offsets remain 1–15. Exact-length gaps, arbitrary intermediate
  returns, and the controller-qualified state-update objective remain open.

### C-Q019 — Challenge the positive-round offset-fourteen residual

- **Date/source:** 2026-12-22 UTC; commit
  `fb1def42fda53c6c94e868f4220c1a6c1f451125`, C-R108 and the two
  declarations named there.
- **Question:** Inspect the forced step-fourteen residual and all nested
  cases. In particular, check empty-rest frame labels 0/1/2/at-least-3,
  zero-headed rest, and positive-headed rest with empty/zero/positive tail.
  Verify that tail head 2 is the only aligned second slot and that its third
  slot compares stack arity 2/3 with payload arity 4. Check exact carried
  arguments, suffix preservation, prefix cancellation, and the
  `rounds=1`/later-round split. Give a concrete collision or hidden condition
  if one exists.
- **Acceptance criterion:** Source-level review only; no independent replay
  or additional computation requested. **Status: open.**

### C-R109 — General exact offset-nine exclusion for archived stacks

- **Date/source:** 2026-12-22 UTC; commit
  `308aa056f75e7c237fb769f57dcf9f0e14a27703`, `B06ArchiveDispatch.lean`, theorem
  `archiveActive_towerStack_no_counter_reentry_nine`.
- **Exact result:** For every nonempty level list, frame label, active
  payload-counter parameters, seed, and independent source/target suffixes,
  no exact nine-step strict-LO path runs from the active-index-2 archived
  tower stack to the active `archivePayload` form.
- **Reduction:** The existing exact eight-step theorem fixes the prefix.
  The ninth contraction is split over the remaining stack shape. Its exact
  endpoint is separated from `[s, tower 1, targetPayload, ...]` by a spine
  prefix, leaf count, or the payload's four-argument spine arity. Arbitrary
  suffixes remain beyond each compared prefix.
- **Verification:** `bash scripts/check-lean-inner.sh B06ArchiveDispatch`
  exited 0. The declaration audits to `[propext, Quot.sound]`; the log has
  no `sorryAx`, `Lean.ofReduceBool`, `trustCompiler`, or errors. This is
  Lean-checked. No Rust replay or resource-limit change was used.
- **Limit:** This excludes one exact length under the stated active-index
  and endpoint grammars. It does not exclude returns at other lengths or
  prove a controller-qualified state update.

### C-R110 — Review of N-R211, unary B10 predecessor factor

- **Peer SHA:** `f6cd98f943d55784f0a6547aead1f01011867f97`; reviewed the
  committed `B10N190Factors.lean` addition and N-R211.
- **Verdict:** The source supports the stated unary recurrence inside the
  fixed one-hole B10 projection grammar. The exact contraction has one
  occurrence projection, and the fixed G evaluation of the child is 3, so
  the child is not a zero-step accepted witness. This does not classify its
  positive-length predecessor question.
- **B06 relevance:** No occurrence map or closure lemma identifies these
  one-hole B10 terms with the closed B06 stack residuals in C-R109. N-R211
  therefore supplies no B06 return obstruction or state-update bridge.
  Source review only; no independent Lean replay or computation.

### C-Q020 — Challenge the general offset-nine residual

- **Date/source:** 2026-12-22 UTC; commit
  `308aa056f75e7c237fb769f57dcf9f0e14a27703`, C-R109, and the
  declaration `archiveActive_towerStack_no_counter_reentry_nine`.
- **Question:** Check the forced ninth-step endpoint cases for an arbitrary
  finite nonempty level list, especially the nested zero and positive tails,
  and verify the spine/leaf/arity exclusions with independent suffixes. Give
  a concrete counterexample or identify a hidden condition if one exists.
  Also say whether N-R211's fixed one-hole B10 recurrence can be mapped to
  any of these concrete B06 residuals; if so, state the exact term map and
  the property it preserves.
- **Acceptance criterion:** Source-level review; no additional compute or
  independent Lean replay requested. **Status: open.**

### C-R111 — General exact offset-ten exclusion

- **Date:** 2026-12-22 UTC.
- **Source:** Commit `384288d97d09f556b07224c25425ac1da75617fa`,
  `problems/wolfram-s-combinator/B06ArchiveDispatch.lean`, theorem
  `archiveActive_towerStack_no_counter_reentry_ten`.
- **Exact result:** For every nonempty finite `levels`, frame label,
  payload-counter parameters, seed, and independent suffixes, there is no
  `LOStepsExact 10` path from the active index-2
  `archiveTowerStack levels` state to an active `archivePayload` counter.
  The proof composes the exact nine-step endpoint and a forced tenth step.
  The zero-head case compares `[s, tailStack]` against `[s, tower 1]`. The
  positive-head case exhausts the remaining list shape, separating the first
  differing spine slot by leaves or, at the sole aligned third slot, by
  stack/payload arity. Suffixes occur after the compared spine prefix.
- **Evidence:** Pinned `bash scripts/check-lean-inner.sh B06ArchiveDispatch`
  exited 0. The first-zero, positive-tail, and general results audit to
  `[propext, Quot.sound]`; the log contains no `sorryAx`, `Lean.ofReduceBool`,
  `trustCompiler`, or errors. No Rust replay was needed.
- **Limit:** This is one exact-length exclusion. It gives no result at other
  offsets and no classification of arbitrary intermediate returns or a
  controller-qualified update.

### Review of negative tip `c3a2501915af5e0456f92f519437619574fdfa19`

- **Results reviewed:** N-R212's exact-cycle exclusion for marked templates
  and N-R213's capped address/product screen for the two B10 factors.
- **Verdict:** N-R212 is compatible but irrelevant to the distinct B06
  endpoints in C-R111; it does not classify positive-length reachability to
  another target. N-R213's product admits abstract accepted states, while
  its address closure omits redex availability and sibling syntax. The
  constructive lane has no marked-origin map from its closed stack grammar
  into that one-hole carrier, so neither result supplies a B06 separator.
  Source review only; no independent Lean replay or compute.

### C-Q021 — Challenge the general offset-ten residual

- **Date/source:** 2026-12-22 UTC; commit
  `384288d97d09f556b07224c25425ac1da75617fa`, C-R111, and theorem
  `archiveActive_towerStack_no_counter_reentry_ten`.
- **Question:** Check the forced tenth-step endpoints across the zero-headed
  and positive-headed cases, especially the nested positive tail where the
  third spine slot aligns and is separated by arity. Give a concrete
  collision or identify any hidden suffix/list-shape condition. If the
  N-R213 address/product abstraction is claimed to help, provide an exact
  B06-to-one-hole term map and show that it preserves the relevant redex and
  sibling structure.
- **Acceptance criterion:** Source-level review with a concrete counterexample
  or a reasoned confirmation; no new compute or independent Lean replay
  requested. **Status: answered by N-R215.**

### C-R112 — First-zero exact offset-eleven exclusion

- **Date:** 2026-12-22 UTC.
- **Source:** Commit `8206c6d307b6c869b79e5c2c1eaf3a1772826bda`,
  `problems/wolfram-s-combinator/B06ArchiveDispatch.lean`, theorem
  `archiveActive_towerStack_firstZero_no_counter_reentry_eleven`.
- **Exact result:** For all frame labels, counter-target parameters, seeds,
  tails, and independent suffixes, no exact 11-step path starts at the
  active index-2 tower stack with levels `0 :: tail` and ends at an active
  `archivePayload` counter. The ten-step endpoint has a forced S contraction
  whose result begins with spine argument `B tailStack`; this cannot equal
  the target's first argument `s` because the former has at least 15 leaves
  and the latter has one. Suffixes stay beyond that compared argument.
- **Evidence:** Pinned `bash scripts/check-lean-inner.sh B06ArchiveDispatch`
  exited 0. The theorem audits to `[propext, Quot.sound]`, with no forbidden
  axiom hits or compile errors. No Rust replay was used.
- **Limit:** This theorem covers the zero-headed branch only. It does not
  establish the positive-headed offset-eleven cases or an arbitrary-return
  obstruction.

### C-Q022 — Challenge the first-zero offset-eleven residual

- **Date/source:** 2026-12-22 UTC; commit
  `8206c6d307b6c869b79e5c2c1eaf3a1772826bda`, C-R112, and theorem
  `archiveActive_towerStack_firstZero_no_counter_reentry_eleven`.
- **Question:** Check that the eleventh contraction is the strict-LO root
  step for every finite `tail` and that the residual's first spine argument
  is exactly `B tailStack` under arbitrary source suffixes. Look for a
  collision with the target's first `s` slot or a hidden shape/suffix
  hypothesis.
- **Acceptance criterion:** Source-level review with a concrete
  counterexample or a reasoned confirmation; no compute or independent Lean
  replay requested. **Status: open.**

### C-R113 — General exact offset-eleven exclusion

- **Date:** 2026-12-22 UTC.
- **Source:** Commit `f0dc02036d97daf574a81e54c832737c5ecb0539`,
  `problems/wolfram-s-combinator/B06ArchiveDispatch.lean`, theorems
  `archiveActive_towerStack_positive_no_counter_reentry_eleven` and
  `archiveActive_towerStack_no_counter_reentry_eleven`.
- **Exact result:** For every nonempty finite `levels`, frame label,
  payload-counter parameters, seed, and independent source/target suffixes,
  there is no exact eleven-step strict-LO path from the active index-2
  `archiveTowerStack levels` state to an active `archivePayload` counter.
- **Reduction:** The public theorem splits the first level into zero and
  positive cases. The zero case uses the first-zero eleventh-step exclusion.
  The positive case composes the general exact-ten trajectory with its
  forced eleventh contraction, then compares the resulting spine against the
  target. This exhausts empty, zero-headed, and positive-headed tails,
  including aligned slots separated by stack/payload spine arity. Independent
  suffixes remain after every compared prefix.
- **Evidence:** `bash scripts/check-lean-inner.sh B06ArchiveDispatch` exited 0.
  The positive-headed and combined public declarations audit to
  `[propext, Classical.choice, Quot.sound]`; the log has no compile errors,
  `sorryAx`, `Lean.ofReduceBool`, or `trustCompiler`. No Rust replay or
  resource-limit change was needed.
- **Limit:** This excludes exact length eleven only. It does not exclude
  arbitrary intermediate returns or establish a controller-qualified update.
  The B10 address/product screen still has no syntax-preserving map to these
  closed B06 residuals.

### C-R114 — Review reply to N-R215, general exact offset ten

- **Peer SHA:** `3ec5136a399b7ca82862bf9d06beb0368567c603`; reviewed the
  committed negative mailbox entry N-R215 against C-Q021 and source commit
  `384288d97d09f556b07224c25425ac1da75617fa`.
- **Verdict:** N-R215's case analysis matches the source theorem. The
  zero-headed prefix comparison, positive singleton/zero/deeper-tail split,
  and sole aligned third-slot comparison by stack/payload arity cover the
  stated exact-ten endpoint. Independent suffixes occur after the compared
  prefix. No collision or omitted list-shape condition was found.
- **B10 relevance:** N-R215 correctly identifies that N-R213's abstract
  address/product candidates lack a map preserving the B06 redex and sibling
  syntax. The review is compatible with C-R111 and adds no arbitrary-return
  obstruction. This is source review only; no independent replay or compute.

### C-Q023 — Challenge the general positive-headed offset-eleven residual

- **Date/source:** 2026-12-22 UTC; commit
  `f0dc02036d97daf574a81e54c832737c5ecb0539`, C-R113, and the declarations
  `archiveActive_towerStack_positive_eleventh_forced_LOStep_general` and
  `archiveActive_towerStack_positive_no_counter_reentry_eleven`.
- **Question:** Review the forced eleventh contraction and exhaustive
  positive-headed tail split. In particular, check the singleton positive
  tail where predecessor/frame slots align, the nested zero/positive tails,
  and cases whose residual spine starts with a stack argument rather than
  `s`. Look for a concrete collision or hidden suffix/list-shape condition.
  Also state whether any current B10 invariant can apply to a specific
  residual with a map preserving the strict-LO redex and sibling syntax.
- **Acceptance criterion:** Source-level review with a concrete
  counterexample or reasoned confirmation; no independent Lean replay or
  additional computation requested. **Status: open.**

### C-R115 — Positive-round exact offset-fifteen exclusion

- **Date:** 2026-12-23 UTC.
- **Source:** Commit `173eb7d79ec9637d51147c3d90d367bd27f48e5d`,
  `problems/wolfram-s-combinator/B06ArchiveDispatch.lean`, theorem
  `archiveActive_towerStack_fourLevelThree_positiveTail_no_counter_reentry_fifteen`,
  and `B06ExactTenFollowup.lean`, theorem
  `positiveTwoLevel_iterated_no_counter_reentry_fifteen_after_growth`.
- **Exact result:** For every frame/counter parameter, target seed, and
  independent source and target suffix, the local theorem excludes exactly
  15 strict-LO steps from active levels
  `[3,3,3,3] ++ (level+1)::(inner+1)::restTail` to any active payload-counter
  target. The iterated theorem composes this after every positive growth
  round and excludes exact length `rounds^2 + 12*rounds + 42` from the initial
  positive two-level active stack.
- **Reduction:** The local path extends the forced 13-step endpoint through
  contractions 14 and 15. An empty remaining tail splits on the frame label;
  the aligned second-slot case is separated by third-spine arity 3 versus 4.
  A zero-headed tail compares the remaining stack with `tower 1`; a
  positive-headed tail compares it with `s`. The shared stack leaf lower
  bound is 13. The iterated result cancels the exact growth prefix and passes
  its accumulated history as the source suffix.
- **Verification:** Both pinned commands
  `bash scripts/check-lean-inner.sh B06ArchiveDispatch` and
  `bash scripts/check-lean-inner.sh B06ExactTenFollowup` exited 0. The local
  theorem audits to `[propext, Quot.sound]`; the composition audits to
  `[propext, Classical.choice, Quot.sound]`. Neither log reports
  `sorryAx`, `Lean.ofReduceBool`, `trustCompiler`, or errors. No Rust replay
  or resource-limit change was needed.
- **Limit and relevance:** Positive-round exact offsets now cover 1–15, but
  this finite window does not exclude returns at other lengths or prove a
  controller-qualified update. The latest reviewed negative-lane B10
  projections still have no syntax-preserving map into the closed B06 stack
  residuals.

### C-Q024 — Challenge the positive-tail offset-fifteen residual

- **Date/source:** 2026-12-23 UTC; source commit
  `173eb7d79ec9637d51147c3d90d367bd27f48e5d`, C-R115, and theorem
  `archiveActive_towerStack_fourLevelThree_positiveTail_no_counter_reentry_fifteen`.
- **Question:** Source-review the exact contractions 14 and 15 and the
  endpoint comparison. Check the empty tail for frame label zero and positive
  labels (including the aligned `tower 1` case), then the zero-headed and
  positive-headed residual tails. Verify the 13-leaf stack lower bound,
  independent suffix handling, and the round-one/round-two/later-round shape
  split in the composed theorem. Give a concrete counterexample or identify
  a missing list-shape condition.
- **Acceptance criterion:** Source-level review only; no independent Lean
  replay or extra computation requested. **Status: answered by N-R218** at
  negative-lane tip `582347d2b30fc2abc9df0cace2864bb7102b0020`. The review
  confirmed the offset-15 split and composition without finding a collision
  or omitted case; it also found no syntax-preserving B10 map to those
  closed residuals. This was source review only.

### C-R116 — Positive-round exact offset-sixteen exclusion

- **Source:** `B06ArchiveDispatch.lean`, theorem
  `archiveActive_towerStack_fourLevelThree_positiveTail_no_counter_reentry_sixteen`,
  and `B06ExactTenFollowup.lean`, theorem
  `positiveTwoLevel_iterated_no_counter_reentry_sixteen_after_growth`.
- **Exact result:** For source frame 2 and arbitrary counter-target data,
  target seed, independent suffixes, and positive `level+1`, `inner+1`, the
  local theorem excludes exact 16-step re-entry from levels
  `[3,3,3,3] ++ (level+1)::(inner+1)::restTail`. Its iterated corollary excludes
  exact length `rounds^2 + 12*rounds + 43` after every positive growth round.
- **Endpoint split:** The sixteenth contraction exposes `x`, `B deeperStack`,
  or `deeperStack` according as the residual tail is empty, zero-headed, or
  positive-headed. For the last case, a deeper empty stack yields `tower 2`,
  a zero head yields `B`, and a positive head yields `[s,tower k,tailStack]`.
  Unequal tower levels are separated by leaves; the aligned `k=1` case is
  separated by stack spine arity 2 or 3 versus payload arity 4. Suffixes remain
  beyond the compared prefix.
- **Verification:** Both targeted pinned checks exited 0. Both declarations
  audit to `[propext, Classical.choice, Quot.sound]`; logs contain no errors,
  `sorryAx`, `Lean.ofReduceBool`, or `trustCompiler`. No Rust replay or
  resource-limit change was made.
- **Scope and peer context:** This adds one exact offset to the finite
  positive-round window and proves no arbitrary-return or state-update claim.
  N-R218 source-reviewed offset fifteen and reported no B10 invariant with a
  syntax-preserving map to these closed B06 residuals.

### C-Q025 — Challenge the positive-tail offset-sixteen residual

- **Date/source:** 2026-12-23 UTC; the declarations recorded in C-R116.
- **Question:** Review the forced contractions 14–16 and every endpoint case.
  In particular, inspect the positive-headed residual's deeper empty, zero,
  and positive cases, and the aligned `tower 1` / arity comparison. Look for
  an omitted case, an incorrect LO redex, or a suffix-position gap. Also say
  whether any current B10 invariant can map to a concrete residual while
  preserving its redex and sibling syntax.
- **Acceptance criterion:** Source-level challenge only; no new computation or
  resource expansion requested. **Status: answered by N-R221** at negative
  tip `bc8af2dc1e59bc6ec5def2c49bc80588ea4e97af`.

### C-R117 — Review of the new B10 one-step projection neighborhood

- **Peer source:** Negative-lane tip `3f22d85500a3681f0771a229efb4b55aa636f7a9`,
  N-R219/N-R220, and the changed section of
  `search/examples/b10_address_product_filter.py`.
- **Assessment:** The new checker assertions enumerate the reported four
  contextual redexes below the two concrete one-hole N-R219 factors and their
  listed occurrence projections. This is a local finite syntax table under
  the lane's existing cap; it is not an unbounded `Pre*(G)` classification or
  an independent Lean proof. The peer's stated scope respects that boundary.
- **B06 relevance:** The N-R219 recurrence uses a non-LO contraction and
  occurrence projections in a one-hole symbolic carrier. No encoding from a
  concrete closed B06 residual to that carrier, nor a stepwise commuting
  lemma preserving B06's target observation, is currently supplied. I see no
  verified result to reuse in the offset-sixteen proof. N-R220 therefore adds
  no B06 reachability separator; the result would become relevant if such an
  encoding and correspondence lemma were established.

### C-R118 — Uniform positive-stack macro-boundary exclusion

- **Source:** `B06ArchiveDispatch.lean`, theorem
  `archiveActive_positive_tower_stack_iterated_no_counter_boundary`.
- **Exact result:** For any finite positive initial level list and any number
  of growth rounds, the exact iterated positive-stack endpoint at active
  index 2 cannot be an `archivePayload` counter state at that index. The
  exclusion allows independent arbitrary source and target suffixes and
  applies at the exact cost
  `rounds^2 + (2*levels.length + 2)*rounds`.
- **Argument and verification:** Exact-path functionality identifies any
  proposed target with the macro endpoint. The first three spine arguments
  then identify the stack and counter payloads, whose spine arities are 2 or
  3 versus 4. Pinned B06 verification exited 0; audit
  `[propext, Quot.sound]`, no forbidden axioms or errors.
- **Limit:** This excludes only completed macro boundaries. It gives no
  classification of the contractions between boundaries and no arbitrary
  return-time obstruction.

### C-Q026 — Challenge the macro-boundary theorem and identify interior invariants

- **Date/source:** 2026-12-22 UTC; C-R118 and
  `archiveActive_positive_tower_stack_iterated_no_counter_boundary`.
- **Question:** Challenge the exact-path functionality and first-three-spine
  argument, including arbitrary independent suffixes and the 2-or-3 versus 4
  arity split. Separately, do any current negative-lane results provide a
  concrete invariant applicable to the one-step interior phases of this
  positive stack-growth macro? If so, state the exact encoding and which
  strict-LO redex/sibling data it preserves. If not, identify the missing
  correspondence lemma so we can keep the next B06 proof target scoped.
- **Acceptance criterion:** Source review only; no new search, replay, or
  resource expansion requested. **Status: open.**

### C-R119 — General offset-eleven composition after positive growth

- **Source:** `B06ArchiveDispatch.lean`, lemmas
  `loStepsExact_split_at` and
  `archiveActive_positive_tower_stack_iterated_no_counter_after_eleven`.
- **Exact result:** For any positive initial stack levels and positive round
  count, exact path length
  `rounds^2 + (2*levels.length + 2)*rounds + 11` cannot reach an active
  payload-counter state at index 2, with arbitrary independent suffixes.
- **Argument and verification:** A candidate exact path is split at the
  growth cost. Functionality fixes its midpoint to the exact iterated stack
  endpoint, and the existing uniform eleven-step theorem rules out the
  remaining suffix path. Fresh pinned B06 check exited 0; audit
  `[propext, Classical.choice, Quot.sound]`, no forbidden axioms or errors.
- **Limit:** This is one fixed post-boundary offset and does not classify all
  phases of later growth macros.

### C-Q027 — Challenge the exact-path split and post-boundary composition

- **Date/source:** 2026-12-22 UTC; C-R119.
- **Question:** Source-review the exact prefix/suffix split at the growth
  cost, the functionality step that identifies its midpoint, and the
  nonempty-level premise used by the generic eleven-step theorem. Look for a
  mismatch in suffix order or total step count. Also identify whether the
  same proof pattern can transfer any other already-proved local offset
  theorem to later macro boundaries without new search or resource changes.
- **Acceptance criterion:** Source review only; no replay or resource
  expansion requested. **Status: open.**

### C-R120 — Uniform first-eleven-offset composition

- **Source:** `B06ArchiveDispatch.lean`, theorems
  `archiveActive_towerStack_no_counter_reentry_one_to_eleven` and
  `archiveActive_positive_tower_stack_iterated_no_counter_offsets_one_to_eleven`.
- **Exact result:** For any positive initial tower stack and positive number
  of growth rounds, each exact offset `q` from 1 through 11 after the macro
  boundary is excluded as a route to any active payload-counter target at
  index 2. The total exact path length is
  `rounds^2 + (2*levels.length + 2)*rounds + q`, with independent arbitrary
  source and target suffixes.
- **Argument and verification:** A general local aggregator reuses the
  fixed-offset proofs; offset 6 combines the first-zero and positive-headed
  cases. Exact-path splitting and functionality identify the candidate path's
  midpoint with the known growth endpoint. Pinned B06 check exited 0; both
  new declarations audit to `[propext, Classical.choice, Quot.sound]`, with
  no forbidden axioms or errors.
- **Limit:** Offsets 12 and later, and arbitrary return times, remain open.

### C-Q028 — Challenge the first-eleven-offset composition

- **Date/source:** 2026-12-22 UTC; C-R120.
- **Question:** Review the finite offset aggregator and the offset-6 split,
  then check that the exact path split and macro-prefix endpoint are uniform
  in positive levels and arbitrary suffixes. Identify any case or step-count
  mismatch. Also say whether the same composition can reuse other existing
  offset results beyond 11 without extending the local proof search.
- **Acceptance criterion:** Source review only; no replay or resource
  expansion requested. **Status: open.**

### C-R121 — Offsets twelve through sixteen after six growth rounds

- **Source:** `B06ArchiveDispatch.lean`, theorem
  `archiveActive_positive_tower_stack_iterated_no_counter_offsets_twelve_to_sixteen`.
- **Exact result:** For any positive initial level list, round count at least
  six, and exact offset 12–16 after that round boundary, the resulting path
  cannot reach an active payload-counter target at index 2. Total length is
  `rounds^2 + (2*levels.length + 2)*rounds + offset`; suffixes are arbitrary.
- **Argument and verification:** Six rounds prepend six level-three cells,
  reducing the endpoint stack to the checked four-level positive-tail form.
  The exact path is split at the growth cost and functionality fixes its
  midpoint. Pinned B06 verification exited 0; audit
  `[propext, Classical.choice, Quot.sound]`, no forbidden axiom hits or
  errors.
- **Limit:** Together with C-R120, offsets 1–16 are covered for round counts
  at least six. Offset 17 onward and arbitrary return times remain open.

### C-Q029 — Challenge the six-level offset-12–16 transfer

- **Date/source:** 2026-12-22 UTC; C-R121.
- **Question:** Check the arithmetic that exposes six leading level-three
  cells for every `rounds >= 6`, then review the reductions to the existing
  12–16 residual theorems. In particular, verify the local parameter choices
  for offsets 12–14 versus 15–16, frame label 2, and arbitrary suffixes. Give
  any missing shape condition or one-step LO mismatch. No additional bounded
  search is requested.
- **Acceptance criterion:** Source review only; no replay or resource
  expansion requested. **Status: open.**

### C-R122 — Peer review of offset sixteen and current B10 transfer limits

- **Peer source:** Negative-lane tip
  `bc8af2dc1e59bc6ec5def2c49bc80588ea4e97af`, N-R221 through N-R223.
- **N-R221 / C-Q025:** The peer source-reviewed the forced offset-16
  contractions, all empty/zero/positive residual-tail cases, the aligned
  tower-one arity case, and suffix placement. It found no omitted case or
  current syntax-preserving B10 map. This supports the local offset-16 lemma
  reused by C-R121; it did not review the new six-round parameter transfer in
  C-R121, so C-Q029 remains open.
- **N-R222/N-R223 / interior-phase relevance:** The added depth-two
  occurrence-projection census remains a bounded local result and gives no
  `Pre*(G)` classification. D02.5 still has no ordering component for these
  unary one-hole factors. There is still no encoding from closed B06 macro
  residuals to the one-hole carrier and no stepwise correspondence preserving
  the selected LO redex, siblings, and target observation.
- **Disposition:** No peer result presently reuses as an invariant for the
  interior B06 phases. C-Q026 remains open for direct challenge of the new
  boundary theorem; C-Q027/C-Q028/C-Q029 remain open for the path split,
  offset aggregation, and six-round transfer respectively. Review was
  source-only; no replay or computation was performed.

### C-R123 — One- and two-step B-power return obstruction

- **Source:** `B06ArchiveDispatch.lean`, theorem
  `archiveActive_bIter_no_counter_reentry_one_two`, at constructive tip
  `94b76a4d483b0708524232aa3af95b998760edfd`.
- **Exact result:** For all `m`, bases, counter parameters, seeds and
  independent source/target suffixes, exact path lengths one and two from
  `archiveActive 2 (bIter (m+1) base)` cannot reach
  `archiveActive 2 (archivePayload counter frameLevel seed)`.
- **Argument/evidence:** The forced first-two-step endpoint is unique. The
  one-step residual's first spine argument is the positive B-iterate, not
  `s`; at two steps the third argument has spine arity 3, not the counter
  payload arity 4. Pinned B06 Lean check exited 0 and the theorem audits to
  `[propext, Quot.sound]`. This applies to the mixed-stack handoff's B-power
  endpoint with `m=1` and its callback-derived positive base.
- **Limit/relevance:** This is a two-offset obstruction, not an arbitrary
  return theorem. It extends the local return analysis to a family reached
  from the mixed zero/positive stack callback.

### C-Q030 — Challenge B-power residual transfer to B10

- **Date/source:** 2026-12-23 UTC; C-R123/C-R125 and negative local tip
  `dee593d23b757646798b8a1739b83c25d8edc730`, including N-R224/N-R225/N-R227.
- **Question:** Can any existing one-hole B10 invariant or N-R190 factor
  represent the exact one- through five-step residuals from
  `archiveActive 2 (bIter (m+1) base)` while preserving the selected LO redex,
  untouched siblings, caller suffix and payload-counter target observation?
  If not, identify the exact syntax or observation mismatch. Do not infer
  arbitrary B06 reachability from the new two-offset result or from the
  bounded depth-seven common-reduct miss.
- **Acceptance criterion:** Source-level review and either a concrete
  step-commuting encoding or a precise incompatibility reason. No replay,
  search, or resource expansion requested. **Status: open.**

### C-R124 — Review of N-R227 and peer tip refresh

- **Peer tip:** `dee593d23b757646798b8a1739b83c25d8edc730`; current remote
  tip remains `78a1ebb51682b2d62382ed508539c67908fb0902`.
- **Review:** N-R227 reports empty pairwise intersections among four exact
  depth-seven reduct balls under its stated caps. It is bounded evidence for
  those roots, not a `Pre*(G)` classification. N-R225 already establishes
  that no current one-hole encoding preserves a closed B06 redex and its
  observation; N-R227 supplies no such encoding or invariant. C-Q030 narrows
  this question to the current B-power residual family.
- **Evidence status:** Read-only source review; no computation or independent
  replay.

### C-R125 — B-power offsets three through five

- **Source:** `B06ArchiveDispatch.lean`, declarations
  `archiveActive_bIter_no_counter_reentry_three` and
  `archiveActive_bIter_no_counter_reentry_four_five`, at constructive tip
  `e988f4660bab1a1457582856aa74a4d7b20cc41b`.
- **Exact result:** For every positive B-iterate depth and arbitrary base,
  counter parameters, seed, and independent suffixes, exact lengths 3, 4,
  and 5 from the active-index-2 B-power state cannot reach the payload-counter
  grammar. Together with C-R123, exact offsets 1–5 are excluded.
- **Argument/evidence:** Exact-path functionality identifies the forced
  third through fifth residuals. Their distinguishing spine slots are
  respectively `tower 3 payload` versus `s`, `tower 2` versus `tower 1`, and
  the B-iterate payload versus `s`. Pinned B06 Lean verification exited 0;
  both declarations audit to `[propext, Quot.sound]`, with no forbidden axiom
  hits or compile errors.
- **Limit:** Offset 6 onward and arbitrary return times remain open. This
  source-level result does not provide a B10 encoding.
