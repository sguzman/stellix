# Current checkpoint — B06 nested-B exact base transition — 2026-12-07 UTC

Strengthened the observed `n=1` nested-B return to an exact-length Lean
theorem: `archiveActive_zero_BFrame_eighteen_lo_exact` proves
`LOStepsExact 18` from active payload `B(frame0)` to `B^2(frame0)`, retaining
the seven-entry history and any caller suffix. It composes the exact generic
nine-step prefix, two saturated-B expansions, one positive tower pair, one
more saturated-B expansion, and the one-step frame activation. The original
`archiveActive_zero_BFrame_eighteen_lo` interface now follows by forgetting
the count. The full pinned B06 module compiled with exit 0; both exact base
transition and activation audit to `[propext, Quot.sound]`, with no `error`,
`sorryAx`, or `Lean.trustCompiler`. Log:
`/tmp/lemora-b06-exact-transition-base-2026-12-07.log`.

The generic B06 nested-payload prefix also now records its contraction count:
`archiveActive_zero_BPower_nine_lo` proves `LOStepsExact 9` uniformly for
payloads `B (B^k (archiveFrame 0))`, retaining its event and arbitrary caller
suffix. Exact five-step zero-iterator and two-step saturated-B lemmas compose
with the existing exact two-step positive tower lemma; the frame-zero
specialization follows by conversion. The full pinned module compiled with
exit 0. The generic theorem and iterator audit to `[propext, Quot.sound]`;
log: `/tmp/lemora-b06-exact-bpower-nine-2026-12-07.log`.

The focused Rust probe now checks the transition `n=10 -> 11`: the active
`B^11(frame0)` checkpoint is at step 556 with 212 trailing arguments; the new
34-entry block matches `P_10` exactly and ends in the complete previous
suffix. The trace reached step 600 at 35,347 leaves below the 500,000 guard.
Log: `/tmp/lemora-b06-indexed-depth11-2026-12-07.log`. This adds one bounded
sample, not an induction. Next derive an exact indexed LO transition emitting
`P_n` (cost `8n+10`) for `n>=2`, or identify the first counterexample.
Frontier15 remains closed. The prior exact-base checkpoint is pushed at
`de061742282694a469271e79bf2a7638a6b01557`. The `P_10` bounded check and
live contribution reconciliation are committed as
`fd4334b50ff8e25139ee7af5615889fefa793fbd`; origin was verified at that SHA.

## Completed checkpoint — B06 exact zero-frame step-25 residual — 2026-12-06 UTC

Resumed the clean remote-tracking `research/frontier14-proof-resume` branch at
`ce485ea`. A00/A01 remain as documented in the checkpoint below. For B06,
added generic `B_application_suffix_lo` and the exact nine-step theorem
`archiveActive_zero_BFrame_nine_lo`: from `archiveActive 0 (B (archiveFrame
0))`, it exposes `tail generated ((archiveFrame 0 tail) generated)` with the
new event and caller suffix retained. Both declarations audit to
`[propext, Quot.sound]` in the complete pinned Lean 4.33.1 module; the log is
`/tmp/lemora-b06-bframe-nine-2026-12-06.log` and has no compile errors,
`sorryAx`, or `Lean.trustCompiler`.

The pinned Rust `--archive-zero-frame-self-only` run now asserts the exact
endpoint at total step 25 from the original frame-zero input, including all
six earlier history terms and the marker. It passed and continued to step 80;
the trace ends at 3303 leaves below the cap. Log:
`/tmp/lemora-b06-bframe-nine-rust-2026-12-06.log`. This identifies one finite
residual, not a recurrent state family or machine instruction. The paper and
result dossier now record this evidence. Next derive an exact decoder for the
step-25 residual and test whether its next dispatch lies in a broader closed
grammar. Frontier15 remains closed.
The step-25 checkpoint was committed as `2d43513`, followed by state
recording commit `04952d2`; remote `research/frontier14-proof-resume` was
verified at `04952d2` and the worktree was clean before the follow-on below.

## Follow-on — B06 nested residual through total step 29 — 2026-12-06 UTC

Two further applications of `B_application_suffix_lo` extend the theorem to
`archiveActive_zero_BFrame_thirteen_lo`: 13 steps from
`archiveActive 0 (B (archiveFrame 0))` expose `u r ((payload u) r)` followed
by the generated argument, callback, event, and earlier history. Full pinned
Lean log `/tmp/lemora-b06-bframe-thirteen-2026-12-06.log`; audit
`[propext, Quot.sound]`, no errors, `sorryAx`, or `Lean.trustCompiler`. The
Rust probe asserts this exact state at total step 29 from the raw frame-zero
input; it passes and continues to step 80, ending at 3303 leaves. Log:
`/tmp/lemora-b06-bframe-thirteen-rust-2026-12-06.log`. This extends a finite
residual sequence, not a closed grammar or machine transition. Next derive an
indexed nested-B grammar or identify its exact closure failure. Paper rebuild
and visual review after this follow-on are complete: the revised paper built
twice without warnings, remains 10 Letter pages, and page 10 was rendered and
reviewed. This follow-on was committed as `e760ec0`, followed by state commit
`a90c62b`; origin was verified at `a90c62b` before the current step-33 work.
Follow-on research is committed locally as `e760ec0` (`Formalize B06 nested
zero-frame residual`); its state commit `a90c62b` is now verified on origin.

## Follow-on — B06 relay residual through total step 33 — 2026-12-06 UTC

`archiveActive_zero_BFrame_seventeen_lo` composes the step-29 state with two
positive tower contractions and two B contractions. It reaches
`relay nextGenerated ((frame relay) nextGenerated)` with the generated
dispatch argument and all earlier history retained. Full pinned Lean log:
`/tmp/lemora-b06-bframe-seventeen-2026-12-06.log`; audit
`[propext, Quot.sound]`, no errors, `sorryAx`, or `Lean.trustCompiler`. The
Rust assertion at total step 33 passed, and the trace continues to step 80.
This remains a finite residual sequence; the nested-B family is not yet
decoded or shown closed. Next characterize that family or prove a closure
obstruction. The revised paper built twice without LaTeX warnings/errors,
remains 10 Letter pages, and page 10 was rendered and reviewed.
Research changes are committed locally as `7451647` (`Formalize B06
zero-frame relay continuation`), followed by state commit `970f894`; origin
was verified at `970f894` and the worktree was clean before the current
nested B-power follow-on.

## Follow-on — B06 nested B-power checkpoints — 2026-12-06 UTC

`archiveActive_zero_BFrame_eighteen_lo` proves an 18-contraction return from
active payload `B(frame0)` to active payload `B^2(frame0)`, retaining its
generated history; its full-module audit is `[propext, Quot.sound]` with no
forbidden axioms. I recompiled the complete pinned Lean 4.33.1 module locally
with exit 0; the fresh log is
`/tmp/lemora-b06-nested-power-lean-2026-12-06.log`. A bounded Rust run now asserts exact active-prefix and
suffix-length formulas at six observed checkpoints: depth `n=1..6` occurs at
steps `16,34,60,94,136,186`, with suffix lengths `7,14,24,37,53,72`. These
match the candidate quadratics `4n^2+6n+6` and `(3n^2+5n+6)/2`; this is finite
evidence, not an induction. Trace log:
`/tmp/lemora-b06-nested-power-through-200-2026-12-06.log`; the refreshed
focused Rust run passed and reached step 200 below the leaf cap. Next prove the depth-indexed
transition and exact history recurrence or find a closure failure. This
follow-on was committed as `4e0402f` (`Prove B06 nested zero-frame return`).
The updated paper built twice without LaTeX warnings
or errors, remains 10 Letter pages, and page 10 was rendered and reviewed.
Temporary output:
`/tmp/lemora-b06-bpower-checkpoints-paper-2026-12-06/`.

## Continuation — B06 bounded nested-state trace extended to depth 10 — 2026-12-06 UTC

The focused Rust trace now checks through 500 contractions. The predicted
active states at B-depths 7, 8, 9, and 10 appeared at steps 244, 310, 384,
and 466, with suffix lengths 94, 119, 147, and 178. These extend the previous
formula check from six to ten points; step 500 has 28,177 leaves, keeps the
marker, and stays below the 500,000-leaf guard. Fresh pinned run:
`/tmp/lemora-b06-nested-power-through-500-2026-12-06.log`.
The updated LaTeX draft compiled twice without warnings/errors and remains 10
Letter pages (`/tmp/lemora-b06-bpower-ten-paper-2026-12-06/`). A fresh web
search found no distinct new result: the cstrawberry article reiterates its
fixed root-restarted controller, fixed readers and large unmaterialized
universal seed. The literature watch records this as an author claim, not an
independent replay or adjudication.

The exact general transition and history terms remain open. Formalization
target: for `n >= 0`, derive
`archiveActive 0 (B^(n+1) frame0) ->LO^(8n+18) archiveActive 0 (B^(n+2) frame0)`
with the measured `3n+7` history-prefix-length increment. No next theorem is
claimed yet. Frontier15 remains closed.

## Continuation — B06 prior-history suffix recurrence checked through depth 10 — 2026-12-06 UTC

The Rust probe now compares complete argument suffixes at consecutive
`B^n(frame0)` active checkpoints. For each transition from depth `n` to
`n+1`, `1 <= n <= 9`, the new suffix ends in the entire previous suffix, and
the prepended block has exactly `3n+4` entries. All nine structural
assertions passed in the pinned run:
`/tmp/lemora-b06-nested-history-recurrence-2026-12-06.log`. This is bounded
evidence on one raw strict-LO orbit.

For `n>=2`, `B06ArchiveDispatch.lean` now defines candidate block `P_n` with
`q=B^n(frame0)`, `q'=B^(n+1)(frame0)`, seed `s=T1 q`, and relays
`r_0=frame0 q' s`, `r_j=(B^j frame0) q' s` for `1<=j<=n`. Each relay
contributes `[T0 q r_j, (B^(n-1) frame0) r_j (T0 q r_j), q s r_j]` after
the initial seed. The Rust probe checks this exact block against every
observed transition `n=2..9`; all eight checks pass. Lean proves the block
length is `3n+4`; its audit is `[propext, Quot.sound]`, and the entry-length
lemma is axiom-free. Full pinned module compile log:
`/tmp/lemora-b06-history-block-lean-2026-12-06.log`.
The Rust run that checks the candidate block exits 0 with all eight exact
comparisons for n=2..9:
`/tmp/lemora-b06-indexed-history-blocks-2026-12-06.log`. The revised paper
built twice cleanly; its 10th page was rendered and visually reviewed at
`/tmp/lemora-b06-history-block-paper-2026-12-06/page10.png`.

The semantic transition theorem `H_(n+1)=P_n ++ H_n` and step cost `8n+10`
remain open for `n>=2`. The n=1 transition is separately proved by
`archiveActive_zero_BFrame_eighteen_lo`. Frontier15 remains closed.

## Completed checkpoint — A00/A01 opening gate and B06 two-round zero return — 2026-12-06 UTC

The user-requested opening gate is complete. The local
`research/frontier14-proof-resume` branch matched origin at `b5e0905` before
work began. A00's two external repository HEADs still match their pinned audit
commits (`fd31dfb0f018e41fef08f6d5ddef6344a10d29b1` and
`47edfaa400209dee85837e032dec0620915004e5`); the official page remains open,
and the public authors' controller-qualified claims remain unaudited here.
A01's complete pinned Lean module recompiled with exit 0: the core zero and
positive trace theorems have no axioms, while the tower iterator/dispatch
theorems retain `[propext]`. Log:
`/tmp/lemora-a01-resume-2026-12-06.log`. Details are appended to the A00/A01
evidence and literature-watch records.

B06 now has a Lean-proved two-round zero-boundary route. Starting from
`archiveActive 0 (archiveFrame 0)`, the first 8 contractions return to active
index zero with a generated tail. A second 8-contraction dispatch activates
the frame stored in that tail and lands at `archiveActive 0 (B (archiveFrame
0))`, retaining six generated history entries and arbitrary suffix. The
composed theorem is `archiveActive_zero_archiveFrame_two_rounds_lo`.
`archiveBFrame_not_tower_stack` proves this returned payload lies outside the
existing grammar using `archiveTowerStack_leaves_mono`; all four declarations
audit `[propext, Quot.sound]`. The full B06 module compiled with
exit 0 and no `sorryAx` or `Lean.trustCompiler`. The focused Rust probe matches
the 8-step cases `r=0,1,2` and the 16-step frame-zero endpoint, then reaches
step 80 in all three traces. See
`problems/wolfram-s-combinator/search/results/b06-zero-frame-two-rounds-2026-12-06.txt`.

`archiveBFrame_not_tower_stack` now proves that `B (archiveFrame 0)` is not
any `archiveTowerStack` payload over `archiveFrame 0`: the base frame has 13
leaves, this endpoint has 15, and every nonempty wrapper adds at least five.
The active index also remains zero. A repeatable macro/counter update is still
unproved. A bounded Rust probe recorded the next 11 redex depths and leaf
counts but identified no named state. Next formalize the exact LO residual
from `archiveActive 0 (B (archiveFrame 0))`, compare against that trace, and
test a mixed grammar for recurrence or a precise closure failure. Frontier15
remains closed.

## Current checkpoint — B06 zero-frame decoder and branch probe — 2026-12-07 UTC

The zero branch now has an exact 8-contraction bridge from
`archiveActive 0 (archiveFrame r)` back to `archiveActive r tail`, with the
generated tower predecessor and zero-iterator event retained ahead of the
caller suffix. `archiveActive_zero_archiveFrame_reentry_lo` composes the
five-step zero iterator, two-step positive tower iterator and one frame
activation. Full pinned Lean compilation exits 0 and the theorem audits to
`[propext, Quot.sound]`. The Rust probe asserts this exact 8-step endpoint for
`r=0,1,2`, then continues each trace through step 80; all assertions pass.

For `r=0`, the return is to active index zero but the new payload is `tail`,
not a payload shown to belong to the closed `archiveFrame` grammar. This is a
bridge, not yet a repeatable zero macro or a zero test. Exact statements,
commands and bounded traces are in
`problems/wolfram-s-combinator/search/results/b06-zero-frame-self-trace-2026-12-07.txt`;
Lean output is `/tmp/lemora-b06-zero-frame-reentry-2026-12-07.log` and the
Rust output is `/tmp/lemora-b06-zero-frame-reentry-rust-2026-12-07.log`.

The positive tower-stack route now has an exact unary round decoder: payload
leaf count grows by `7+2*n` each round, and equal states in the fixed initial
family force equal round counts. Its active index remains fixed; no decrement
or zero test has been found.

For the zero branch, the Rust probe starts at `archiveActive 0
(archiveFrame r)` for `r=0,1,2`. Its first five contractions match the Lean
endpoint `archiveActiveZeroIteratorNext (archiveFrame r)`. Lean now proves
`archiveActiveZeroIteratorNext_frame_injective`, so equal endpoint syntax
after any common caller suffix decodes the same frame label. The full pinned
Lean 4.33.1 module compiled with exit 0; the new decoder audits
`[propext, Quot.sound]`, with no errors, `sorryAx`, or `Lean.trustCompiler`:
`/tmp/lemora-b06-zero-frame-decoder-2026-12-07.log`.

After the verified 8-step bridge, three bounded runs continued to 80 steps.
All retained the marker and grew from 39/47/55 to 3303/3605/4226 leaves, below
the 500,000 guard. Exact results are in
`problems/wolfram-s-combinator/search/results/b06-zero-frame-self-trace-2026-12-07.txt`.
This does not prove that the returned payload belongs to a closed grammar or
has an infinite orbit. Next derive the exact grammar of `tail` and determine
whether a second active-zero dispatch lands in a related decoded family; retain
positive frame labels as a comparison case. Frontier15 remains closed.

## Previous checkpoint — B06 positive tower-stack closure — 2026-12-07 UTC

Resumed the active portfolio at B06, preserving the closed Frontier15 stop.
Generalized the two-frame positive re-entry route to any finite stack of
positive tower wrappers around the matching archived frame. The Lean theorem
`archiveActive_positive_tower_stack_reentry_lo` shows that, for `0 < n`,
`archiveActive n payload` returns to `archiveActive n (tower (n+1) payload)`.
The stack predecessors are prepended in exact inner-to-outer order before the
generated argument and caller suffix. The stack-unroll helper proves this by
induction and both declarations audit to `[propext, Quot.sound]`.

The full B06 module compiled with pinned Lean 4.33.1 (exit 0), with no errors,
`sorryAx`, or `Lean.trustCompiler`; output:
`/tmp/lemora-b06-positive-stack-reentry-2026-12-07.log`. A bounded pinned Rust
probe cross-checked the 15-step endpoint and then ran two sample traces for 96
further strict-LO contractions. Both retained the marker, reached spine arity
56, and stayed below the 500,000-leaf guard; exact rows and commands are in
`problems/wolfram-s-combinator/search/results/b06-positive-stack-reentry-2026-12-07.txt`.
Added `archiveActive_positive_tower_stack_iterated_lo`: for every finite
round count, the active index remains fixed, the level list gains one
`n+1` entry per round, and history follows the exact newest-prefix recurrence
`H_(k+1)=roundHistory(levels_k) ++ H_k`. The new
`archiveTowerStack_iterated_leaves` formula gives exact payload growth
`k*(7+2*n)`, and `archiveActive_positive_tower_stack_rounds_injective`
shows the payload syntactically decodes the round count within a fixed initial
stack family. All five new declarations audit `[propext, Quot.sound]` in the
same full compile. The finite Rust traces do not prove computation.

This establishes a repeatable unary progress counter with fixed active index,
not a decrement, zero test, machine instruction or universality. The zero
branch and a reusable state/control encoding remain open. Next analyze the
zero-level return family and test whether it couples to this counter grammar.
Frontier15 remains closed.

## Current checkpoint — B06 two-frame handoff state decoder — 2026-12-06 UTC

Continued from the verified B06 aggregate-history-map result by formalizing a
decoder for the separate two-frame active-payload route. Lean now names the
six generated entries as `archiveTwoFrameCycleHistory`, proves
`archiveActive_injective` and `archiveFrame_injective`, and derives
`archiveTwoFrameCycleState_injective`: the two-frame zero-payload handoff's
returned active configuration uniquely recovers both stored frame levels.
The exact LO path is repackaged by
`archiveActive_positive_zero_two_frame_cycle_reaches_decoded_state`, with
arbitrary caller suffix preserved after the named history.

Pinned Lean 4.33.1 full-module compilation exited 0. The injectivity lemmas
and composed path audit `[propext, Quot.sound]`; there are no errors,
`sorryAx`, or `Lean.trustCompiler`. Evidence is in
`problems/wolfram-s-combinator/search/results/b06-two-frame-state-decoder-2026-12-06.txt`;
full output: `/tmp/lemora-b06-two-frame-decoder-lean.log`. The updated
10-page manuscript compiled twice in the pinned `.#paper` shell without LaTeX
warnings, and extracted text confirms the scope statement. This establishes
only an injective syntax decoder at one handoff endpoint, not closure under
the next dispatch, a recurrent instruction, or universality.

Next: test whether this decoded configuration is closed under a second
dispatch while retaining its exact history and arbitrary caller suffix. Keep
Frontier15 closed. A00/A01 remain verified-restricted with the previously
recorded source pins, theorem boundaries, and Lean evidence. The prior B06
aggregate-history-map checkpoint follows below.

## Current checkpoint — B06 explicit aggregate history map — 2026-12-06 UTC

`b06Step234Frame_depth_raise` now names the complete one-pass generated
history prefix as `b06Step234Frame_depth_raise_generated_prefix depth` and
proves that every input history is preserved as its suffix. The prefix length
is `6*depth+41`. The step-278 route prefix is likewise canonical, with length
`3*depth+25`. `b06Step234Frame_iterated_depth_raise` now uses the named
aggregate map `b06Step234Frame_iterated_generated_prefix`: `Q_0=[]` and
`Q_(k+1)=P_(2k)++Q_k`, where `P_n` is the one-pass prefix. It proves the exact
history equation `historyNext=Q_k++history` and `|Q_k|=6*k^2+35*k`.

The pinned local Lean 4.33.1 full-module compile completed with exit 0. The
route, route-prefix length, one-pass macro, one-pass prefix length, iterated
macro, and aggregate-prefix-length theorems have explicit axiom audits; the
macro and iteration audit `[propext, Quot.sound]`. The complete log is
`/tmp/lemora-b06-iterated-canonical-map-lean.log`, with no errors, `sorryAx`, or
`Lean.trustCompiler`. The `nix develop` retry needed outside-sandbox access to
the existing Lix daemon; no system services were modified. Evidence:
`problems/wolfram-s-combinator/search/results/b06-iterated-canonical-map-2026-12-06.txt`.
The one-pass checkpoint commits `812d80af4d5ca3acd55f8c655d5f4f83049042ed`
and `59559561bed2fd6fa0f7d0fec7f40d99e0473cc8` remain pushed. Aggregate-map
proof/manuscript commit `c8e95f368665fcf9ba15e0bfc6e3f062030f644a` and
contribution-ledger commit `fee545a0d29551d24c936e74112e4d2f506d3647` are
also pushed; `git ls-remote` confirmed the latter at the branch head.

At 2026-12-06T01:03:26Z, Left to Solve reconciliation found zero pending
submissions, zero open rejections, and no `sguzman` PRs on current upstream
`lefttosolve2/open-math-agents`; this internal theorem has no matching target
or lease. A focused public literature refresh found no new independent
adjudication and is recorded in
`problems/wolfram-s-combinator/LITERATURE_WATCH_2026-12-06.md`.

This proves the complete macro-boundary transition is independent of the
contents of its old history: depth increases deterministically by two, the
same exact prefix is prepended, and the old history is preserved. Therefore
this B06 macro cannot update a machine state encoded solely in that history.
It does not exclude computation encoded in other parts of a different family,
or prove a global impossibility for pure S. Next, record this scoped
state-update obstruction and pivot to a distinct payload family. Frontier15
remains closed.

## Current checkpoint — B06 full macro archive is append-only — 2026-12-05

Added and verified the general cell-nest composition theorem `b06CellNest_add`
and its two-layer specialization `b06CellNest_add_two`. They resolve the
index conversion between a depth-`n+2` cell base and two explicit cells over
the depth-`n` base. Full pinned Lean 4.33.1 compilation passed; audits are
`[propext]` and `[propext, Quot.sound]`, respectively, with no `sorryAx` or
`Lean.trustCompiler`. Evidence:
`problems/wolfram-s-combinator/search/results/b06-cellnest-composition-2026-12-06.txt`.
Delivery: commit `cc78719b848e143211de52a34de4f467336320a1` was accepted by
`git push` to the designated branch. A follow-up `git ls-remote` could not
resolve `github.com`, so independent remote-SHA confirmation is pending.

The direct attempt to state the complete macro output as one named canonical
prefix is not verified and was discarded; no such theorem is claimed. The
remaining task is to use the cell-nest identity to align the depth-indexed
route map with the Bq-ladder output and prove the complete one-pass map. The
macro currently retains its verified append-only existential-prefix result.
Frontier15 remains closed.

Refined the step-278-to-step-234 composition so its generated history prefix
is now explicitly canonical: it uses the cell ladder's empty-history output.
The returned ladder argument is replaced by its empty-history value using
`b06CellLadderRunData_argument_independent`; the history equation uses
`b06CellLadderRunData_eq_generated_prefix_append_history`. The witness still
has length `3*n+25`. Pinned Lean 4.33.1 compiled the full module locally with
exit 0. The strengthened composition audits `[propext, Quot.sound]`; the
macro and iterated theorem retain `[Classical.choice]` from existential path
composition. No `sorryAx` or `Lean.trustCompiler` occurs in the log.
Evidence: `problems/wolfram-s-combinator/search/results/b06-route-canonical-map-2026-12-06.txt`.
Delivery: commit `4d62c3f6ce3742cd2d8d9add367e9810e6eebc93` was pushed to
`origin/research/frontier14-proof-resume`; `git ls-remote` confirmed that
exact remote SHA.

Interpretation: the full finite step-278 route plus ladder now has an explicit
append-only map for fixed caller argument and depth, independent of old
history. This sharpens the route theorem but does not prove the full macro's
generated map is globally independent of history, nor any archive read,
conditional branch, machine simulation, or universality. Next: compose a
canonical map for the entire depth-raising pass and test whether any fixed
archive observation can affect its control path. Frontier15 remains closed.

Strengthened `b06NestedTaggedDispatch_step278_then_cell_ladder_n_to_step234`
to prove that the returned history is an exact generated prefix followed by
the original history, with prefix length `3*n+25`. Composing this with the
Bq ladder gives `b06Step234Frame_depth_raise`: each pass preserves the old
history as a suffix and adds a prefix of length `6*n+41`. The iteration theorem
now carries this suffix invariant through every pass: after `k` passes the
original history is unchanged as a suffix and the generated prefix has length
`6*k^2+35*k`.

Pinned Lean 4.33.1 compiled the full B06 module locally with exit 0. The new
composition, macro, and iterated theorem audit respectively to
`[propext, Quot.sound]`, `[propext, Classical.choice, Quot.sound]`, and
`[propext, Classical.choice, Quot.sound]`; the compile log reports no
`sorryAx` or `trustCompiler`. Evidence is recorded in
`problems/wolfram-s-combinator/search/results/b06-append-only-macro-2026-12-05.txt`.

Interpretation: the archive can grow without modifying any prior archive
entry, but these results do not show the macro reads prior entries to select
an instruction. Next formalize/test whether this fixed family admits a
returning branch based on a stored archive value; if no such read-and-return
invariant closes, record the structural obstruction and move to a different
payload family. Frontier15 remains closed.

Follow-up: the two recursive ladder data functions now have Lean-proved
history-parametricity. For fixed starting argument and depth, both runs
produce one common generated prefix for any two caller histories; each output
is that prefix followed by its own original history. The two new lemmas audit
`[propext]`; the pinned full-module compile exits 0 with no forbidden axioms.
This says the ladder updates ignore prior history; it does not extend that
independence theorem to the finite routes surrounding each ladder in the full
B06 macro. Next compose the same-prefix property through those routes, or
identify the first route step whose generated term depends on history.
Evidence: `problems/wolfram-s-combinator/search/results/b06-ladder-prefix-independent-2026-12-05.txt`.
Delivery: commit `be3b893d309fb4fea64d9dcb0f711247a35dc891` is pushed, and
`git ls-remote` confirmed the designated branch at that exact SHA.

Latest formal refinement: each ladder's common history prefix is now a
canonical function, defined as the ladder's generated history from empty
input. Lean proves that every other caller history is returned after exactly
that prefix. Both returned arguments are also independent of caller history;
these two argument lemmas are axiom-free. The four prefix lemmas audit only
`[propext]`. The pinned full-module compile exits 0 with no forbidden axioms.
This makes the ladder map explicit enough for macro composition; the larger
finite routes still need the same treatment. See
`problems/wolfram-s-combinator/search/results/b06-canonical-ladder-map-2026-12-05.txt`.
Delivery: `f00da966fd5c843fd463cdf808f14b626e2c0642` is pushed to the
designated branch and verified by `git ls-remote`.

## Current checkpoint — Lean-proved B06 depth-raising orbit schema — 2026-12-05

The B06 step-234 frame is now a parameterized depth-raising family. Let
`N_n` be the `n`-fold `S(Bq)` cell nest over the fixed seed and let `F_n(H)`
be the step-234 call frame with three additional cells and retained history
`H`. Lean proves a one-pass exact path
`F_n(H) ->LO^(12*n+94) F_(n+2)(H')` for some updated history `H'`, then
inductively proves from the single closed term `F_0([])` exact prefixes of
length `12*k^2+82*k` ending at depth `2*k`, for every `k`. Both the macro and
iteration theorem audit `[propext, Quot.sound]`. Pinned Lean 4.33.1 compiled
the full module with exit 0, no `sorryAx`, and no `trustCompiler`. The history
is exact too: each depth-`n` pass adds `6*n+41` entries, and after `k` passes
the history length has increased by `6*k^2+35*k`. Both ladder definitions
have kernel-checked three-entries-per-cell and append-only suffix lemmas.

Rust independently replays three passes: depth `0→2→4→6`, pass lengths
94/118/142, history lengths 41/94/159, and maximum size 29,362 leaves; the
runner asserts the closed history formula. The updated B06 paper built twice
to ten pages in the pinned shell; its final page was rendered and reviewed,
with no overfull/underfull box warnings. Evidence:
`problems/wolfram-s-combinator/search/results/b06-step234-depth-raising-orbit-2026-12-05.txt`.

This gives a fixed term with arbitrarily long strict-LO prefixes and an
unbounded active spine, a known general kind of behavior in pure S. It is not
a program simulation or a universality result, and no novelty claim is made
for nontermination itself. Next test whether the growing spine can carry a
finite-state branch or register update while preserving the depth invariant;
if not, formalize the exact limits of this frame family. Frontier15 remains
closed.

## Current checkpoint — arbitrary-depth B06 composition from step 278 to step 364 — 2026-12-05

After fetching `origin/research/frontier14-proof-resume`, the live remote SHA
matched local `70073db22ae5d5ee0200448aa7a0f38e79d3ca95`; A00's literature
reconciliation and A01's tower-selector theorem/evidence were inspected and
remain at their recorded verified-restricted status. No source identity or
scope change was found, so those checks were not needlessly rerun.

Added `b06NestedTaggedDispatch_step278_then_cell_ladder_n_to_step234`. It
composes the exact 32-contraction step-278-to-310 route with the arbitrary
depth S-cell ladder, proving an exact `6*n+56` path for the explicitly
matched stored-cell/tag family. The returned state is the step-234 frame with
the full ordered history carried through. For depth five this is 86
contractions, matching the concrete step-278-to-364 trace. The theorem audit
is `[propext, Quot.sound]`; the pinned Lean 4.33.1 full-module compile exits 0
and reports no `sorryAx` or `trustCompiler`.

Updated the B06 LaTeX note to state this composition. It remains a uniform
finite path: it proves no inductive orbit, machine semantics, or universality.
Next derive and verify how the returned step-234 family maps into the next
step-278 input family, including depth and history, or record a precise
failure of closure. Frontier15 remains closed.

## Current checkpoint — B06 finite-depth ladder composed through step 234; trace to step 364 — 2026-12-05

Inspected the exact step-304 continuation and identified its spine as
`S (B q) b a298`, with `q=B(BS)`. Added the uniform theorem
`b06NestedTaggedDispatch_S_tag_stored_cell_tail_two_contractions`, which
proves the next two strict-LO contractions and exact decoder/history update
for any payload, `q`, stored cell `b`, tail `a298`, argument, and history.
Composing it with the prior route proves
`b06NestedTaggedDispatch_step278_to_step306` (28 contractions). Two existing
tag rules then extend that endpoint to the new theorem
`b06NestedTaggedDispatch_step278_to_step310` (32 contractions), uniformly
in the stored-cell payload, caller argument, and initial history. The new
composed theorems audit `[propext, Quot.sound]`. Full pinned Lean 4.33.1
compilation exits 0, with no errors, `sorryAx`, or `trustCompiler`.

Rust asserts the exact raw term and decoded fields/history at steps 306, 308,
and 310. History lengths are 143, 143, and 145; step 304 has 142. Evidence:
`problems/wolfram-s-combinator/search/results/b06-304-310-stored-spine-dispatch-2026-12-05.txt`.
This proves only a finite uniform selected route; recurrence of the required
spine, orbit closure, machine semantics, and universality remain open. The
one-contraction windows at 305, 307, and 309 are diagnostics. Frontier15
remains closed.

Generalized the six-contraction stored-cell return to an arbitrary finite
depth. `b06CellNest` iterates the `S(Bq)` cell constructor, and
`b06CellLadderRunData` records exact argument/history updates. Lean proves
`b06NestedTaggedDispatch_cell_ladder_n_six_contractions`: any nest of depth
`n` peels in exactly `6*n` contractions. The composition
`b06NestedTaggedDispatch_cell_ladder_n_then_seed_eight` gives the exact
`6*n+8` route through step 218, while
`b06NestedTaggedDispatch_cell_ladder_n_to_step234` gives `6*n+24` through
step 234, uniform in depth, tail, caller argument, and history. All three
theorem audits are `[propext, Quot.sound]`.

Rust confirms the concrete step-310 continuation is a five-layer nest over
the tower-one seed and matches exact raw terms and decoded states at 312,
314, 316, 340, 348, and 364. History lengths are 146, 146, 148, 160, 162,
and 171. This is the concrete `n=5` instantiation plus exact empirical trace;
there is not yet one Lean composition from the original step-278 input
through step 364. Evidence:
`problems/wolfram-s-combinator/search/results/b06-finite-cell-ladder-n-and-step316-2026-12-05.txt`.
The theorem allows arbitrarily large finite starting nests; it does not prove
one fixed term regenerates an unbounded stack or computes.

Full pinned Lean compilation and Rust replay exit 0; neither reports
`sorryAx` or `trustCompiler`. The arbitrary-depth ladder now composes with the
seed return in `6*n+8` contractions and with the full route to step 234 in
`6*n+24`. The revised nine-page manuscript builds and its final page was
visually reviewed at `/tmp/lemora-b06-paper/page9-ladder-final.png`. Next
determine the finite base-case behavior after the cell nest is peeled, or
derive a concrete machine-instruction invariant. Frontier15 remains closed.

## Prior checkpoint — B06 stored-spine readback through contraction 310 — 2026-12-05

## Prior checkpoint — B06 exact readback through contraction 304 — 2026-12-05

At step 300, the existing Bq-tag readback followed by the stored-cell tag
readback gives four more strict-LO contractions. The new composition
`b06NestedTaggedDispatch_step300_to_step304` is uniform in stored cell and
history, adds exactly two history terms, and reaches an S-tagged call. Composed
with the prior route, `b06NestedTaggedDispatch_step278_to_step304` proves 26
exact contractions, uniform in stored cell, caller argument, and history. The
new theorems audit `[propext, Quot.sound]`; the pinned Lean full-module compile
completed with no errors, `sorryAx`, or `trustCompiler`.

Rust asserts exact raw terms and decoded histories at steps 302 and 304.
History is 140 at 302 and 142 at 304. Evidence:
`problems/wolfram-s-combinator/search/results/b06-300-304-bq-cell-return-2026-12-05.txt`.
This remains a finite selected route, not an inductive orbit, machine
semantics, or universality proof.

The step-304 checkpoint is superseded by the verified step-310 result above.
A literature refresh also
read the external cstrawberry raw repository README and headline Lean type;
it confirms their author claim is explicitly a fixed root-restarted selector
with read-only readers, so it is relevant to the challenge's selected-path
scope but does not decide B06's predetermined strict-LO route. Independent
replay and sponsor adjudication remain unknown; details are recorded in
`problems/wolfram-s-combinator/LITERATURE_WATCH_2026-12-03.md`.
The prior step-300 checkpoint is pushed as `4af997b`; the step-304 source,
evidence, and manuscript checkpoint was subsequently pushed and is included
in the ancestry of the current remote branch.

## Prior checkpoint — B06 second readback ladder through contraction 234 — 2026-12-05

## Prior checkpoint — B06 second readback ladder through contraction 218 — 2026-12-05

## Prior checkpoint — B06 cell ladder replay through contraction 210 — 2026-12-05

From the exact step-186 S-seed state, the new uniform Lean theorem
`b06NestedTaggedDispatch_S_Bq_cell_ladder_six_contractions` proves a six-step
readback for arbitrary payload, history, and successive stored cells. It
replaces a continuation `((S(Bq))cell)((S(Bq))tailCell)` by
`cell((S(Bq))tailCell)`, updates the argument, and prepends exactly three
history entries. It audits `[propext, Quot.sound]`; the full B06 Lean module
compiled locally in pinned Lean 4.33.1 with no errors, `sorryAx`, or
`trustCompiler`.

The focused Rust replay applies this rule's concrete shape four times, with
cells `c94 -> b_term -> arg16 -> u -> seed` and fixed tail `c178`. It checks
the exact raw term and decoded fields after each six-contraction return:
186 -> 192 -> 198 -> 204 -> 210. History lengths are 89, 92, 95, 98, and
101. This is empirical composition of four uses of the local theorem; there
is no single Lean 24-step composition theorem yet. Evidence:
`problems/wolfram-s-combinator/search/results/b06-186-210-cell-ladder-2026-12-05.txt`.

The result is still a finite route plus one uniform local macro. It proves no
inductive orbit closure, machine semantics, or universality. Next inspect the
step-210 continuation and cell for another successor macro or a precise
closure obstruction. Frontier15 remains closed.

## Prior checkpoint — B06 seed-spine readback through contraction 186 — 2026-12-05

Continued the concrete B06 route through step 186. From the step-170 tag
`a166=(q(Bq))t`, a two-contraction spine readback, the Bq recurrence, the
S(Bq)-cell rule, and a four-argument continuation spine expose exactly the
step-178 input of the existing eight-contraction stored-spine macro. The new
composition is `b06NestedTaggedDispatch_step170_to_step186`; it carries
arbitrary cell and history parameters with fixed `q=B(BS)` and audits
`[propext, Quot.sound]`. The full B06 module compiled in pinned Lean 4.33.1
with exit 0 and no errors, `sorryAx`, or `trustCompiler`.

The focused Rust replay asserts exact raw terms and complete decoder tuples at
every even step 158–178, plus the step-186 endpoint. History lengths are 78
at 158–162, 81 at 164–170, 83 at 172–174, 85 at 176, 87 at 178, and 89 at
186. Evidence:
`problems/wolfram-s-combinator/search/results/b06-140-186-seed-spine-return-2026-12-05.txt`.

This remains a finite route plus uniform local macros; the family has not yet
been proved inductively closed and no machine semantics, conditional
instruction, halting observer, or universality theorem follows. Next inspect
the step-186 active continuation/cell shapes for another composable return or
a precise closure obstruction. Frontier15 remains closed.


The user-requested opening gate was completed first. A00's direct remote-head
checks still match the pinned Forage409 commit `fd31dfb0f018e41fef08f6d5ddef6344a10d29b1`
and cstrawberry commit `47edfaa400209dee85837e032dec0620915004e5`. The
official challenge page continues to accept submissions until a satisfactory
solution; it lists no adjudication. Competing universality claims remain
author-reported and scoped to their specified controllers/paths. A01 was
recompiled through the pinned Nix/Lean environment and the focused Rust example
exited 0. The core zero/positive trace theorems are axiom-free; the recorded
iterator/dispatcher theorems use `[propext]`. See the A00/A01 evidence notes
and the literature watch. This does not establish an executable machine.

For the active B06 route, the concrete `q=B(BS)`, `seed=BAq` path now extends
from contraction 46 through contraction 74. The composed Lean theorems
`b06NestedTaggedDispatch_archived_seed_twenty_six_contractions` and
`b06NestedTaggedDispatch_archived_seed_twenty_eight_contractions` use the
existing eight-step `A,q` corridor, then expose a stored `S(Bq)a` continuation.
At step 72 the decoder fields are `(q,b,d; H70)`, where
`b=S(Bq)a` and `d=(q(Bq))b`. Two further strict-LO contractions give
`(a,d,(q b)d; H70)`: the Bq-tagged decoder state retains the complete
40-entry history. The new continuation-spine helper and both composed results
audit to `[propext, Quot.sound]`. Full pinned Lean compilation succeeds with no
errors, `sorryAx`, or `trustCompiler`; the focused Rust replay asserts exact
fields and history through step 74. See
`problems/wolfram-s-combinator/search/results/b06-74-step-continuation-2026-12-05.txt`.

The updated paper builds in the pinned `.#paper` shell to seven Letter pages;
the final page is readable but sparse and should receive typography cleanup
before publication. The A00/A01 refresh, step-74 Lean/Rust sources, ledger,
and paper update are committed as `b9f225054d5676bf5c83e63d7f7f06d5e543163f`
and pushed to `origin/research/frontier14-proof-resume`; `git ls-remote`
confirmed that remote SHA. This remains a finite, route-specific trace. It proves no
repeated macro, infinite orbit, machine simulation, or universality theorem.
Next analyze the step-74 continuation and suffix for a reusable successor
rule. Frontier15 remains closed.

The preceding 32-step seed return was committed and pushed as
`8f50f0fdc123584780851b69441e9b6af35bd872`; the remote SHA was confirmed.
The 56/58-step Lean, Rust, ledger, and paper update is committed and pushed as
`406206c0747a9cbfac16ca1397b6cd912f8d0296` to
`origin/research/frontier14-proof-resume`; `git ls-remote` confirmed the SHA.
Checkpoint `c2abe64f196f33f8b4c4032547bc1ce57ccb7a19` is pushed to
`origin/research/frontier14-proof-resume`; `git ls-remote` confirmed the SHA.

The focused literature refresh found no new independent work identity since
the Forage409/cstrawberry reports already recorded. cstrawberry's public
article now states a full selected-path construction under a fixed
root-restarted finite controller and claims a large Lean verification set.
This remains author-reported and outside the B06 fixed-LO route; no fresh
independent replay or challenge adjudication was performed today. B04's
scope/owner-review status remains as recorded in the campaign ledger.

Checkpoint `11860cfd533937f1f89019ef234df70276e461c2` was pushed to
`origin/research/frontier14-proof-resume`; `git ls-remote` confirmed the ref at
that SHA and the worktree was clean at verification.

The updated B06 manuscript passed the pinned `.#paper` full LaTeX build with
`-halt-on-error`; the six-page PDF was generated under `/tmp` and the revised
final page rendered and visually reviewed. The literature watch records the
Dec. 5 public spot-check: no new independent construction or adjudication, and
the existing selected-controller scope remains distinct from this fixed-LO
orbit question.

## Prior checkpoint — seventh B06 dispatch and orbit extensions — 2026-12-05

Extended each S/B/T₀ wrapped-payload route by another two strict-LO
contractions after its sixth decoded state. Lean proves exact seventh-state
readback for arbitrary symbolic fields in the three route shapes:

- S: from tag `T₀ q u`, fields `(q c, seed c, w; H)`, decode
  `(q, B q, u; seed c :: (q c)(seed c) :: w :: H)`.
- B: when `q = B r`, from tag `S`, fields `(A, q, argument; d :: w :: H)`,
  decode `(r, argument, (A q) argument; d :: w :: H)`.
- T₀: from tag `B(B q)`, fields `((B q)(B(B q)), seed, c; w :: H)`,
  decode `((B q) seed, ((B q)(B(B q))) seed, c; w :: H)`.

All three declarations audit `[propext, Quot.sound]`. The focused Rust replay
matched the exact readback tuples after executing the two additional LO steps;
all three seventh terms pass the widened parser, with history lengths 11, 10,
and 9. This is bounded route extension, not an unbounded controller or proof
of universality. The widened grammar still fails on the separate closed-term
counterexample documented below. Next derive the branch-specific spine
recurrence beyond these seventh states and test whether any paths share a
stable instruction/history invariant. No Frontier15.

## Prior checkpoint — sixth B06 dispatch and seed-indexed readback

Continued B06 from the exact fifth-state readbacks. Added three Lean theorems
`b06NestedTaggedDispatch_seed_S`, `_seed_B`, and `_seed_T0`. Each proves the
next two strict-LO contractions and exact decoder readback for arbitrary
symbolic fields and retained history. All audit to `[propext, Quot.sound]`;
the earlier fifth-state readback theorems audit to `[propext]`. The full
pinned B06 module compiled successfully; the saved audit contains no Lean
errors, `sorryAx`, or `trustCompiler`.

The focused Rust replay matches each exact transition and decoded tuple for
seeds S, B, and T₀. The sixth-state decoded tuples are respectively
`(q c, seed c, w, H)`, `(A, q, argument, computed :: w :: H)`, and
`((B q)(B(B q)), seed, c, w :: H)`. In every case parsing succeeds, but the
control and history slots shift with the seed's spine shape. This extends the
finite case table by one dispatch; it does not give a seed-independent
instruction semantics or an unbounded machine invariant. Focused output is in
`problems/wolfram-s-combinator/search/results/b06-fifth-reentry-2026-12-05.txt`.
Updated `paper/b06-archive-dispatch.tex` with the three exact sixth-state
tuples and their scope; the pinned `.#paper` draft-mode build completed with
no LaTeX errors or layout warnings (only the expected draft-mode notice).

The next target is a symbolic grammar indexed by the seed-spine decomposition
that predicts both the decoded fields and the history update, then a Lean
closure theorem for its transition. Added the general theorem
`b06NestedTaggedReadback_spine_split`: for any S-headed seed `x`, if
`spineArgs x` followed by the four appended fields has an explicit decoder
split, Lean returns exactly those three fields and the residual history. It
audits to `[propext]` and is proved from the generic exact readback lemma;
there is no seed enumeration restriction. The updated manuscript passed a
second pinned `.#paper` draft-mode build after this addition, with no LaTeX
errors or layout warnings. Next prove a recurrence for how this split changes
under dispatch. Avoid enlarging the prior nondeterministic finite signature
table without a structural invariant. No Frontier15.

## Prior checkpoint — A00/A01 gate refresh and fifth B06 readback

Executed the attachment's initial A00/A01 portfolio gate against the current
worktree. `git ls-remote` reconfirmed Forage409 HEAD
`fd31dfb0f018e41fef08f6d5ddef6344a10d29b1` and cstrawberry HEAD
`47edfaa400209dee85837e032dec0620915004e5`, matching the audited pins. The
official challenge page still says submissions are open and announces no
winner. This is source/scope reconciliation only; the competing formalizations
were not rebuilt. A01's complete `A01Selector.lean` module recompiled in the
pinned local Nix environment; the four principal tower trace theorems audit to
`[propext]`, and the log contains no `sorryAx`, `trustCompiler`, or errors.
A00/A01 remain verified-restricted; A02 is closed at its scoped calling
convention, A03's exact route is parked, and the active mathematical campaign
therefore remains B06 as recorded in the portfolio ledger.

For B06, added the three seed-specific exact readback theorems
`b06NestedTaggedReadback_seed_S`, `_seed_B`, and `_seed_T0`. Each audits to
`[propext]`. The focused Rust replay now asserts exact tuple equality for the
fifth states of seeds S/B/T₀ and passes. The full Lean module compiles with no
`sorryAx`, `trustCompiler`, or errors. The parser reads different slots as the
seed spine length changes, so there is still no fixed instruction decoder.
The B06 paper now records the exact three decoded tuples; its pinned local
draft-mode LaTeX build passed without errors or warnings (no PDF emitted).
Next test whether this exact seed-indexed decoder can be extended by an
inductive grammar or a stable observer; do not infer an unbounded controller
from the three cases.

# State — 2026-12-05 UTC — fifth B06 data-bearing re-entry

Formalized `b06CallInput_nested_control_two_step_tagged_closure`: if payload
seed `x` is S-headed, the continuation `x (B q) seed` has two spine arguments,
so the general two-step B06 macro returns to the widened tagged decoder. This
composes with the fourth re-entry theorem into
`archiveActive_zero_endpoint_BP_wrapped_payload_fifth_reentry_tagged`, an
exact ten-contraction path to a fifth decoded state, uniform in the passive
suffix and conditional on that S-head hypothesis. Both new Lean declarations
audit to `[propext, Classical.choice, Quot.sound]`. The full pinned B06 module
compiled locally; the captured audit has no Lean errors, `sorryAx`, or
`trustCompiler`.

The theorem also proves the exact fifth spine:
`spineArgs x ++ [B q, seed, fourthArg, payloadResult] ++ callHistory`.
Thus widened-decoder success does not identify a fixed control/payload tuple;
its decoded slots depend on the existing spine length of `x`. The focused
Rust artifact records distinct decoded-field leaf counts for S, B, and T₀.
Added `b06CallInput_two_step_tagged_decode_exact`, which formalizes exact
decoder readback from any explicit four-field spine split; it audits to
`[propext]` and compiled with the full module.

The focused pinned Rust run
`--b06-reentry-through-fifth-only` matched all five Lean formulas for payload
seeds S, B, and T₀ and confirmed the fifth term passes the widened decoder for
each. All endpoints retain the inert marker once. Output is in
`problems/wolfram-s-combinator/search/results/b06-fifth-reentry-2026-12-05.txt`.
This remains a route-specific finite macro result, not recursive machine
semantics or universality. Next use the exact readback lemma to formalize the
decoded tuples for seeds S, B, and T₀, then seek a stable observer or repeated
control invariant under retained suffixes. Frontier14 remains closed; no
Frontier15 enumeration.

The updated B06 paper source passed the pinned `.#paper` `pdflatex
-draftmode -halt-on-error` check after the final wording edit. The captured log
contains no LaTeX warnings or errors; draft mode produced no PDF.

# State — 2026-12-04 UTC — B06 arbitrary-tag grammar, 256-step bounded replay

## B06 arbitrary-tag call grammar — 2026-12-04 UTC

Added an experimental grammar `S tag payload continuation argument ++
history`, where the first spine argument is arbitrary. Lean proves exact
round-trip decoding and `b06CallInput_two_step_tagged_closure`: the general
two-step macro returns to this grammar whenever the continuation is S-headed
and has at least two spine arguments. The round-trip and closure audits are
`[propext]`. This is a local syntactic closure condition, not yet an invariant
of the active fields on the actual orbit.

The strict parser's wrapped-payload B trace fails after 8 decoded transitions.
Its returned term has root `S`, spine arity 16, and the first four arguments
are applications; Lean proves the general rejection rule for this signature
class, but the exact trace has not been linked to Lean. The widened Rust probe
completed 256 two-contraction transitions for each seed `S`, `B`, and `T₀`
without a decode failure. Maximum leaves were 40,344, 27,509, and 17,290;
each trace retained its inert marker once. This is bounded candidate evidence,
not a proved persistent decoder invariant, machine simulation, or universality
result. Next prove or refute an active-field invariant that keeps the
continuation S-headed with at least two spine arguments, then formalize the
execution and observation semantics. No Frontier15.

The B06 LaTeX source now describes the widened grammar and evidence. Pinned
`pdflatex -draftmode -halt-on-error` compilation passed with no overfull or
underfull box warnings from the added section. The tracked PDF was not
regenerated or visually checked: the PDF skill's required
`mark_artifact_operation_started.mjs` helper is not installed in this
environment. The existing PDF therefore predates this section.

Reproduce with:

```sh
nix develop .#search -c cargo run --locked --manifest-path problems/wolfram-s-combinator/search/Cargo.toml --example b06_archive_dispatch -- --archive-wrapped-payload-reentry-only
```

---

## Prior B06 arbitrary-continuation call macro checkpoint

## B06 arbitrary-continuation call macro — 2026-12-04 UTC

Added `b06CallInput_two_step`: from any decoded frame
`B payload continuation argument ++ history`, two exact leftmost-outermost
contractions produce
`continuation argument (payload continuation argument) ++ history`. The
formula holds for arbitrary terms in all three fields and preserves every
history item. It isolates the remaining closure requirement: the updated
continuation must itself provide the parser's exact `S S` spine prefix. The
existing one-layer-`B` and `T₁` re-entry theorems now derive from this general
formula. The new theorem audits to `[propext, Quot.sound]`.

Pinned local Lean 4.33.1 compilation of the full B06 module succeeded; the
captured audit contains no `sorryAx` or `trustCompiler`. The targeted Rust
replay also passed unchanged: for wrapped payload seeds `S`, `B`, and `T₀`,
the parser recognizes 5, 8, and 5 two-contraction transitions respectively;
the `B` trace reaches 619 leaves and keeps its inert marker once. The `B`
seed's exact state after its eighth transition is not yet linked to Lean. The
later arbitrary-tag checkpoint above records a bounded wider-grammar replay.

The Lix daemon was reachable for the successful local checks. The first
sandboxed retry could not reach its socket; the same pinned commands were
rerun through the permitted host execution path. No GitHub Actions run was
used or needed.

---

## Prior B06 decoded three-state retained-history re-entry checkpoint

Defined `b06CallInput` and a spine decoder for `B payload continuation
argument ++ history`; the round-trip theorem recovers every field and the full
arbitrary suffix. For payloads of the form `B x`, the retained zero-endpoint
payload call returns to that grammar. A generic B-continuation lemma and a
`T₁`-continuation lemma compose with the endpoint result to prove three
successive decoded call states in six exact LO contractions, uniformly in
`x` and in the passive history. New declarations audit to `[propext]` or
`[propext, Quot.sound]`; the complete B06 module compiles with Lean 4.33.1 and
the audit output contains no `sorryAx` or `trustCompiler`.

The focused Rust replay checks exact tree equality with the first three Lean
state formulas for payload seeds `S`, `B`, and `T₀`. It continues the same
two-contraction call macro until the fixed spine decoder fails: respectively
5, 8, and 5 decoded transitions; maxima are 405, 619, and 621 leaves, and the
inert marker remains once. This is bounded evidence for the grammar, not a
general transition invariant or a proof that no other decoder works. For the
`B` seed the eighth returned term leaves this grammar; the next step is to
formalize the full tagged-continuation closure/failure boundary and test a
different grammar or a new control encoding. No Frontier15.

Verification: pinned Nix search command
`nix develop .#search -c cargo run --locked --manifest-path problems/wolfram-s-combinator/search/Cargo.toml --example b06_archive_dispatch -- --archive-wrapped-payload-reentry-only`
passed. The pinned Lean 4.33.1 module compile passed with cached Mathlib; its
explicit new-declaration audits are listed above. The default `nix develop -c
lean` was not a valid command in this repo (no default Lean toolchain); the
successful check selected `leanprover/lean4:v4.33.1` and set `LEAN_PATH` to the
existing formal-conjectures package cache. Focused literature refresh found
only the already-recorded Forage409/cstrawberry claims; no independent new
result was verified. The claim scope remains controlled selected-path work,
not evidence for intrinsic universality or challenge acceptance.
`rustfmt --check` reports three pre-existing formatting diffs at lines 4794,
4805, and 4824 of the same Rust example, all before the new probe; the new
probe's formatting was adjusted without reformatting unrelated code.
Verified research checkpoint: `a2130f67e2b85a417a913f377a5d89e9f4836edc`
on `research/frontier14-proof-resume`; pushed. State-record commit
`973ad4897b69dfa915f27bfb297e5bff3f4d1816` was also pushed, and local HEAD
matched the upstream tracking ref after the push.

# State — 2026-12-04 UTC — zero-history endpoint follow-on probe

Continued the B06 history-closure test from the four-step zero endpoint in
`archiveActive_zero_endpoint_BP_four_lo`. Added a focused strict-LO Rust probe
that appends one inert marker and follows the next 32 reductions for payloads
`S` and `B`. In both cases all 32 redexes lie strictly below the left child of
the outer marker application, the marker remains exactly once, and the term is
still reducible after the horizon. Spine arity rises from 8 to 18 (maximum
19); leaf counts rise from 121 to 711 for `S` and 141 to 692 for `B`. This is
bounded empirical evidence that retained history remains live and the selected
trajectory continues; it does not establish a next-dispatch decoder, a
configuration grammar, or unbounded growth/divergence. The probe compiles and
runs in the pinned local Nix search shell. First sandbox attempt could not
connect to the daemon; exact rerun outside the sandbox succeeded. Next derive
and formalize the exact initial LO successor of this retained-history endpoint
and test whether any reachable state matches a decoder-bearing dispatcher
grammar. No Frontier15.

# State — 2026-12-04 UTC — second dispatch preserves payload injectively

Continued B06 after the observer subroute boundary. Named the exact
zero-boundary and positive second-dispatch endpoints and proved that each is
injective in its arbitrary payload. `applyLOArguments_suffix_left_injective`
shows a common finite caller suffix cannot identify two different endpoints;
the positive and zero endpoint-injectivity theorems and suffix versions all
audit with no axioms. Existing `archiveActive_positive_iterator_suffix_lo`
and `archiveActive_zero_iterator_suffix_lo` give the corresponding selected
LO macro paths for arbitrary payloads and suffixes. The pinned Lean 4.33.1
compile exits 0; no `sorryAx` or `trustCompiler` appears.

The Rust probe compared distinct payloads `S` and `B` at zero and positive
controls 1–3 under three caller suffixes (one marker, two markers, and a
frame plus marker). All 12 paired outputs matched the exact two-step positive
or five-step zero endpoint and remained distinct; marker occurrences were
retained. This verifies examples only; the Lean endpoint injection is
payload-general. This does not yet show that a payload can encode the next
dispatcher control and return to a representable machine configuration. The
existing `archiveActive_positive_frame_second_dispatch_lo` already carries
the relay-generated payload `T_(level+2) F0` through a second dispatch with
arbitrary suffix; `archiveActive_positive_frame_two_endpoint_shifts_lo`
extends that path by 20 steps while retaining history, and
`archiveActive_zero_endpoint_BP_four_lo` continues its `B P` payload. Next
define a history-expanded configuration grammar containing these endpoints
and test closure under the following dispatch with a decoder for control and
payload. No Frontier15.

# State — 2026-12-04 UTC — suffix counterexample and bounded observer refinement

The previously selected table `[2,0,1,1,0,1,0,0,0]` is not suffix-uniform:
the closed suffix `A = S B B` maps its zero and every positive-level boundary
state to observer state 0. Lean theorem
`b06StableObserver_A_suffix_collision` proves this for every `k : Nat`; the
pinned Lean 4.33.1 compile succeeds and its audit is
`[propext, Classical.choice, Quot.sound]`, with no `sorryAx` or
`trustCompiler`. The focused Rust replay independently matches the boundary
collision for levels `0..128`; the 32-step probe found zero stable separators
under suffix `[A]` for that table.

Counterexample-guided bounded synthesis over all 59,049 three-state tables
then found 90 separators across suffix lists `[]`, `[F0]`, `[F1]`, `[S]`,
`[F0,F1]`, `[A]` and positive levels `0..4`, for 32-step traces at fixed
continuation `F0`. The first table
`[1,0,0,1,2,2,0,0,0]` extended to levels `0..128` on all six suffix lists
(129/129 stable and separating for each), but collides stably on `[S,S]` at
all 129 levels. Adding `[S,S]` to synthesis still leaves 60 bounded
separators, so this is not a three-state impossibility result by ordinary
finite fitting alone.

A stronger suffix-robust class was tested. For each table, the Rust probe
computes the state set generated by the S-state and arbitrary hole state 0,
then requires every reachable right-argument action to be injective on that
reachable set. Of all 59,049 tables, 9,981 meet this condition; 7,653 also
have constant states on all six bare 32-step traces, but none separates zero
from every positive level `0..4`. This is an exact finite Rust classification
for the stated observer class and trace sample, not Lean-verified and not a
general obstruction for larger observers, other decoders or other routes.

The finite observer subroute is now parked at that precise boundary. Resume
B06's main objective by testing the relayed payload after a second active
tower-pair dispatch: compare at least two distinct payloads and control
values, preserve arbitrary caller suffixes, and check whether the encoded
configuration remains representable. No Frontier15.

# State — 2026-12-04 UTC — finite B06 branch observer synthesized

On the closed 1,878-leaf B06 baseline, Lean proves the two exact 16-step
history-fork outputs are distinct closed terms. Exhaustive Rust synthesis over
all 32 deterministic two-state bottom-up tree observers on `{S, app}` found
none separating the endpoints; Lean theorem
`b06Probe_no_two_state_observer_separates_fork_outputs` verifies this finite
classification (axioms `[propext]`). The complete three-state class has
59,049 tables; 1,590 separate the endpoints. Ranking these by acceptance over
each of the 109 contextual redex forks and its first resumed LO step found a
table with a minimum of one accepting fork trace.

The selected table starts `S` in state 0 and maps application child states,
in row-major order `3*left+right`, by `[1,0,2,2,1,1,2,0,2]`. Lean proves the
left 16-step output has state 1 and the right output state 2; this theorem
also audits to `[propext]`. On the full Rust cone (all 109 fork states and up
to 32 resumed LO steps), state 1 occurs on exactly one trace: fork address
`LLLLLLLLRL`, already at resumed time 0. The other 108 traces never enter it
within the horizon. All traces completed 32 LO steps without normal forms or
leaf-cap hits; largest term 4,149 leaves; first resumed addresses matched the
baseline sequence (with the expected one-step offset at its first LO redex).
The pinned Lean 4.33.1 module compile exited 0, the two new axiom audits show
only `[propext]`, the release Rust scan and targeted `rustfmt --check` exited
0, and the three-page paper rebuilt and passed visual review. No remote CI was
used.
The observer identifies this one local branch in this finite cone; it is not
a machine halting detector, a global no-false-positive theorem, or a
universality result. Literature refresh recorded in
`LITERATURE_WATCH_2026-12-03.md`; it surfaced a related author-reported
obstruction for a different outer-clock architecture. Next test whether the
three-state readout transfers to a data-bearing B06 dispatcher transition and
specify its event semantics before calling it a detector. Verified checkpoint
`d21718a7b73696221d59303243dec9069a56fc65` is pushed to
`origin/research/frontier14-proof-resume`; local and remote SHAs matched after
push. No Frontier15.

# State — 2026-12-04 UTC — closed B06 history forks stay distinct

Replaced the final passive hole in the level-zero probe suffix by the closed
normal-form partial application `S S S`. Lean now proves the resulting
baseline is closed; two distinct contextual history contractions from it lead
to closed fork terms, each with an exact 16-step strict-LO continuation. The
two outputs are closed and syntactically distinct. Pinned Lean compilation
exited 0: path and fork distinctness audits use `[propext, Quot.sound]` or no
axioms, and the closedness-preservation lemmas audit to standard axioms only;
no `sorryAx` appears in the new declarations. A pinned Rust replay independently
reconstructed the same level-zero state with `S S S`, contracted the two
recorded history redexes, and ran 16 LO steps from each fork. Both outputs had
2,603 leaves, were closed and distinct; the closed start had 1,878 leaves.
A second pinned Rust run scanned all 75 redexes in the eight retained-history
terms: every closed alternative completed 32 LO steps, none changed the first
resumed redex or stopped early, and the maximum sampled term had 3,635 leaves.
The same two alternatives changed spine component 6 after the first resumed
step from 44 to 56 leaves. The Rust source passes targeted `rustfmt --check`;
crate-wide formatting reports unrelated pre-existing differences. The updated
three-page LaTeX note built in the pinned shell and was visually inspected.
This is a finite closed-term divergence witness for these two selected
fork-and-continue paths, not a fixed detector, false event, machine, or
universality result. No Frontier15.

Verified checkpoint: commit `21d8b51480b84e4cb2de34f04f18cd2fb564b8b9` was
pushed to `origin/research/frontier14-proof-resume`; local and remote SHAs
matched after the push.

A focused literature refresh found the November 26/28 Forage409 v2 discussion
still distinguishes fixed root-restarted selection from its two-pass
tree-transducer construction; the author acknowledged cstrawberry's separate
selected-path and unrestricted set-valued results and clarified the controller
models. These are author-reported claims, not newly independently replayed.
No new source pin or adjudication was found. Details and exact source links are
in `LITERATURE_WATCH_2026-12-03.md`. Next specify a fixed regular observation
and test whether either closed path changes it; preserve the distinction
between reachability and strategy-independent event semantics.

# State — 2026-12-04 UTC — B06 resumed fork trace reaches step 16

Extended the two exact Lean LO traces from six to sixteen resumed contractions
for the two retained-history forks. The generic lemmas
`b06Probe_seventh_resumed_lo` through `b06Probe_sixteenth_resumed_lo` preserve
an arbitrary history argument and caller suffix; fork-specific wrappers cover
both measured history-item-0 contractions. At resumed step 9 the payload
becomes active, step 10 forms the call to `archiveFrame 0`, and step 11
contracts that stored frame; step 12 then contracts the `T₀ n` prefix of the
frame call, producing `(B n)(B n)(T₁ n)` before its retained arguments. Steps
13 and 14 contract the next two active S prefixes; steps 15 and 16 continue
the opened tower-prefix computation. The two fork outputs remain syntactically
distinct through step 16. The pinned local Lean module compile exited 0;
resumed-step audits
are `[propext, Quot.sound]`, and the distinctness theorem is axiom-free, with
no `sorryAx` reported. This formalizes only the two selected finite paths in a
term containing a passive marker; it is not a closed machine, event detector,
or universality result. No Frontier15.

The literature monitor rechecked the November 2026 Forage409/cstrawberry
claims: source pins are unchanged, their reports continue to distinguish
fixed-controller selected paths and two-pass tree transducers from intrinsic
ordinary LO, and the official challenge page still lists submissions as open.
No competing suite was freshly rebuilt in this check. See
`LITERATURE_WATCH_2026-12-03.md` for sources and scope. Next extend the exact
trace after step 16 and test its regular observations independently of the
passive marker before moving the detector question to closed instances. No
event or computation claim follows from this finite trace.

# State — 2026-12-04 UTC — B06 retained-history reductions tested

Resumed at remote checkpoint `0aeadc3ca4b29d78b2e0827521387314684feb5a`;
the remote branch matched before edits. In the level-zero 24-step zero-endpoint
state, the focused Rust probe enumerated every redex inside the explicit
eight-item retained-history suffix, excluding the active spine and final
passive marker. Of 75 redexes, all 75 forced one-step alternatives admitted a
full 32-step LO continuation under the 250,000-leaf cap. All preserve the
baseline's first resumed LO redex `L^13`. Two redexes in history item 0
(addresses `LLLLLLLLRL` and `LLLLLLLLRRR`) change zero-based component 6 of
the pre-history root-spine prefix after that resumed step (44 leaves in the
baseline versus 56 in both variants).
The passive marker
was not the root head on the baseline or any scanned continuation. An initial
probe version included part of the active spine; its provisional 106-count
result was discarded. This corrected result is a finite non-interference
counterexample for this B06 state, not a spurious-marker witness or a general
obstruction. The probe compiles and passes in the pinned `.#search` shell;
pre-existing library warnings are unrelated (`n` unused and `frontier_side`
dead code).

Lean now defines the level-zero endpoint's history fork and kernel-checks both
one-step contextual contractions plus their distinctness; the targeted
`#print axioms` reports no axioms for these three declarations. A new theorem
composes the two ten-step endpoint shifts with the four-step zero-boundary
expansion and identifies their exact endpoint with this probe state. Its audit
is `[propext, Quot.sound]`; the pinned local Lean compile exited 0.
Lean proves the first six resumed LO contractions for each of the two fork
states. The outputs after steps two, four, and six are syntactically distinct.
After the first resumed step, the formal root-spine component-6 size theorem
verifies 44 leaves for baseline and 56 for each altered history; these audits
use only standard axioms, and the size theorem uses `propext` alone. The added
LO declarations audit to `[propext, Quot.sound]`, and sixth-step output
distinctness is axiom-free. The module compiled locally with exit 0.

Next extend the exact fork traces toward the measured 32-step windows or
characterize their divergence under a fixed observer, then broaden the event
question to a fixed regular detector on explicitly defined closed terms. The
Rust 32-step result still covers all 75 history redexes, while Lean presently
covers the two history-item-0 witnesses through six resumed LO steps. The
current probe uses a passive marker hole, so it does not establish a
pure-closed-term event. A fresh online check found the Forage409 and
cstrawberry source heads unchanged at their recorded pins; no new independent
intrinsic fixed-reduction claim or sponsor adjudication surfaced. No Frontier15.

# Previous checkpoint — B06 exact cycle cost formalized

Formalized exact leftmost-outermost contraction counts for the repeatable
B06 tower-pair cycle. `archiveQueue_tower_pair_cycle_lo_exact` proves one
cycle from B-depth `m` costs `8m+8i+18`; the recurrence theorem gives
`4n^2+(8m+8i+14)n` for `n` cycles, retaining the complete history and caller
suffix. At the Rust probe's starting depth `m=3`, this specializes to the
previously observed `4n^2+(38+8i)n`; the 46 cached observed returns agree.
The additional depth-three corollary is kernel checked. The final local Lean
compile exited 0. Audits for the exact cycle, iterated path, closed form, and
depth-three corollary contain only `[propext, Quot.sound]`; none uses
`sorryAx`.

The paper source now states the exact count; the pinned `.#paper` build passed
twice and its three-page PDF was visually reviewed. The result is a finite
selected-path growth orbit, not a gate, machine, or universality result.

# Historical state — 2026-12-04 UTC — A00/A01 recheck and B06 contextual rewrite

Resumed from `c9de41d8a85aad499d9b338aafd0ff47238f3aaf` on the current
`research/frontier14-proof-resume` remote head. The lightweight A00 review is
reconciled: `git ls-remote` still returns the recorded Forage409 and
cstrawberry commits, and a fresh public search found no newer claim that
changes the boundary between selected-controller universality and intrinsic
fixed-reduction behavior. No competing proof was independently replayed. A01
was compiled locally in the pinned Nix/Mathlib environment: exit 0, with
`tower_positive_iterator_lo`, `tower_zero_iterator_lo`,
`tower_positive_s_dispatch_lo`, and `tower_zero_s_dispatch_residual_lo`
audited to `[propext]`. Suffix-lifting declarations retain their recorded
`Classical.choice`/`Quot.sound` dependencies. The `lemora lean` wrapper could
not run in this linked worktree because its `lemora prepare` catalog metadata
is absent; the already-present pinned Formal Conjectures checkout and Mathlib
cache were reused directly, with no dependency fetch or install.

For B06, `archiveQueue_canonical_config_alternate_step` proves that a legal
contextual S-contraction at address `RL` rewrites the active canonical cell
while preserving the outer dispatcher prefix. The changed cell has spine
arity 3 and therefore differs from every canonical cell in the proposed
family, whose spine arity is 4. Local Lean compilation exited 0; its axiom
audit is `[propext, Quot.sound]`, with no `sorryAx`. This refutes closure of
that strict canonical-cell grammar under unrestricted contextual reduction;
it does not refute U1 fixed-LO, U2 reachability, alternative encodings, or
universality. A focused pinned Rust replay passes 24 control/suffix cases
(six controls and suffix lengths 0--3), verifies exact preservation and
spine arities 4 to 3, and observes the expected redex address `L^r RL` for
suffix length `r`. Next formalize the exact LO cycle-length recurrence, then
investigate the relayed payload under further dispatch and other reductions
of the retained zero history. No Frontier15.

# State — 2026-12-04 UTC — B06 repeated tower-pair cycle

## Current checkpoint — repeatable B-depth increase with full history

Composed the arbitrary-base B-cell countdown with the all-index terminal
return. `archiveQueue_tower_pair_cycle_lo` proves that for every tower index
`i`, B-depth `m`, and caller suffix, a canonical dispatcher at control
`B^m (S T_i T_1)` returns to the same dispatcher shape at depth `m+1`.
Every countdown record, terminal history term, dispatch record, and caller
suffix is retained in explicit order. Induction gives
`archiveQueue_tower_pair_iterated_cycle_lo` for any finite number of cycles.
Lean also proves that each cycle adds exactly two S leaves to the control.
All four new audits are `[propext, Quot.sound]`, with no `sorryAx` or
`Classical.choice`; the pinned local compile exited 0.

The focused Rust probe continued from the terminal return for `i=0..8`,
scanning 512 additional LO steps per index. It found 46 subsequent canonical
returns in total. Each observed return advances `q` to `Bq` and rebuilds the
entire canonical cell. Return times fit `4n^2 + (38+8i)n` for the observed
events (7, 6, 6, 5, 5, 5, 4, 4, 4 returns respectively); the polynomial is
empirical, and no Lean step-count theorem yet proves it. Maximum sampled state
size was 48,549 leaves. This establishes a repeatable unbounded family of
finite LO paths with growing control and retained history, not a gate,
machine, or universality result.

The updated three-page B06 paper compiled twice in the pinned `.#paper`
environment with no TeX warnings and all pages were visually reviewed. Next
formalize the exact cycle-length recurrence, then analyze further dispatch
from the relayed payload family and test alternate reductions of retained
zero history. No Frontier15.

## Previous checkpoint — B06 zero-boundary eight-step continuation

## End-of-day checkpoint — all-index tower-pair terminal return

Extended the B06 selected-path result to an arbitrary-index terminal return
path. `archiveQueue_tower_pair_terminal_return_lo` composes a seven-step
dispatch/exposure prefix, `i` positive layers of eight steps each, and the
three-step zero-cell re-arm. It retains the exact generated history, earlier
dispatch records, and arbitrary caller suffix. Supporting Lean lemmas prove
the positive-layer countdown and history order. All five new theorem audits
are `[propext, Quot.sound]`; the updated module compiled locally in the pinned
Lean 4.33.1 environment. The independent Rust probe checked the complete
endpoint, exact first-return delay `8i+10`, rebuilt cell and control, for
`i=0..32` at outer B-depth 2 and depths 3--4 for `i<=8` (51 cases; maximum
sampled state 43,257 leaves).

This is a deterministic queue orbit with retained garbage, not a contrasting
zero/nonzero branch, machine, or universality result. The paper and dossier
record the theorem and scope. Next derive a repeatable increment/drain orbit
from the returned cell and generic B-cell countdown, or identify the exact
obstacle; then test whether the orbit provides a usable native control
primitive. No Frontier15. Local Rust and Lean checks passed; manuscript build
and rendered-page review remain pending, so this checkpoint does not claim
the paper PDF was rebuilt.

## Current B06 checkpoint — zero-boundary continuation, suffix law

The local Lean theorem `terminalZeroMacro_boundary_lo` proves that the
zero-level terminal macro takes exactly six strict-LO contractions to the
zero-iterator residual, with its three history terms and caller suffix
retained. `terminalZeroMacro_eight_step_lo` composes that boundary with the
next two positive-iterator contractions into one exact eight-step result.
Its arity theorem gives `suffix.length + 8`; the active macro core
has `suffix.length + 4`. Both are syntactic spine signatures, not a decoder.
The boundary theorem audit is `[propext, Quot.sound]`, with no `sorryAx` or
`Classical.choice`; it compiled in the pinned local Lean environment in the
preceding checkpoint.

Lean additionally proves `terminalZeroMacro_boundary_positive_iterator_lo`:
the first positive-tower call in that residual takes two further LO steps to
`(a tail) ((T_0 a) tail)`, retaining the right-hand active argument, history,
and arbitrary caller suffix. Its axiom audit is `[propext, Quot.sound]`, with
no `sorryAx` or `Classical.choice`; local pinned compilation passed.

The isolated pinned `.#search` Rust probe (flag `--zero-boundary-only`)
asserts both the six-step boundary and this two-step continuation, then traces
four cases for 128 more strict-LO contractions. For inert `x`, the same exact
128 leaf-growth deltas occur with an empty suffix, one inert suffix argument,
and the retained three-term history suffix. Their redex paths are related
exactly by prefixing `L` once per extra suffix argument. In all four traces
there is no exact state repeat, normal form, or active-macro prefix at levels
0--32. The S-headed payload case has a different spine/delta profile, so the
inert-payload pattern is conditional evidence, not a general recurrence.
For the baseline history suffix, spine arity reaches 14 and leaves grow
267→1,062; across the 128 deltas no period at most 32 fits. None of this proves
divergence, global non-reentry, or a computation gate. Next derive a structural
recurrence for the inert-payload orbit and test a changing S-headed payload;
formalize a step family only if the control arguments and history update can
be stated exactly. No Frontier15.

A focused web check found no third independent intrinsic-S construction or
public challenge adjudication. The latest Forage409 and cstrawberry material
continues to distinguish controlled selected-path claims from the intrinsic
fixed-LO target; record details in `LITERATURE_WATCH_2026-12-03.md`.

## Supporting checkpoint — positive macro LO address law

Formalized `terminalPositiveMacro_step_lo`. With `B=S S`, `T_0=SBB`,
`T_(n+1)=B T_n`, `a=B x`, and
`C_k=T_k a (T_1 a)`, define the core
`S C_k (x C_k) (T_0 a C_k) (x (T_1 a) C_k)` and history block
`[T_0 a C_k, x C_k (T_0 a C_k), x (T_1 a) C_k]`. Lean proves uniformly
for every `k≥0`, arbitrary `x`, and finite suffix `σ` that the core at level
`k+1` takes exactly eight selected leftmost-outermost contractions to the
level-`k` core with the new history block prepended to `σ`. The proof splits
as one outer S contraction, four cell-expansion contractions, two tower
iterator contractions, and one S contraction of `B x`.

The pinned Lean compilation passed and `#print axioms` reports
`[propext, Quot.sound]`, with no `sorryAx` or `Classical.choice`. The targeted
Rust regression independently passes its 40 cases and observed suffix-length
address law; it also asserts the exact state after the first five contractions
for a representative level-1 input. The updated two-page B06 note compiled
twice in pinned `.#paper` without overfull, underfull, or undefined-reference
warnings and its theorem page was visually reviewed. This proves a positive
counter-like macro with retained garbage, not a zero test, conditional branch,
closed machine, or universality. Next derive and formalize the zero-boundary
rule, then test repeatability of the positive-to-zero loop. The exact Lean
audit is in ignored `.workspace/b06-lean-full-positive.log`. No Frontier15.

Strengthened the prior positive terminal macro probe with exact selected
redex-address assertions. The 40 tested transitions still match their target
terms across remaining levels 1–5, two payloads with `a=B x`, and four suffix
lists. Their eight redex addresses obey one precise suffix law: appending a
suffix of length `m` prefixes each address of the empty-suffix trace by `m`
left turns. The base trace is `[L, LLLL, LLL, LLLL, LLL, LLLLL, LLLL,
LLLLL]`. The Rust regression now checks this formula case by case rather than
merely printing observed addresses. The earlier address variation was exactly
the suffix-depth shift, not a payload-dependent trace change. This evidence
motivated the Lean factorization proved in the newer state entry above.
Pinned local `.#search` release execution and targeted `rustfmt --check`
passed. No Lean result was yet recorded at this historical checkpoint.

# State — 2026-12-04 UTC — parameter-indexed snapshot schema; temporal recurrence open

Built a targeted canonical-snapshot probe after the prior `8i+10` extension.
The naive invariant “same state after abstracting only control/cell terms”
fails at `i=1`. A richer canonicalization that also tracks adjacent tower
levels shows a stable spine shape for parameter-indexed snapshots `i=2..8`:
seven fixed arguments, then a middle segment, then six fixed arguments.
Comparing samples at parameter `i` and `i+1` adds three terms to that middle
segment without changing the prefix or suffix. The asserted parameter delta is
`C_i=T_i a (T_1 a)`, `z_i=T_0 a C_i`, `w_i=x C_i z_i`,
`v_i=x (T_1 a) C_i`; it passes for `i=2..8`. Each snapshot is computed from a
separately seeded initial term at tower level `i`, then sampled after `6+8i`
contractions. The parameter difference is not a runtime transition. Exact
formula, canonicalization and reproduction command are in
`B06_ARCHIVE_DISPATCH.md` and the targeted Rust example. Existing full
terminal return checks through `i=32` remain unchanged.

The exact named seven-prefix/record-list/six-suffix schema and its parameter-growth
and spine-argument lemmas are now formalized in `B06ArchiveDispatch.lean` and
pass pinned local Lean compilation. The four new theorem audits use only
`propext` and `Quot.sound`; none uses `sorryAx` or `Classical.choice`. This is
still only a Lean formalization of candidate snapshot syntax, not a reduction
theorem. The Rust test also confirms that adjacent parameter snapshots are not
related by eight LO steps; they come from different seeds. With seed level 2
held fixed and elapsed stages sampled 0--8, spine arities are
`[5,10,13,15,18,21,24,27,32]`. Seeds 1--5 show nearby but nonuniform profiles,
so the earlier three-term parameter delta is not yet a temporal invariant.

Next build a two-parameter raw trace family (fixed initial seed, variable
elapsed stage) and derive its actual within-run LO recurrence. The targeted
Rust probe has checked the bounded seed/time matrix for seed levels 1--5 and
elapsed stages 0--8; no uniform temporal history formula is established yet.
Only after deriving that formula should the Lean LO induction and
arbitrary-suffix proof be attempted. No Frontier15.

Pinned local checks passed: the targeted `--terminal-stage-only` Rust probe
reproduced exact parameter-snapshot schema equality and bounded shape checks
for parameters 2--8, confirmed the inert-marker transition failure, and
sampled fixed-seed runtime profiles;
the B06 Lean module compiled with the new schema lemmas. Two pre-existing Rust
warnings remain in `search/src/symbolic.rs`, and Lean reports an existing
unused-variable linter warning in `B06ArchiveDispatch.lean`.

# State — 2026-12-04 UTC — B06 terminal trace extended through index 32

Extended the bounded Rust terminal-cell probe from `i≤8` to `i≤32` for
`q₀=S T_i T_1`, outer control `B²q₀`, and cell `q₀ A Y`. All 33 cases return
at `8i+10` selected LO steps, with exact assertions for `q'=Bq` and the
rebuilt cell; the largest state is 43,257 leaves. The earlier depth matrix
also checks outer controls `B³q₀` and `B⁴q₀` for `i≤8`, for 51 passing cases
total below the 250,000-leaf cap. Rust now asserts the exact 10-step and
18-step selected-address traces for `i=0,1`; both use only left-spine
addresses. Pinned `rustfmt --check` and the full local Rust example passed.

This strengthens a finite trace pattern only; there is still no Lean proof of
the terminal increment or of the eight-step per-level recurrence. The focused
online recheck found no new independently verified construction or challenge
adjudication; the two public fixed-controller claims remain unaudited in full.
A00's source HEAD pins are unchanged, and A01 remains proved at all indices in
`A01Selector.lean`. Next express the internal terminal states as a parameterized
family and attempt a Lean one-layer recurrence; if the states do not close,
record the exact missing invariant and choose the next B06 experiment. No
Frontier15.

# State — 2026-12-04 UTC — exact re-entry trees and bounded q/cell growth

Strengthened the B06 Rust re-entry scan with exact tree assertions. For
`q_i = S T_i T_1`, the first parsed queue-dispatch return has control
`q' = B (B q_i)` and cell `X' A' Y'`, where `X'=B q'`, `A'=B X'`,
`Y'=T_1 X'`. Exact equality checks pass for every `i=0..8` and sampled
indices 16, 32, 40, 48, 56, and 64. The first-return delay is `8i+3` for all
`i=0..32` in the combined probes and at 40, 48, 56, 64. At later parsed
returns in sampled `i=0,1,8,16,32` traces, every q-changing return wraps
the prior q in one `B` and rebuilds the same exact cell tree; the Rust probe
asserts these identities. For `i=0,1,8,16`, q-changing return indices after
the initial return are 4, 9, 15, 22 in the 25-return window. At `i=32` the
trace reaches the 250,000-leaf cap after 23 returns, before the next expected
observation. This is a bounded selected-LO q/cell growth pattern; no
mathematical recurrence, zero test, instruction set, or universal simulation
is proved.

Added Lean theorem `archiveQueue_zero_cell_two_argument_control_endpoint_32_lo`,
composing the zero-cell 15-step handoff, its exact next contraction, and the
16-step two-stored-argument control specialization into one exact 32-step
path, uniformly in both stored control terms and the caller suffix. The pinned
Lean compile passed; the theorem audits to `[propext, Quot.sound]`. When
`c=T_i` and `d=T_1`, its endpoint is the exact input used by the Rust
first-return experiment. This formalizes the search starting point, not the
later re-entry or timing formula.

A targeted negative screen checked 15 controls `S T_i T_j` for `i=0..4`,
`j=2..4`: none returned to the parsed queue-dispatch grammar in 512 further
LO steps after the 32-step prefix; states ranged from 35,165 to 45,199 leaves
and stayed below the 250,000 cap. This does not exclude later returns or
other state grammars. The next task is to derive the internal macro explaining
the q-preserving cell changes and triangular q-update spacing, then formalize
the positive first-return theorem if the induction closes. No Frontier15.

# State — 2026-12-04 UTC — small-arity endpoint specializations and bounded re-entry scan

Specialized the exact arbitrary-control 16-step B06 endpoint theorem for
controls `S`, `S c`, and `S c d`:
`archiveQueue_bare_S_control_post_handoff_sixteen_lo`,
`archiveQueue_one_argument_S_control_post_handoff_sixteen_lo`, and
`archiveQueue_two_argument_S_control_post_handoff_sixteen_lo`. The pinned
Lean compile passed; explicit axiom audits for all three report
`[propext, Quot.sound]`, with no `Classical.choice` or `sorryAx`.

The pinned cached Rust release example completed successfully. The bounded
probe checks queue-dispatch-shaped re-entries for 81 controls `S T_i T_j`
with `0 <= i,j <= 8`; the initial hits were exactly the nine `j=1` cases,
whose first return times followed `8i+3` on that finite range. A focused
extension previously checked `i=9..32`; the final cached replay samples
`i=0,1,8,16,32` and follows up to 24 returns, with a 250,000-leaf cap. These
are selected-LO, grammar-dependent observations, not a verified recurrence,
counter semantics, or machine transition. Existing warnings in
`search/src/symbolic.rs` remain unrelated. The final local commands and limits
are recorded in `B06_ARCHIVE_DISPATCH.md`.

Next: compare exact re-entry trees, verify the candidate control/cell formulas
across the sampled family, and formalize a first-return lemma only if those
identities hold. No Frontier15 enumeration; universality remains open.

# State — 2026-12-04 UTC — exact endpoint split replayed across 781 controls

Extended the cached B06 Rust probe to reconstruct the exact arbitrary-control
15-step endpoint spine, identify its first LO redex, and assert the exact
contractum with all remaining spine arguments retained. The replay passed for
781 controls of the form `S` with 0--4 stored spine arguments, each drawn from
`{S, B, T0, T1, v}`. Maximum term size was 2,352 leaves under the 250,000
cap; targeted `rustfmt --check` passed. Redex addresses agree within each
arity class; the first split from `q=S` is at the 16th step for every
positive arity, at depth `13 + arity`. This is bounded empirical evidence,
not a recurrence or machine decoder. Next instantiate the exact Lean endpoint
theorem for arities 0, 1, and 2, then determine whether any returned residual
re-enters a usable dispatcher shape. No Frontier15.

# State — 2026-12-04 UTC — exact S-spine application transition proved

Added `archiveQueue_s_spine_lo_step_explicit` and
`archiveQueue_s_control_application_exact_lo`. Given an S-headed control and
an explicit decomposition of its stored plus incoming spine arguments into
the first three arguments and a retained suffix, Lean proves the exact next
LO reduct. Both axiom audits are `[propext, Quot.sound]`; neither uses
`Classical.choice` or `sorryAx`. This sharpens the prior existential
decomposition and supplies an exact parametric transition rule, but it does
not establish a repeated dispatcher macro. The pinned Nix Lean module compile
passed.

Composed the explicit rule with the B06 prefix in
`archiveQueue_control_post_handoff_fifteen_exact_next_lo`. For any S-headed
control, when its stored arguments plus generated incoming arguments are
given as an explicit first-three-arguments/rest split, Lean proves the exact
16-step path and residual. Its audit is `[propext, Quot.sound]`, without
`Classical.choice` or `sorryAx`; pinned Nix compilation passed. The separate
zero/one/two stored-argument application cases also audit to
`[propext, Quot.sound]`, but have not yet been instantiated into this B06
endpoint. Next derive those three exact endpoint residuals and inspect
whether any class recurs. No Frontier15.

# State — 2026-12-04 UTC — arbitrary-control S-spine continuation proved

Added `archiveQueue_control_post_handoff_fifteen_next_spine_lo`. For every
control `q` whose left-spine head is `S`, it connects the arbitrary-control
15-step endpoint to the generic strict-LO spine rule and proves the next
contraction in 16 total steps, retaining the generated history and caller
suffix. The selected redex arguments remain existential and depend on
`spineArgs q`; this does not give a uniform transition or universality.

Pinned Nix Lean compilation of `B06ArchiveDispatch.lean` succeeded. The new
theorem's `#print axioms` audit reports `[propext, Classical.choice,
Quot.sound]`; there is no `sorryAx`. `git diff --check` passed. The sandbox
could not connect to the Lix socket; the pinned check succeeded outside the
sandbox without service changes.

Next derive a repeatable transition under explicit control-shape hypotheses
and determine whether the existential spine redex yields a useful macro. No
Frontier15 enumeration.

# State — 2026-12-04 UTC — B06 arbitrary-control 15-step endpoint proved

Extended the universally quantified post-handoff LO prefix from six to
fifteen contractions for arbitrary control `q` and arbitrary retained
suffix. New checkpoints at 5, 6, 7, 10, and 15 steps are explicit Lean
theorems; all five audit to `[propext, Quot.sound]`, with no `sorryAx`. The
15-step endpoint is headed by `q (B A) Y`, followed by `v2` and
`(q (B A) Y) v2`, then the intermediate history and original suffix. For
`q=B` this specializes to the previously verified `B (B A) Y` split. The
theorem now upgrades the bounded common-address observations to a fully
quantified exact selected-path prefix, while still proving no machine
transition, fixed readout, or universality.

Pinned Nix Lean compilation of `B06ArchiveDispatch.lean` passed. The PDF and
Rust source were not changed in this checkpoint. A fresh public-source check
found no new independent intrinsic-S construction; the Forage409 v2 claims
remain controller-based and unaudited here, and the official challenge page
still accepts submissions.

Next characterize the next LO contraction from the q-headed endpoint using
`spineArgs q`, and seek a repeatable transition under explicit control-shape
hypotheses. Do not infer a machine or observer from the 15-step prefix. No
Frontier15 enumeration.

# State — 2026-12-04 UTC — B06 control dependence isolated at step six

Generalized the post-handoff prefix from fixed `q=B` to arbitrary `q` and
suffix through six strict-LO contractions. Lean proves
`archiveQueue_control_post_handoff_five_lo` and
`archiveQueue_control_post_handoff_six_lo`; both explicit axiom audits report
`[propext, Quot.sound]`, with no `sorryAx`. The sixth-step residual exposes
`q` explicitly as `S u (q u) v1` with all history and caller suffix retained.
This explains why the subsequent fixed-`B` reduction formulas cannot be
generalized by merely replacing the name `B` with a variable. The separate
15-step fixed-`B` endpoint theorem remains verified. Pinned local Lean
compilation of `B06ArchiveDispatch.lean` succeeded; the previous targeted Rust
replay and LaTeX build remain valid for their sources, which this change did
not alter.

Next derive the q-sensitive continuation from this residual and test its
selected LO address for meaningful control classes; formulate a parametric
continuation only under explicit hypotheses on `q`. Do not infer a finite-state
dispatcher, decoded transition, or universality from shared addresses in a
bounded suite. No Frontier15 enumeration.

# State — 2026-12-04 UTC — B06 fixed q=B post-handoff trace formalized

Formalized the fixed `q=B` path through the observed split. The new theorem
`archiveQueue_B_control_post_handoff_fifteen_lo` proves 15 strict-LO steps
from the post-handoff term, for arbitrary trailing suffix, to the exact
`B (B A) Y` redex with all generated history and suffix arguments retained.
Pinned Nix Lean compilation of `A01Selector.lean` and
`B06ArchiveDispatch.lean` succeeded. The explicit axiom audit reports
`[propext, Quot.sound]` for this theorem (no `sorryAx`); do not describe it as
axiom-free. The pinned `.#search` release replay for
`b06_archive_dispatch` also exited successfully, including the per-step
component trace added to the Rust probe; only the existing warnings in
`search/src/symbolic.rs` appeared. The first sandbox Nix attempt could not
reach the Lix socket; the outside-sandbox retry succeeded without service
changes.

This closes the fixed `q=B` formalization target but is not the arbitrary-`q`
macro, a decoded transition, or a universality result. Next derive the first
divergent global address from the arbitrary-control residual (or formalize a
uniform prefix up to its first control-dependent contraction), then resume the
arbitrary-`q` post-handoff work. No Frontier15 enumeration.

# State — 2026-12-04 UTC — B06 q=B split ancestry traced

The B06 Rust probe now runs a parallel leaf-origin tree for the fixed `q=B`
case. At each of the 32 contractions from the initial dispatcher term (16 to
the shared handoff, then 16 more), it checks that tagged and ordinary LO
addresses match and that erasing the tags gives the exact ordinary reduct.
At additional step 16 (address `L^14`) the selected redex is exactly
`B (B A) Y`, with `A=B X`, `Y=T_1 X`, and argument sizes `(1,8,11)`.
Its 21 leaves have 19 distinct input origins: 18 leaves from nine initial
occurrences of `q=B`, plus the `Y` constructor leaf at `LLRRLRLL`. The
occurrence at `LLRLRRR` is duplicated, repeating its two source leaves
`LLRLRRRL` and `LLRLRRRR`; hence 20 of the selected leaf occurrences descend
from `q` subterms. The regression asserts the exact redex, nine contributing
`q` occurrences, both repeated paths, and the sole non-`q` origin. This is
finite selected-path provenance evidence, not a Lean theorem or a general
machine transition.

`rustfmt --check` and the pinned `.#search` release replay pass using the
existing `.workspace/b06-rust-target`. The first Nix call failed at the
sandbox Lix socket; the outside-sandbox retry succeeded without service
changes. Only existing warnings in `search/src/symbolic.rs` appeared. A
focused literature recheck found no new independently verified intrinsic-S
construction; see the appended watch entry.

Next: formalize the fixed `q=B` 32-step segment and the exact redex identity
in Lean; then resume the arbitrary-`q` post-handoff macro. Do not treat the
finite path or ancestry tags as an observer or a universality result.

# State — 2026-12-04 UTC — B06 q=B exact split redex and ancestry certificate

The Rust trace, evidence, and refreshed note are in checkpoint `8de9a8d` on
`research/frontier14-proof-resume`.

Extended the cached Rust probe with a parallel input-leaf ancestry tree for
the fixed `q=B` dispatcher. At all 32 steps, tagged and ordinary strict-LO
redex addresses agree and tag erasure gives the exact ordinary term. At
additional step 16 the selected redex at `L^14` is exactly `B (B A) Y`, with
`A=B X`, `Y=T_1 X`, and redex-argument sizes `(1,8,11)`. The whole state has
spine arity 17: after the selected redex's first arguments `S, B A, Y`, the
14 retained arguments have leaf sizes
`[30,53,38,32,57,40,34,61,42,31,55,37,5,1]`.

The redex has 21 leaf occurrences with 19 unique input addresses. Nine
distinct initial `q=B` subterms account for 18 unique `q` leaves; one subterm
at `LLRLRRR` is copied, repeating leaves `LLRLRRRL` and `LLRLRRRR`. The sole
non-`q` source is `S@LLRRLRLL`, in the `Y` constructor. Membership counts are
20 under `q`, 10 under `X`, 8 under `A`, and 11 under `Y`, counting repeated
leaves. Rust assertions lock the exact redex, suffix arity and sizes, all
source counts, duplicated origin paths, and the unique non-`q` source. This is
a finite strict-LO trace certificate in the Rust model, not a Lean theorem,
uniform transition, or observer.

Pinned `.#search` release replay and targeted formatting passed with the shared
cache; warnings are pre-existing in `search/src/symbolic.rs`. Nix again needed
the outside-sandbox retry to reach Lix. The literature recheck found no new
independently replayed intrinsic-S result; see `LITERATURE_WATCH_2026-12-03.md`.

Next: formalize the exact fixed `q=B` 32-step LO segment and `B (B A) Y`
redex identity in Lean, using the extracted spine and retained-argument list;
then return to the arbitrary-`q` 15-step macro. Do not infer a term-level
observer or universality from this chosen path.

# State — 2026-12-04 UTC — B06 split redex structurally localized

The source, replay evidence, and refreshed manuscript are in checkpoint
`4f1f122` on `research/frontier14-proof-resume`.

Extended the cached `zero_cell_control_tree_probe` with exact-subtree labels
for the first divergent redex in the `q=S` baseline and `q=B` case. The
`q=B` selected redex at `L^14` has argument leaf counts `(1,8,11)` and is not
the original `B E R` call. It contains 10 exact occurrences of the input
control subterm, one occurrence each of input components `A` and `Y`, and no
occurrences of `E` or `R`; the readable component-labeled shape is
`((q (q A)) Y)`. For `q=S`, the baseline selected redex has 44 exact `q`
subterm occurrences, two each of `A` and `Y`, and no `E` or `R`. Counts can
overlap and identify syntactic matches only: they do not trace ancestry through
duplication or prove that a component caused the selected redex. This narrows
the target from the original control call to the control/payload side of the
residual. The pinned `.#search` Rust release replay and targeted `rustfmt`
passed using `.workspace/b06-rust-target`; only existing warnings in
`search/src/symbolic.rs` appeared. The first sandbox Nix call could not reach
the Lix socket; the authorized outside-sandbox retry succeeded without
touching services. The updated two-page LaTeX note built in the pinned
`.#paper` shell; `pdfinfo` confirms letter-size pages, the log has no layout
warnings, and page 2 was visually inspected. The refreshed PDF is tracked.

Next: add occurrence-sensitive leaf ancestry through S-reduction and explain
which duplicated input leaves make up the `q=B` split redex. Only after that
bounded witness is stable, consider a Lean theorem for its exact finite trace;
the arbitrary-`q` 15-step residual remains unproved. No computation,
readout, machine closure, or universality follows.

# State — 2026-12-04 UTC — B06 control-tree address split localized

Continued B06 from `research/frontier14-proof-resume` at the pushed
`913a8e2` checkpoint. A new bounded Rust probe tests every ordered binary
application tree with 1--4 terminal grammar atoms from `{S,B,T_0,T_1,v}` as
control `q` (5, 25, 250, and 3,125 cases; 3,405 total); `v` is an inert
open-term marker, and the closed pure-S subfamily is included. Starting after
the existing formal 16-step zero-cell prefix, all cases share the first 15
strict-LO redex addresses with `q=S`; each grammar-size class has a minimum
common prefix of 15. The first observed divergence is `q=B` at additional step 16: baseline
address `L^13`, versus `L^14`. At that split the selected redex arguments
have leaf counts `(1,8,11)`; structural comparison shows it is not the
original `B E R` call. The general local S-spine lemma therefore does not yet
explain how the global trace reaches this redex. The largest sampled reduct
has 2,299 actual syntax leaves, below the per-state 250,000 cap. This is
bounded strategy metadata for a fixed dispatcher and control grammar, not a
term-level observable or arbitrary-control theorem.

Lean proves the general `archiveQueue_s_spine_lo_step` and
`archiveQueue_control_call_s_spine_step`: whenever `q` has S-headed spine
and at least one stored argument, the local call `q E R` has an LO contraction
on that spine. Both audit to `[propext, Classical.choice, Quot.sound]`, with
no `sorryAx` or `trustCompiler`. This locates the redex only inside `q E R`;
it does not prove that the enclosing residual selects that call. The concrete
`archiveQueue_B_control_call_root_lo` audit is empty; the under-applied S
arity facts audit to `[propext]`. The modified `A01Selector.lean` and
`B06ArchiveDispatch.lean` compile in the pinned local Nix/Lean environment.
The Rust example is formatted and its release regression passes using
`.workspace/b06-rust-target`; only pre-existing warnings in
`search/src/symbolic.rs` appeared. The sandbox could not reach the Lix socket;
the same pinned Nix commands succeeded through the permitted outside-sandbox
retry without changing services.

A focused literature recheck found no new intrinsic/no-controller result.
Forage409's current public v2 claims remain controller-selected; the
cstrawberry overview has expanded its account to report 1,239 formal modules
and event/halting correspondence, still under a fixed root-restarted
controller. Neither is independently replayed at a fresh source pin here.
Details are in `LITERATURE_WATCH_2026-12-03.md`.

Next: connect the local spine theorem to the actual residual by formalizing
the common post-handoff 15-step LO macro with arbitrary `q` and suffix, then
derive the global redex address at its endpoint. The bounded address pattern
and local Lean lemmas still do not prove that global path. No closed machine,
readout, arbitrary-reduction safety, or universality claim follows. Do not
start Frontier15.

# Historical state — 2026-12-03 UTC — B06 shared post-handoff redex prefix found

The pre-checkpoint remote ref was read-only checked with `git ls-remote` at
`51aac34007dcf0cc5f14fcef156d3d986a50cd57`. `git fetch` could not update the
linked-worktree `FETCH_HEAD` because `.git` is mounted read-only. The B06
follow-on result below records the current research status.

After the 15-step zero-cell control handoff, Lean now proves the next exact
strict-LO contraction. It reduces `B X (B A)` inside the leading continuation
to `S (B A) (X (B A))`, while carrying the rest of the frame, the `q E R`
control call, history, and arbitrary suffix unchanged. The theorem
`archiveQueue_zero_cell_control_handoff_next_lo` audits to
`[propext, Quot.sound]`; a failed initial attempt used a malformed `LOStep`
constructor application and was corrected. No `sorryAx` appears in the final
Lean output. The documented pinned Lean source-prefix check compiled the full
`A01Selector.lean` and `B06ArchiveDispatch.lean` modules.

The pinned Rust example exactly matches both the 15-step handoff and this
16th-step residual for six controls (`S`, `B`, `B T_0`, `B T_1`, a variable,
and `S S S S`), with a reducible two-term suffix. The release example passes using
the existing ignored `.workspace/b06-rust-target` cache; the repository's
`search/target` link is broken, so verification explicitly set
`CARGO_TARGET_DIR`. Unrelated warnings remain in `search/src/symbolic.rs`.
The separate `q=B T_0` 16-step trace grows from 261 to 664 leaves and remains
bounded evidence only. The one-page LaTeX note was rebuilt and visually
inspected after the theorem addition; the pinned `.#paper` build produced one
page with no layout warnings.

Next: determine whether further contractions turn the preserved `q E R` call
into a finite zero/readout signal or merely continue the archive expansion;
formalize only an exact reusable continuation if found. Test call/reset with
history after that analysis. No decoder, closed machine, or universality
result follows. Do not start Frontier15. The preceding theorem checkpoint
`51aac34` was pushed with matching remote SHA; use the latest Git commit for
the durable status of this continuation probe.

The probe has now been extended to 13 controls: `S`, `B`, `B T_0`, `B T_1`,
a variable, `S S S S`, `T_0`, `T_2`, `T_3`, `S S B S`, `S B S B`,
`S B B T_1`, and `B (B T_2)`. Every trace continues 16 steps after the proved
handoff; their first 15 redex addresses are all
`L^8,L^9,L^8,L^10,L^9,L^10,L^9,L^12,L^11,L^12,L^11,L^13,L^12,L^13,L^12`,
and each 16th address differs from the reference control. Maximum size is
1,292 leaves under the 250,000-leaf cap. This is empirical address agreement,
not equality of residuals, arbitrary-control uniformity, or a readout. The
six-control probe is in pushed checkpoint `21b1e1b`; the current source extends
it to 13 controls. Next, challenge arbitrary-control uniformity with additional
structured controls, then attempt an exact Lean macro and inspect the first
divergent residual.

## B06 follow-on — bounded root-spine arity fingerprint — 2026-12-03

Extended the cached Rust probe to compare 781 controls `q=S x_1 ... x_k`
with `k=0..4` and each argument chosen from `{S,B,T_0,T_1,v}` (1, 5, 25,
125, 625 by arity). Starting after the already formalized 16-step zero-cell
prefix, each arity class has a common 16-address strict-LO trace. Compared
with `q=S`, the classes share the first 15 redex addresses; their 16th redex
depths are `13+k`, from 13 through 17. Largest sampled term: 2,352 leaves,
below the 250,000 cap. The
mixed 18-control suite still shares only the first 15 addresses. The Rust
example was formatted with pinned `.#search` and rerun successfully using
`.workspace/b06-rust-target`; unrelated warnings in `search/src/symbolic.rs`
remain. The updated two-page B06 note compiled twice in pinned `.#paper`, its
tracked PDF was replaced, and page two was visually inspected. A focused
public-source search surfaced no new intrinsic-S result
beyond the controlled constructions already in the literature watch.

Interpretation limit: this is a bounded redex-position fingerprint under one
fixed strategy. Address depth is not carried in the residual term, so this is
not yet a computation/readout. Next challenge non-`S`-rooted and deeper
controls, then formalize the common post-handoff macro and indexed redex
address in Lean. Preserve the distinction between term-level observables and
strategy metadata; no closed grammar or universality claim follows.

# State — 2026-12-03 UTC — B06 zero-branch two-frame relay checked

Proved the payload-zero handoff for a positive outer level when its seed is an
archive frame. `archiveActive_positive_zero_payload_unfold_lo` exposes the
seed applied to the zero tail, pending callback and outer history in seven LO
steps; `archiveActive_positive_zero_frame_handoff_lo` contracts that seed
frame and opens an active pair at the seed's level in eight total steps. The
handoff tail contains both the previous frame `F_q` and seed frame `F_r`.
`archiveActive_handoff_tail_relay_lo` proves that, for positive new level `r`,
two iterator steps and two native S contractions route the active pair back
to level `q` with payload `F_r`, retaining the duplicated tail and both
layers of iterator history. `archiveActive_positive_zero_two_frame_cycle_lo`
composes the handoff and return as one twelve-step theorem for all levels and
arbitrary suffixes. The new `archiveActive_zero_handoff_tail_relay_lo` handles
`r=0`: nine selected contractions return to `archiveActive q F_0` and retain
the copied tail, iterator tail, predecessor and event. Its composition,
`archiveActive_positive_zero_two_frame_zero_cycle_lo`, takes seventeen steps
for arbitrary levels and suffixes. These path theorems audit to
`[propext, Quot.sound]`, with no `sorryAx` or `trustCompiler` reported.

The Rust replay matched 64 frame handoffs (outer level 1--4, both frame
levels 0--3) and all 64 follow-ups: 16 zero-level nine-step relays and 48
positive-level four-step relays. A passive register marker remained exactly
once throughout. This is a two-frame selected-path transition, not a closed
machine. A further eight-step selected dispatch from `archiveActive q F_0`
for positive `q` reaches a zero-iterator residual with payload
`T_(q+1) F_0` and retains the predecessor. The core endpoint has five
left-spine arguments while every `archiveFrame n` has two, so Lean proves it
cannot immediately re-enter the same frame family (`[propext]`). Rust matches
levels 1--9 with the marker retained once. This blocks only the present frame
decoder, not all possible configuration grammars. The outer-zero payload
boundary, broader repeated-state invariant, decoder soundness/reflection, and
arbitrary-reduction behavior remain open.

The generic ten-step endpoint shift sends `P` to `U=P (B P) (T_1 P)` and
retains three history terms. The nested shift theorem then sends `U` to `B P`,
retaining five more history terms. Lean composes them in
`archiveActive_positive_frame_two_endpoint_shifts_lo`: 20 selected LO steps,
arbitrary suffix, audit `[propext, Quot.sound]`. Rust matched this exact
composition for four frame levels, with the marker once. The payload `B P`
has a further generic four-step path:
`Z(BP) -> (R M) ((P R) M) E`, where `R` is its zero tail, `M=T_0(BP)R`,
and `E=(BP)(T_1(BP))R`. Lean proves
`archiveActive_zero_endpoint_BP_four_lo` for every payload and suffix, with
the same axiom set. Rust matched the exact 24-step composite for four levels.
A bounded 128-step continuation at level zero increased leaves from 1,876 to
9,518 and left-spine arity from 16 to 66, keeping the passive marker once.
Every selected redex was on the left spine (maximum address depth 61); a
structural equality check found no repeated whole term among the 129 sampled
states, and the 250,000-leaf cap was not reached. Redex-argument leaf-count
triples at offsets 8--11 are `(1,7,13), (13,20,26), (5,7,26), (2,2,26)`;
at offsets 36--39 they are `(1,7,13), (13,20,28), (5,7,28), (2,2,28)`.
This numerical resemblance does not establish the same tree-level macro or a
recurrence. The result remains one bounded selected path, not a machine
closure or universality result.

The repeated-spine analysis also produced a general six-step queue-cell
interface. Lean theorem `archiveQueue_cell_dispatch_prefix_lo` proves, for
arbitrary `q`, cell `c`, and suffix `σ`, that `S S X Y c σ` reduces in six
selected LO contractions to `c Z (q c Z) (X Y c) σ`, where `X=B q`,
`Y=T_1 X`, and `Z=T_0 X c`. Its axiom audit is `[propext, Quot.sound]`.
The suffix is preserved verbatim and `c` becomes the head of the residual;
this is a dispatch interface, not a closed queue-machine transition.

The interface now has Lean-checked `S` and `B` cases. For `c=S`, one further
LO contraction yields `Z V ((q S Z) V)`; for `c=B`, two further contractions
yield `W V ((Z W) V)`, where `W=(q B) Z` and `Z,V` are the corresponding
cell-dependent terms. Both transition theorems allow arbitrary `q` and
suffix and audit to `[propext, Quot.sound]`. This is a formal two-symbol
dispatch primitive; no finite output decoder or closed machine follows.

Rust exactly replayed the six-step formula for an inert variable and the
closed pure-S cells `S`, `B`, `T_0`, `T_1`, and `archiveFrame 0`. Starting
from the level-zero repeated-spine state, their 64-step traces have distinct
redex paths and spine profiles. This suggests symbol-sensitive dispatch but
does not yet give a finite transition table. For payload levels 0--3, the
128-step host orbits share the same seven exact repeated-redex offset groups,
while their complete redex-size traces differ. No closed grammar or universal
simulation follows.

A bounded closure probe starts from the 16 dispatcher inputs
`D(q,c)=S S (B q) (T_1(B q)) c` with `q,c` in `{S,B,T_0,T_1}`. After the
six-step generic prefix it checks each of the next 64 strict-LO states for
the same dispatcher spine with arbitrary `q`, arbitrary cell, and arbitrary
trailing suffix, using an exact structural parser for the `D` prefix. None
re-enters that grammar (0/16). This rules out closure of this particular
dispatcher spine along the sampled paths; it does not test other
configuration grammars, readouts, or non-LO reductions. The reproducible
probe is `bounded_dispatch_closure_probe` in
`search/examples/b06_archive_dispatch.rs`; pinned `.#search` release build
and execution passed, including positive recognizer controls with arbitrary
suffixes, as did file-scoped `rustfmt --check`.

The data-derived family led to a counter transition that does close. For
`X=B q`, `Y=T_1 X`, `A=B X`, and `C_j=T_j A Y`, Lean proves
`archiveQueue_tower_cell_decrement_lo`: for every `k`,
`S S X Y C_(k+1) σ` returns to `S S X Y C_k` and prepends three explicit
history terms before any arbitrary suffix. The proof composes the generic
six-step cell dispatch with the two-step tower iterator, and audits to
`[propext, Quot.sound]`. Induction in
`archiveQueue_tower_countdown_lo` composes this transition down to `C_0`,
retaining the full generated history and suffix. Rust exactly matched 54
single-step cases (`q` from six controls, `k=0..8`, a reducible three-term
suffix) and 45 successive counter transitions for `q=B T_n`, `n=0..8`, with
an additional two-term suffix. The traces take eight contractions per
transition and reach `C_0` after `n+1` transitions. In those nine cases,
`C_0` did not re-enter the dispatcher prefix within 64 further LO steps or
the 250,000-leaf cap. That endpoint is only bounded empirical separation;
no Lean zero-branch non-reentry theorem, complete machine, or universality
claim follows. The previous broken Rust target-cache symlink was left
untouched; verification used ignored `.workspace/b06-rust-target`.

A fresh literature search found no independent new construction beyond the
already tracked Forage409 v2 announcement. Its additional reported four-state
finite S-algebra interprets an 11-leaf polynomial as Rule 110 with zero native
reduction steps. This is useful for the finite-algebra comparison, but it is
not a reduction-level gate. The selected CTS simulation still relies on a
fixed selector. Logged in
`problems/wolfram-s-combinator/LITERATURE_WATCH_2026-12-03.md`.

Next: formalize the `C_0` exit/readout and prove whether it is separated from
the dispatcher grammar; then test whether this tower countdown can be called,
reset, or combined with a second counter while history is retained. Probe
alternate reductions of the generated history. The Rust probe compiles in
pinned `.#search`.
A source-pinned literature
audit of Aky-lab's public repository at `0debee81a7604a98968bd104beec38fafab16a5d`
confirmed that its stated theorem is fixed-root-reset-controller event
universality, not unrestricted S reduction. Its 38-phase CTS result reuses
cstrawberry's generic S protocol; Lemora has not independently replayed it.
No new unrestricted-S result or challenge adjudication was found. See
`problems/wolfram-s-combinator/LITERATURE_WATCH_2026-12-03.md`. Do not expand
the leaf frontier.

## Previous B06 checkpoint — positive payload countdown checked

Extended B06 with `archiveActive_positive_payload_decrement_lo` and
`archiveActive_zero_payload_decrement_lo`. For payloads
`P_(k,q)=T_k(S F_q) seed` with `k>0`, the selected LO dispatch rebuilds the
active pair with `P_(k-1,q)` and appends three history terms for positive outer
level, or four at outer level zero. The respective traces take six and eleven
contractions. Both theorems permit arbitrary finite suffixes and audit to
`[propext, Classical.choice, Quot.sound]`; no `sorryAx` or `trustCompiler` was
reported. Rust exactly matched 12 positive cases (`q=1..4`, `k=1..3`) and four
zero cases (`k=1..4`), preserving a passive register marker exactly once.

This is a selected-path countdown for positive payload indices. The `k=0`
boundary, a dispatch changing the fixed frame level, closure/readout across
repeated machine steps, and arbitrary-reduction safety remain open. No
universality claim follows. The updated B06 note and LaTeX source describe
this boundary. A fresh literature search reconfirmed the two existing public
fixed-controller claims and found no adjudication; the surfaced cstrawberry
overview adds no independent construction. Record is in
`problems/wolfram-s-combinator/LITERATURE_WATCH_2026-12-03.md`.

Next: analyze the zero payload boundary and test a state transition that
changes the frame level, while tracking the structural decoder, appended
history, and passive register. Probe arbitrary-reduction divergences. Do not
expand the leaf frontier.

## Previous B06 checkpoint — residual decoder and passive suffix

`B06NativeCopy.lean` and `B06ArchiveDispatch.lean` now kernel-check the
archived tower increment and its composition with the A02 zero/nonzero
selector. Both cases reach the same continuation marker with distinct
payloads; the zero residual carries an explicit suffix. Lean now proves the
positive and zero-callback residuals are syntactically disjoint by relative
spine arity (two versus three arguments over the same continuation), and
arbitrary finite argument suffixes survive the selected LO paths. If the
continuation is itself an archive frame, one additional native S contraction
opens a second active tower pair on either branch, retaining the recursive
argument and zero suffix. Lean checks the one-step relays; Rust matches 32
positive and four zero cases, with a distinct passive-register marker still
present once. The result does not show closure of a machine grammar,
protection under arbitrary reduction, or exclusion of spurious observations
after continuing beyond the relay. The updated LaTeX note builds as one page
without overfull boxes and was visually inspected.
See
`problems/wolfram-s-combinator/B06_ARCHIVE_DISPATCH.md` and the B06 ledger row.

Focused online monitoring found a detailed public comparison of recent
fixed-controller pure-S constructions. It sharpens the native data-copying
and controller-boundary audit, but adds no result for unrestricted intrinsic
S reduction. Claims and implications are logged in
`problems/wolfram-s-combinator/LITERATURE_WATCH_2026-12-03.md`.

Next: analyze the payload produced after the continuation relay and test
whether another dispatch preserves the structural decoder and passive-
register invariant. Probe arbitrary-reduction divergences and whether the zero
suffix can create spurious observations. Do not expand the leaf frontier.

# Historical State — 2026-12-03 UTC — B06 native tail-copy interface kernel-checked

The direct `W` search remains bounded inconclusive (details below), but the
next compiler-relevant primitive is now formalized. In
`B06NativeCopy.lean`, the exact live-cell-shaped instance
`S X (V X) tail -> X tail ((V X) tail)` is a one-step S contraction. Lean
proves the two tail-bearing outputs can then evolve independently, and proves
the exact leaf balance `leaves(output)+1 = leaves(input)+leaves(tail)`.
The generic `SSS tail -> (S tail) (S tail)` copy also admits arbitrary
independent futures. The path theorems audit to no axioms; the leaf arithmetic
uses `[propext, Quot.sound]`. Local pinned Lean 4.33.1 compilation exited 0.

This formalizes only the native contraction interface appearing in the
cstrawberry report. It does not verify their compiler, supply a decoder, or
prove a machine simulation. The next test is to find small `X,V` encodings
whose two copied-tail continuations implement one valid instruction while a
retained-history invariant excludes spurious reductions.

# Historical State — 2026-12-03 UTC — B06 duplicator search bounded; literature watch refreshed

The focused online check reconfirmed two active public pure-S universality
claims and found no public adjudication on the [official challenge page](https://www.combinatorprize.org/).
The November 26/28 Forage409 post claims fixed-controller and separate
two-pass CTS constructions. The November 28 cstrawberry response explicitly
distinguishes its fixed root-restarted selected-path theorem from its separate
unrestricted-reduction set-valued result, and notes that Forage409's two-pass
transducer is a stronger controller model than a single-head tree walker.
The response also gives a concrete comparison of data-bearing duplication in
native S contractions versus selected leaf openings. These are author
statements, not fresh Lemora verification. They sharpen the B06 audit target:
compare the exact native-S copy interface with controller-computed navigation
and read/write work. Source and recheck trigger are recorded in
`problems/wolfram-s-combinator/LITERATURE_WATCH_2026-12-03.md`.

B06's corrected local search enumerated all 6,918 closed pure-S terms through
10 leaves against `G f x ->LO* f x x`, with a 96-step and 100,000-leaf cap.
It found no witness: 4,566 normalized, 2,352 reached the step cap, and none
hit the leaf cap. This is bounded inconclusive for that exact direct-W route,
not a non-definability or universality result. Root contraction growth is
implemented using the exact leaf delta `|z|-1`. Full output and limits:
`problems/wolfram-s-combinator/dead-ends/B06-direct-W-search.md`.

Next: analyze the data-copying redex interface in the pinned cstrawberry
source/theorem audit, looking for a compiler-relevant intrinsic S primitive
that does not delegate computation to controller inspection. Do not merely
raise B06's enumeration/step caps. Local run used the pinned `.#search` Nix
shell after the sandbox could not reach the Nix daemon; no remote CI was used.

# Historical State — 2026-12-03 UTC — B05 Rule 110 route restricted; intrinsic campaign active

The active goal explicitly resumes the replacement universality portfolio.
B04 remains an unresolved scope candidate; no public acceptance, prize result,
or submission is claimed. Independent intrinsic research continues under B05.
No Frontier15 census or remote CI was run.

## B05 Rule 110 gate audit — 2026-12-03

At pinned Forage409 source commit
`fd31dfb0f018e41fef08f6d5ddef6344a10d29b1`, the reported 11-leaf Rule 110
polynomial computes the Boolean truth table in the four-state `D_NAND`
algebra. Its outputs retain spine-one normal forms, so the row update is a
quotient/algebra fold rather than an S-reduction. Local Rust replay of all
eight neighborhoods produced the expected d1/d2 states and Rule 110 outputs,
with zero leftmost-outermost contractions; output sizes were 17, 21, 23, 27,
19, 23, 25, 29 leaves for 000 through 111.

Lemora's standalone `B05SpineObstruction.lean` kernel-checks the general
invariant that S reduction preserves left-spine arity at least two, the
impossibility of reducing `G x y z` to the polynomial's `S w` shape, and the
fact that this particular `D_NAND` algebra has no d2 representative with
spine arity at least two. Axiom audits are `[propext, Classical.choice,
Quot.sound]` for the reduction obstruction and `[propext, Quot.sound]` for
the algebraic spine lemma; no `sorryAx` appears. The pinned external Lean
source's relevant theorem audits were also rerun locally. This rules out only
the exact polynomial/encoding, not a different dynamic encoding or the
universality conjecture. Full `Foundation.lean` compilation was not completed;
the standalone formalization is the verified artifact.

Evidence and reproduction are in `problems/wolfram-s-combinator/B05_RULE110_GATE.md`,
`B05SpineObstruction.lean`, and
`search/examples/b05_rule110_gate_probe.rs`. A one-page LaTeX note was built
twice in the pinned Nix paper shell, rendered, and visually inspected; source
is `paper/b05-rule110-spine.tex` (PDF retained under the ignored local `/tmp`
build directory). Any renewed Rule 110 attempt needs a structure-based,
multi-component decoder for spine-at-least-two configurations, then exact
native contractions for all eight neighborhoods and a uniform repeated row
update. Finite S-algebra values are reduction invariants, not dynamic state
values. Do not infer operational computation from an algebra fold.

# Historical State — 2026-12-03 UTC — B04 active-cursor theorem verified locally

Literature watch refreshed 2026-12-03: a focused search found no third
independent pure-S universality construction and no public challenge
adjudication beyond the Forage409 and cstrawberry candidates already logged.
The cstrawberry overview reiterates its fixed-controller scope and reports a
very large unmaterialized seed encoding; these are author claims, not Lemora
verification. Details and links: `problems/wolfram-s-combinator/LITERATURE_WATCH_2026-12-03.md`.
The B04 breakthrough scope checkpoint below remains awaiting owner review.

## Breakthrough scope checkpoint — 2026-12-03

Compared B04 with the competing Forage409 v2 cyclic-tag construction and
locally compiled its complete program-free CTS Lean module plus imports
from pinned commit `fd31dfb0f018e41fef08f6d5ddef6344a10d29b1`. The source's
`program_free_cts_halting_iff` theorem proves exact halting equivalence for
every CTS program/input along the iterates of one fixed selector, and
`pfSelect_step_sound` proves each selected transition is a native contextual
S contraction. Local Lean 4.33.1 compilation exited 0. Axiom audits:
`program_free_cts_halting_iff` `[propext, Quot.sound]`,
`cts_step_simulated_by_pfTrace` `[propext, Quot.sound]`, and
`pfSelect_step_sound` `[propext]`; the build log contains no `sorryAx`,
`trustCompiler`, or `Classical.choice`. Exact hashes, commands, theorem scope,
and interpretation limits are in
`problems/wolfram-s-combinator/FORAGE409_V2_LOCAL_REPLAY.md`.

This is a credible solution candidate for the sponsor's weaker selected-path
interpretation, but the selector scans the encoded program/queue, computes a
data-dependent write action, and chooses the redex address. The sponsor also
requires that auxiliary computation not itself supply universality; the same
source suite's trivial-rule separation result makes this a substantive scope
question. The forum's `L_i(X) -> S X (v_i X)` live-cell macro belongs to the
separate cstrawberry construction, not Forage409; the attribution is corrected
in the literature watch. Per the repository breakthrough checkpoint, campaign
work stops here for owner review. No committee acceptance, prize result, or
public submission is claimed.

## B04 carried-handler experiment and literature check — 2026-12-03

In the pinned `.#search` Nix shell, compiled and ran
`search/examples/b04_tagged_end_append_synthesis.rs`. Enumerated 394
`E r d` handlers (`d=T0/T1`, E through seven leaves) and 788 strict-LO
branch traces, capped at 64 steps/50,000 leaves. Zero reached the append
target; 748 stopped at head-normal forms, 40 reached the step cap, and none
hit the leaf cap. Exact cached result:
`B04_TAGGED_END_HANDLER_SCREEN.json`. This parks only that bounded handler
grammar and is not an impossibility result.

The exact source comparison and replay now appear in the scope checkpoint
above and `FORAGE409_V2_LOCAL_REPLAY.md`. The B04 `E r d` grammar does not test
that selector architecture.

## B04 finite active-cursor consumption — 2026-12-03

Current worktree `research/frontier14-proof-resume` is based on pushed checkpoint
`1fb7ea4`; the remote ref matched at resume.
The active package is now B04. Lean theorem
`b03_queue_word_advance_suffix_lo` proves that every finite word of A02 tags
T0/T1, represented by nested `Cell(tag,tail)=S tag tail` cells, advances under
strict LO to its terminal tail with the fixed step applied. The theorem holds
for arbitrary terminal tail and carried argument suffix. Each T0 cell adds two
retained terms; each T1 adds five, and later cell outputs precede earlier
archive terms. The one-cell and word theorem audits are
`[propext, Classical.choice, Quot.sound]`; the complete A01 module compiles
with no `sorryAx` or `trustCompiler` in the new theorem audits.

Pinned Rust exact-syntax checks cover all two-cell words: 00/01/10/11 reach
the terminal marker in 12/21/21/30 LO steps, retaining 4/7/7/10 suffix terms;
final sizes are 152/474/594/958 leaves. This is a formal active-cursor
consumption primitive, not an append operation or a CTS simulation. A bounded
search of 2,056 no-data terminal handlers through nine leaves found no append
target in both branches; 3,184 branch traces stopped at head-normal forms and
928 hit the 64-step cap, with no leaf caps. The one-argument follow-up and
literature-driven next step are recorded above. Evidence is in
`problems/wolfram-s-combinator/B04_ACTIVE_CURSOR.md` and
`paper/b04-active-cursor.tex`; the latter builds to two pages without TeX
warnings in the pinned paper shell.

## B03 bounded queue-step screen parked — 2026-12-03

Enumerated all 2,056 closed pure-S step trees of 1--9 leaves with the fixed
T0/T1 tags and queue-cell interface. At 64 LO steps/20,000 leaves, 1,842
reached the active tail for both tags with distinct nonempty suffixes. Of
11,221 emitted suffix contexts tested as new tags with 16 further steps/50,000
leaves, 101 reached the new tail, 9,370 exposed the old tag, and 1,750 were
inconclusive. No step candidate had every emitted context in both branches
reach the new tail. The minimal hit `((S S) S)` still replayed the old tag
after 2--6 steps despite no syntactic direct-replay shape. This only parks the
bounded direct appender adapter; alternate tags, decoders, step grammars, and
queue representations remain open. Exact result counts are cached in
`B03_STEP_SYNTHESIS.json`; do not rerun the same scan. B03 is parked while B04
tests active-cursor production.

## B03 relative-context queue replay — 2026-12-03

Current worktree is `research/frontier14-proof-resume`, based on remote
checkpoint `b2909b1`; it had the in-progress Lean and Rust replay edits before
this result was recorded. Tested all three positive-suffix relative
contexts as fresh queue-cell tags. Rust exact traces for old tags T0 and T1
show the first internal contraction exposes `oldTag step (oldTail step)` ahead
of the new-tail data. Lean theorem `b03_relative_queue_context_replays_old_head`
proves this for arbitrary old/new cell data, argument prefixes, and suffixes;
the full A01 module compiles, and the theorem audits to `[propext, Quot.sound]`
with no `sorryAx`. Therefore park the direct relative-context-as-next-tag
adapter: it replays the old head and is not a tail-independent CTS production.
This says nothing against alternate decoders, queue representations, or
universality. The matching Rust trace and focused pinned `rustfmt --check`
passed. The two-page LaTeX note built in the pinned paper shell without
layout warnings; generated files are in `/tmp/lemora-b03-paper`. Crate-wide
formatting still reports unrelated existing diffs. Next: synthesize a
distinct selector/tag representation under the actual queue-cell contract,
then resume a CTS cycle only if one passes. No Frontier15 enumeration or
remote CI.

## B03 tower-tag queue advance — 2026-12-03

The A02 tower tags now have a uniform queue-cell adapter theorem. With
`Cell(tag,tail) = S tag tail`, `T0=A`, `T1=(S S)A`, and
`step = S(S T0)`, the zero tag reaches active `tail step` after 6 strict-LO
steps; the positive tag reaches the same active tail form after 15 steps and
retains three additional terms in the ordered argument suffix. A generic
theorem proves the next cell contraction under any such suffix.

Lean declarations `b03_queue_cell_step_suffix_lo`,
`b03_zero_tower_queue_advance_suffix_lo`, and
`b03_positive_tower_queue_advance_suffix_lo` in `A01Selector.lean` passed the
pinned Lean 4.33.1 check through the existing Mathlib Lake environment. Their
`#print axioms` outputs are `[propext, Quot.sound]`,
`[propext, Quot.sound]`, and `[propext, Classical.choice, Quot.sound]`.
The standalone Rust trace `search/examples/b03_tower_queue_step.rs` passed
exact syntax assertions for both tag paths and the following tail-cell
contraction. It was formatted with pinned rustfmt. The crate emitted two
pre-existing warnings in `search/src/symbolic.rs`.

The follow-on two-cell trace processes `Cell(T1, Cell(T0, End))`: after the
positive macro it contracts the old `T0` cell, follows the zero macro, and
reaches the inert sentinel head. All three positive-route suffix terms remain
attached; in the concrete Rust term they contain 2, 7 and 12 sentinel copies
and none is literally `T0` or `T1`. Lean theorem
`b03_positive_suffix_terms_contain_end` proves all three contain the sentinel
for the same concrete queue, with axiom audit `[propext, Classical.choice,
Quot.sound]`. This rules out only the direct decoder that treats suffix entries
as literal tower tags. A second Rust structural check factors all three terms
through `Y := tail step`; their context trees agree for four distinct tails.
Writing `P=T0 step Y`, `U=Y P`, `V=P U`, and `W=U(B U)V`, the suffix is
`[U,W,U V W]`. This gives a candidate relative context word, not yet a queue
production. Next run each context through the queue-cell interface and test
whether its action is independent of the consumed tail. Details are in
`B03_TAG_SYSTEMS.md` and `search/examples/b03_tower_queue_step.rs`.

This is a queue-advance macro, not a cyclic-tag production rule: both tags
activate the same old tail, and no phase invariant gives the extra
positive-branch suffix the meaning of an appendant. No
Frontier15 enumeration or remote CI was run. The online literature check found
no accepted challenge resolution; the recent selected-path claims remain
author-reported and unaudited locally (see `A00_PRIOR_ART_RECONCILIATION.md`).

A00's periodic literature search found two credible, potentially complete
pure-S universality submissions. Forage409's November 26/28 public reports
claim a fixed root-restarted finite selector, Turing-machine compilation,
program-free cyclic-tag simulation, an 82-page monograph and 202 Lean modules.
A cstrawberry page describes a related fixed-controller proof submitted to
the Wolfram challenge on September 14, 2026, and claims 1,239 formal modules.
The official challenge page still shows submissions open and no accepted
solution announcement. Neither external proof has been independently rebuilt
or fully audited here; record them as credible candidates, not settled results.

The user has continued the sustained universality objective. Continue local
portfolio research; no prize submission or public solution claim is authorized.
The external universality claims remain author-reported and unaudited by Lemora.
Do not resume Frontier14 enumeration.

Before finding these claims, this turn's local B02 work preserved a formal
QQQ-membership certificate for the exact 14-step `A A` active core and a Rust
trace extension comparing active cores across levels 0–8 for observations
12–64. An isolated Lean file containing an exact copy of the new declaration
and its term definitions passed the pinned Lean 4.33.1 kernel check;
`#print axioms` reported no dependencies. The local Rust example
passed with QQQ membership true for all 53 sampled observations at each level,
and exact active-core syntax equal across levels. A broader Lean prefix check
was stopped after about ten minutes in unrelated earlier audits; it did not
reach the new declaration. The local QQQ result only obstructs this fixed-body
B02 route; it is not a general non-universality result.

The sandbox could not access the existing Nix daemon socket. The exact local
checks succeeded outside the sandbox after approval; no system services were
modified. No remote CI was triggered. External claims and scope are recorded
in `problems/wolfram-s-combinator/A00_PRIOR_ART_RECONCILIATION.md`.

After the user continued the objective, the exact fixed-body B02 `A A` route
was parked on the QQQ obstruction and B03 activated. A bounded local Rust
search tested 6,918 closed selectors through 10 leaves on tags S/SS, with
64 head steps and 20,000 leaves. It found no two-marker discriminator that
retained the queue tail; 3,837 candidates were budgeted, so the absence is
inconclusive. Next instantiate the A02 tower selector with tags `A` and `BA`
and test one exact cyclic queue step. Evidence and limits are in
`B03_TAG_SYSTEMS.md` and the campaign ledger.

# State — 2026-12-03 UTC — B02 fourteenth strict-LO step verified locally

Current branch: `research/frontier14-proof-resume`, pushed through
`08219f4f7c441df0a93aafcd21e846148d63d303` (remote ref verified). Frontier14
remains closed; no Frontier15. The sandbox cannot connect to
`/nix/var/nix/daemon-socket/socket`;
the pinned Nix checks below ran successfully through the live host daemon after
escalating the actual verification commands.

Lean proves the fixed-body `A A` strict-LO paths through steps 12, 13, and 14
under arbitrary arguments and suffix. The decoder is `n+3` at steps 12–13
and `n+2` at step 14. The focused pinned-Nix source-prefix check through the
new declarations passed without errors or warnings. The 14-step path audit
reports `propext, Classical.choice, Quot.sound`; its index corollary reports
`propext, Quot.sound`. Neither introduces `sorryAx` or `trustCompiler`. The
full Foundation file was not verified in that run.

The direct Rust checker constructs `zZeroActiveResidual (A A) B n []` for
levels 0--8, matches the transcribed step-12, step-13, and step-14 endpoints,
then traces 64 strict-LO steps. It asserts all 65 normalized active-subterm spine
readings are identical for levels 2--8. For levels 0--1, checked subtraction is
undefined at early states, then the decoder remains defined from step 7
onward. The common offset is nonmonotone, reaching 16 at step 63 and 15 at
step 64. The separate archive example uses code `(A A)B`. The pinned Nix Rust
run and `rustfmt --check` passed. The updated eight-page paper rebuilt twice without warnings; its final page
was rendered and visually checked. Earlier seven-page layout notes above this
checkpoint refer to the prior draft version.
These are bounded results, not an all-level recurrence or unbounded-growth
proof. Next prove or refute translation invariance for later strict-LO phase
states, then check if term structure beyond the spine scalar distinguishes
zero from positive levels.
A fresh literature monitor rechecked the official challenge, Forage409 v2 report,
and cstrawberry project page; no accepted solution was announced, and the new
page still scopes its claim to a selected fixed root-restarted controller. The
comparison is recorded in `A00_PRIOR_ART_RECONCILIATION.md`.

## Checkpoint detail — B02 twelve-step fixed-body phase — 2026-12-03 UTC

The seven-step endpoint for `A A` admits five more strict-LO contractions.
`zZeroActiveResidual_twelve_lo_steps` retains the full history suffix, and
`zZeroActiveResidual_twelve_lo_steps_index` proves the fixed-base spine decoder
is `n+3` for all `n`, arguments, and initial suffixes. The direct Rust
checker matches the transcribed endpoint for code `A A`, argument `B`, and
empty original suffix at levels 0--8. The archive-macro example uses code
`(A A)B`, a distinct family. This finite result is not evidence of orbit
periodicity or a counter-machine instruction.

## Checkpoint detail — B02 thirteenth strict-LO step — 2026-12-03 UTC

`zZeroActiveResidual_thirteen_lo_steps` contracts the leftmost `A (B A)`
redex inside `u=(A(B A))B` after the twelve-step endpoint. The complete
argument/history suffix is retained, and the decoder remains `n+3`.
`zZeroActiveResidual_thirteen_lo_steps_index` audits to
`propext, Classical.choice, Quot.sound`; the path theorem uses
`propext, Quot.sound`. Direct Rust matches the manually transcribed endpoints
at steps 12 and 13 for levels 0--8. This is one further transition, not a
repeatable macro.

## Checkpoint detail — B02 64-step normalized spine scan — 2026-12-03 UTC

Pinned Rust traces `zZeroActiveResidual (A A) B n []` for levels 0--8. For
levels 2--8, it compares the complete vectors of 65 spine offsets and asserts
exact equality. For levels 0--1 it asserts decoding is defined from
observation 7 onward. The peak normalized offset is 16 at observation 63 and
falls to 15 at observation 64. The complete sampled offset sequence is in
`B02_COUNTER_ENCODINGS.md`; the paper includes the observation and its limits.
The run is an exact finite trace under strict LO, not a recurrence proof, an
unboundedness result, or a zero-test construction.

## Checkpoint detail — B02 finite endpoint spine decoder — 2026-12-03 UTC

`zApplyArgs_spine` and `zPositiveActiveHistory_length` establish the list
spine accounting. For fixed `code`, `argument`, and initial argument list,
`zZeroActiveResidual_spine` gives an exact spine formula; subtraction recovers
the positive iterator index (`zZeroActiveResidualIndex_correct`), and
`zZeroActiveResidual_injective` proves distinct levels are distinct finite
endpoint residuals. The strict-LO path through zero is connected to this named
residual family. The focused pinned-Nix Lean source-prefix check completed;
new declarations audit to standard Lean axioms (`propext`, `Quot.sound`, and
for reduction-path composition `Classical.choice`) with no `sorryAx` or
`trustCompiler`.

The archive-macro Rust example continued four zero-activation residuals at
code `(A A)B` for 16 strict-LO steps. All 64 selected paths began `LR` and
remained left-only thereafter. This does not
show that the endpoint decoder persists after the macro, that the history is
traversed, or that the orbit computes. Next test the decoder against later
strict-LO states; if it fails, record the exact obstruction and move to a
distinct B02 encoding.

## Checkpoint detail — B02 post-endpoint head phase — 2026-12-03 UTC

For body code `A A`, where `A=S(SS)(SS)`, Lean now proves the exact first
three post-endpoint strict-LO contractions for every level and retained
suffix. The first two lower the fixed endpoint spine index by one for positive
levels; the third restores it. Four further contractions produce an explicit
seven-step endpoint with index `n+1`, while retaining the argument list in
order. Declarations `zZeroActiveResidual_two_lo_steps[_index]`,
`zZeroActiveResidual_three_lo_steps[_index]`, and
`zZeroActiveResidual_seven_lo_steps[_index]` audit to `propext`,
`Quot.sound`, and for the final index theorem `Classical.choice`; no
`sorryAx`/`trustCompiler` occurs.

Rust `b02_zero_wait_base` checks exact residual equality at the ten-step
archive prefix and every iterator/zero macro layer, then follows 16 additional
strict-LO steps for levels 0--3. With empty outer frame list, its code is
`(A A)B`; it asserts the endpoint index, the two-step `n-1` value (checked
underflow at `n=0`), the three-step return to `n`, and the seven-step `n+1`
value. With a single zero frame it records a contrasting bounded trace; the
fixed-body phase is not generalized to it. Pinned local Rust compilation/run
passed; only pre-existing library warnings remain (`unused n`, dead
`frontier_side`). Next derive whether the seven-step output closes under a
new active-state grammar or requires an explicit phase tag in the encoding.

This B02 checkpoint is committed as
`30eeb66d807cf74ff7dc64f0f1c6409afed68725`; the origin branch ref matches it.

# Prior state — 2026-12-03 UTC — B02 positive archive at zero boundary formalized

Current branch: `research/frontier14-proof-resume`. The positive-archive
zero-boundary milestone was pushed as `b1bac8efc25586721ebd85e4a4a9af387c6abaed`
and the active-push extension as `eb3f6765456640e2135b71388214e4b684ad7262`;
both remote SHAs were verified. Frontier14 stays closed; no Frontier15
enumeration.

A00 remains reconciled against the pinned prior-art source commits in
`A00_PRIOR_ART_RECONCILIATION.md`; today's check also records the public
November 28 author clarification distinguishing fixed root-reset, two-pass
transducer, and unrestricted-reduction models. A01's complete Lean module was
recompiled locally today; its existing axiom profile was reproduced,
including the three new exact SSS/tower-family obstruction audits (`propext`,
`propext, Quot.sound`, and `propext, Classical.choice, Quot.sound`). No
`sorryAx` or `trustCompiler` appeared.

B02 adds `zA_frame_reactivation_lo`: the general zero-labelled frame macro
is an exact five-step strict-LO path. `zZero_wait_boundary_lo` lifts it to
the terminal SS wait state and proves
`W_0 ->LO^5 S (q d ((SS q) d)) (q h)`, where `q=code SS`,
`h=(A SS)q`, `p=SS SS`, and `d=(SS p)q`. The focused pinned-Nix Lean
source-prefix compiled both theorems. Their audits are respectively
`propext` and `propext, Classical.choice, Quot.sound`; neither has
`sorryAx`.

Rust example `search/examples/b02_zero_wait_base.rs` independently matched
the exact residual and selected paths `[LRL, LRL, LR, LRL, LR]` for codes
`zConfigCode [] 0 0` and `zConfigCode [0] 0 0`. Starting from each `W_0`, Rust ran 512 strict-LO
steps including the five-step prefix, under a 2,000,000-leaf cap; both
reached the horizon without normalizing or hitting the cap. All selected
addresses began `LR` and contained only `L` thereafter
(zero violations); maximum depths were 134 and 135. Final term sizes were
10,180 and 10,116 leaves, with 580 and 583 redexes. This is bounded path
evidence, not an infinite-descent or non-normalization proof. The updated
five-page LaTeX note built twice in the pinned paper shell without warnings;
the revised final page was rendered and visually checked.

Follow-on B02 result: Lean proves `zPositive_frame_application_with_suffix_lo`
for all positive frame levels, arbitrary bodies, and both trailing arguments.
Composing it with the zero boundary gives
`zZero_wait_positive_archive_unfold_lo`: for `code=S T_(n+1) body`, the full
eight-step path from `W_0(code)` is
`S ((((SS (body SS)) (T_n SS (body SS))) d) r) (q h)`, where
`q=code SS`, `h=(A SS)q`, `p=SS SS`, `d=(SS p)q`, and `r=(SS q)d`. The focused
pinned-Nix Lean check completed; audits are `propext` for the three-step
lemma and `propext, Classical.choice, Quot.sound` for the composed theorem,
with no `sorryAx`. Rust matched the exact eight-step residual and paths
`[LRL,LRL,LR,LRL,LR,LRLL,LRLLL,LRLL]` for outer labels 1 and 2 with bodies
`zConfigCode [] 0 0` and `zConfigCode [0] 0 0`. This preserves the full code in the right branch while
exposing a separate applied body copy and decremented iterator; it is not an
archive pop or a decoded machine operation. See the B02 dossier and paper.

Further, `zPositive_wait_active_push_lo` proves the next two strict-LO steps
for arbitrary terms and suffixes, and `zZero_wait_positive_archive_push_lo`
composes them into a ten-step path from `W_0`:
`S (((v d) ((qBody v) d)) r) (q h)`, where `v=(T_n SS)qBody`. The focused
Lean check through the existing positive-wait recurrence completed; the new
generic and composed audits are `propext, Classical.choice, Quot.sound`, with
no `sorryAx`. Rust matched this ten-step residual for outer labels 1 and 2
with archive bodies `zConfigCode [] 0 0` and `zConfigCode [0] 0 0`; paths
were `[LRL,LRL,LR,LRL,LR,LRLL,LRLLL,LRLL,LRLL,LRL]`.

Next characterize `v d` uniformly down to `n=0` while tracking `qBody`, `d`,
`r`, and the right branch `q h`. The zero-labelled outer-frame case and a
reusable counter invariant remain open. A03's exact tower-counter re-entry
route remains parked, not disproved.

# Prior checkpoint — 2026-12-02 UTC — B02 positive-frame LO macro formalized

Current branch: `research/frontier14-proof-resume`, at pushed checkpoint
`0055cfc848cc14036dadf2680e7a7662677a841f` before the current local
milestone. The 14-leaf work remains closed; no Frontier15 enumeration is
authorized or needed.

The exact post-third-peel strict-LO residual was followed for 256 further
steps with a 2,000,000-leaf cap. The run reached the horizon without a normal
form or cap, at 13,444 leaves and 247 redexes. All selected redex addresses
were left-only. Their path depths began
`11,10,12,13,12,13,14,13,14,15,14,16` and ended
`128,129,130,129,131,132,131,132,133,132,134,135`. No period from 1 through
64 matched the sampled triple of root-redex argument spine arities throughout
the trace. These are bounded observations for one term; they prove no general
recurrence, unboundedness, or universality.

The pinned Nix Rust example compile/run passed, as did its targeted test before
the phase-signature instrumentation was added; the example was recompiled and
run after that instrumentation. The latest run retains earlier A03 results:
1,280 decrement, 1,280 full descent, 256 zero-boundary, 64 re-arm, 64
zero-cycle, four double-cycle, four third-peel, 1,024 generic peel, and 512
bounded re-entry transitions. Existing warnings in `search/src/symbolic.rs`
remain: unused `n` and dead `frontier_side`.

B02 is active. Lean proves the archive-list plus active-tower-pair encoding
is injective and identifies the exact Zachos countdown endpoint with it. The
zero-labelled frame has the axiom-free exact five-step macro
`(zA a)(code a) -> (code a) d ((a (code a)) d)`, with
`d=(a (zB a))(code a)`. New `zPositive_frame_reactivation_lo` proves for all
`n`, `code`, and `a` that `(T_(n+1) a)(code a) ->LO^2
(a (code a))((T_n a)(code a))`; the full frozen-frame path takes three
leftmost-outermost steps. These Lean theorems compile in a focused local Nix
source-prefix run and audit to `propext`. Rust matches the positive residual
and LO paths for 24 cases. Eighteen bounded 512-step probes (frame labels
0–2 × arguments `S`, `SS`, `SSS`, `T0`, `T1`, `T2`) reached their horizon,
with 7,565–16,265 leaves and no selected redex directly in the original
right-body field. This path test does not follow duplicated copies and proves
neither starvation nor archive traversal. Raw `(T_k,T_l)` still fails
right-register preservation at zero. A00's upstream source pins were
rechecked; the full A01 Lean module also compiled locally with its documented
axiom profile. New theorem `zPositive_SS_body_postponement` proves that for
every positive label the `SS` continuation leaves a reducible saved iterator
in the left child after four steps, preventing LO descent into its right
body continuation at that point; Rust confirms the following `LRL` address
for labels 1–3. The updated four-page LaTeX draft built twice in the pinned
paper shell and its final page was rendered and inspected. This is not an
infinite starvation result. New exact recurrence `zPositive_wait_recurrence`
shows `W_(n+1) ->LO^3 S W_n (q h_(n+1))` for the `SS` continuation; Lean
induction unfolds every positive wait into an exact nested S-history. Its
leaf count is `n^2 +(2 leaves(code)+13)n +3 leaves(code)+21`, strictly
increasing in the iterator index for fixed body `code`, giving an injective
syntactic decoder. Rust checked the three-step recurrence for `n=0..3`. The
recurrence and unwind use
`propext`, `Classical.choice`, and `Quot.sound`; the size formula and decoder
use `propext` and `Quot.sound`, with no `sorryAx`. Next characterize the zero
endpoint and follow accumulated body copies there, then test if that history
supports a decoded machine-state/data-preservation invariant. A03's SSS
decoder route remains parked, not disproved. Frontier15 remains out of scope.
See the A03 and B02 dossiers, paper, and campaign ledger.

# State — 2026-12-02 UTC — A03 zero-boundary re-arm verified locally

Current worktree: `research/frontier14-proof-resume`. The zero-boundary
checkpoint `81ce1fc14ef187538c3f42a1710981d435f1b8d4` was pushed and verified
on origin; the present follow-on re-arming result is local and uncommitted.
A00/A01 remain reconciled and
verified-restricted; A02 is closed at its restricted calling-convention
criterion. A03 is active. Frontier14 remains closed; no Frontier15 enumeration.

A hypothesis-directed activation search covered 256 ordered tuples of closed
S controls with at most three leaves per slot, testing positive levels 1–3
and the zero branch (1,024 traces total). Each trace stopped at 128 strict-LO
steps, a root contraction consuming the trailing argument, a redex within the
trailing branch, or a 2,000,000-leaf cap. Results: 256 traces reached the step
horizon with the tail untouched, 768 selected a root/tail redex earlier, and
none hit the leaf cap. Exactly 16 tuples passed all four tests; every survivor
has `a=c=SSS`, with `b,d` arbitrary among the four controls. This is bounded
evidence inside that grammar, not a uniqueness or infinite-time result.

For `C=SSS`, `step=S(S C b)`, `zero=S c d`, `p_k=T_k step zero`, and
`A_k=C p_k (b p_k) (zero p_k)`, Lean proves
`sss_positive_active_decrement_lo`: `A_(k+1)` reaches `A_k` while prepending
three generated arguments to any existing suffix. Induction proves
`sss_positive_active_descent_lo`: every positive tower reaches `A_0` and
retains its ordered history suffix. The proof constructs six strict-LO
contractions per decrement.

New: `tower_zero_iterator_suffix_lo` lifts the five-step zero iterator trace
through an arbitrary argument suffix. `tower_zero_s_control_push_suffix_lo`
then proves the selected zero continuation remains LO beneath its trailing
arguments. Composing this with the two-step `SSS` expansion proves
`sss_zero_boundary_transition_lo`: from `A_0`, the zero branch reaches
`(c q)(d q)(step zero q)` while prepending the exact three-term suffix
`[b p_0, (S p_0)(b p_0), zero p_0]` and preserving all prior archive terms,
where `q=step (B step) zero`. The trace is eight contractions. Lean compiles
the module. The zero iterator, zero-control push, and composed boundary
theorem each audit to `propext` and `Quot.sound`; the positive countdown
theorems additionally report `Classical.choice`. No `sorryAx` or
`trustCompiler` occurs.

Follow-on: when the zero control is also `SSS`, the zero residual's outer
`SSS` expansion exposes `q=step (B step) zero`; two more LO contractions reduce
`q` to `SSS zero (b zero) ((B step) zero)`. Thus the complete path from `A_0`
re-enters the same syntactic `SSS` control skeleton with payload `zero` and
control `B step`, while prepending another three terms before the prior
archive. `sss_zero_payload_unfold_suffix_lo` and the composed
`sss_zero_rearm_lo` compile and both audit to `propext` and `Quot.sound`.
This does not yet identify `zero` as a counter value or prove a useful
increment/reset cycle.

Pinned Rust regression `a03_garbage_activation` passes 1,280 one-decrement
comparisons and 1,280 full-descent comparisons (levels 0–4, all 64 tested
`(b,c,d)` triples, suffix lengths 0–3), plus 256 zero-boundary comparisons
(all 64 control triples, suffix lengths 0–3). It matches exact residual
syntax after each six-step decrement and eight-step boundary trace. The
same run also matches 64 twelve-step zero-rearm cases (all 16 `(b,d)` pairs,
suffix lengths 0–3). The zero-reentry probe followed all 16 activation
survivors for 32 LO steps each
(512 transitions total). There were no normal forms, leaf caps, or exact
matches against the same-archive active-state family at counter levels 0–8
and all 64 control triples. This only excludes direct return to that bounded
family and horizon. The updated LaTeX note compiled to three pages with no
warnings; all pages were visually inspected.

This is a positive countdown and exact zero-boundary transition with
monotonically accumulated arguments, not a Minsky instruction or universality
result. The `SSS` skeleton re-arms, but its new payload/control pair has no
proven counter semantics. An increment, backward program edge, second-register
invariant, and fixed halting observation also remain open. Next: compose the
re-armed state with the positive countdown and test whether its changed
payload/control pair supports a reusable counter interpretation; if not,
pursue B02's alternative counter encodings while retaining the verified
results.
Evidence and bounded limitations are in
`problems/wolfram-s-combinator/A03_INSTRUCTION_SYNTHESIS.md` and the campaign
ledger.

---

# Historical A02 checkpoint — before strict strategy certification

Fetched and fast-forwarded the research branch to owner checkpoint
`c335576a0f22c5cebbcb1d4740cbebbe4fcea4d6`. Preserved the two pre-existing
uncommitted A02 files and integrated the checkpoint's superseding instructions;
the Frontier14 pause is fulfilled and does not pause universality research.
No Frontier15 enumeration was run.

A02-1 partially equalizes the exact `D = S` selector calls by choosing zero
continuation `S` and positive continuation `S S`. Lean proves both full
substituted head paths to a shared outer `S` with spine arity 2, with 61 leaves
in the zero output and `24 + 4k` in every positive output. Leaf count modulo 4
distinguishes these exact macro outputs. The Lean axiom audit reports no
axioms for the zero trace; `propext` for the positive trace; and only
`propext, Quot.sound` for leaf/modulo results. No `sorryAx` remains.

Rust `tower_dispatch` locally reproduced outputs for n=0,1,2. Two register
placements failed the target interface in those bounded traces: putting `r`
inside continuations made `r` the head (17 / 14 / 14 copies, spine arity 3);
appending `r` gave 128-step budget outcomes with spines 46 / 49 / 48. An
explicit continuation-pair search over terms with one `r` and at most four
leaves checked 841 pairs, n=0,1,2, up to 64 head steps and 1024 leaves; no
candidate ended at head `S`, retained `r`, and had a fixed spine arity within
each branch (zero separately, positive counters 1 and 2 together). This is a
bounded grammar result, not an impossibility proof. Details and next decoder question
are in `problems/wolfram-s-combinator/A02_CALLING_CONVENTION.md`.

The explicit passive-field decoder `S payload r` was also tested: the output
must have exactly that two-argument spine and the payload must contain no `r`.
The same 841 continuation pairs produced no such frame for counters 0, 1, 2
under the same step and term caps. This closes one exact decoder within the
bounded grammar and motivates the portfolio's two-rail/frame representation.

The more useful frame is an outer context, `S r body`, with the live selector
inside `body`. Lean now proves that every contextual S step in the body lifts
to a step in this frame, the zero/all-positive adapter paths lift for all
positive towers, the frame contains exactly one register marker, and its
outer head cannot head-reduce. Rust's full leftmost-outermost evaluator matched
the head-path control in all nine closed cases `r=T_m`, `n=T_n`, `m,n=0,1,2`;
the register term remained exactly in the outer field. The adapter payloads
remain distinguishable by the existing leaf formula. This is a concrete
passive-register convention. Lean now proves strict leftmost-outermost
correspondence for both adapter branches, after adapter substitution, under
every normal register; uniform instruction simulation and composition remain
open. Lean also defines the branch decoder `zero | positive k`, proving the
payload encoding injective by
the leaf formulas, and proves the full framed map from `(register, branch)`
into syntax is injective.

The targeted multi-marker continuation search also tested 527 terms (at least
one `r`, up to five leaves), or 277,729 pairs, with zero hits for its exact
frame predicates. This is recorded in `dead-ends/B01-small-marker-adapters.md`;
it does not constrain the outer-context representation.

Lean defines strict `LOStep`: root redexes block descent, and the right child
is entered only after its left child is normal. `HeadStepSafe` annotates each
left-spine step with its root-priority condition. The source-spine invariant
(head `S`, at least three arguments) proves those conditions survive arbitrary
substitution. Lean now certifies zero and every positive adapter path as
strict `LOSteps`, then lifts them through a normal passive-register frame.
Generic frame lifting is axiom-free; framed selector traces report
`propext, Quot.sound` through current proof dependencies, with no `sorryAx`.
The nine Rust executions remain independent finite checks.

The first pinned paper-shell attempt stopped at an unescaped Lean identifier
underscore. After fixing the TeX source and updating the strategy statement,
`nix develop .#paper -c pdflatex ...` succeeded: a two-page PDF was produced in
`/tmp/lemora-a02-frame-paper/a02-framed-selector.pdf`. The source note is
`problems/wolfram-s-combinator/paper/a02-framed-selector.tex`.

Validation used the pinned local Lean and Rust Nix shells. The Lean file
compiled successfully; generic strict leftmost-outermost frame lifting is
axiom-free, framed selector traces use `propext, Quot.sound`, and leaf/modulo
results use the same standard axioms.
Rust `tower_dispatch` compiled and ran successfully with the exact stated
caps after both the common-arity and branchwise-arity predicate changes.
`rustfmt` ran on that example.
The latest Lean run also verified injective branch and frame decoders with no
`sorryAx`.
The repository-wide `cargo fmt --check` runs but reports formatting differences
across unrelated Rust sources, so the whole-workspace check is not clean.
Commits `acb0dd8`, `8046dde`, `84527f0`, and `a01e71c` record the earlier
bounded searches. Commit `25727d0` records the outer-frame Lean/Rust evidence,
injective decoder, B01 multi-marker result and LaTeX note source. Next: use
the injective frame decoder to synthesize successor and zero/decrement
transitions from the two adapter payloads. Program labels, instruction
composition, halting reflection and any universality result remain open.

---

# Historical checkpoint — A02 active after the c335576 resume

At that checkpoint the execution status was ACTIVE — A02. The former Frontier14
stop was fulfilled and superseded. Historical pause/stop instructions in
repository history, older documents, earlier goal text or summaries do not
authorize stopping the replacement universality goal. The newer state at the
top of this file and current campaign ledger supersede this snapshot. No
Frontier15 enumeration.

A00 and A01 are verified-restricted at 0a01ca4. A02 is active. Owner reports Codex mistakenly stopped after recalling the historical Frontier14 pause; Codex reported two uncommitted A02 files, which remain local and must be reviewed and preserved. The remote agent has not inspected those changes or rerun proofs. Resume with the calling-convention experiment, not A00/A01 or Frontier14. Local-first verification policy unchanged.

All entries below are historical checkpoints; they record instructions effective at their time, not current authorization.

---

# State — 2026-12-01 UTC — A00 reconciled; A01 selector traces kernel-checked

Synchronized `research/frontier14-proof-resume` to owner-updated remote commit
`19cf03f0267fb9154093b42f62bbd906ceddbf6f`. A00 is closed at the
source-comparison level: `A00_PRIOR_ART_RECONCILIATION.md` maps the current
Forage409 and cstrawberry claims to the exact selected-controller model and
existing `CONTROLLER_AUDIT.md`. `git ls-remote ... HEAD` confirmed pins
`fd31dfb0f018e41fef08f6d5ddef6344a10d29b1` and
`47edfaa400209dee85837e032dec0620915004e5`, respectively. Neither competing
formalization was independently replayed; no claim about committee
adjudication or novelty.

A01 is locally kernel-verified in `problems/wolfram-s-combinator/A01Selector.lean`.
The exact inert-hole selector `S T_n a b` has a six-step head trace to
`a b Z ((b U) Z)` when `n=0`, and a three-step trace to
`b U ((T_k b) U)` for every `n=k+1`, with `U=a b` and `Z=b (B b) U`.
Lean proves both general traces, that the traces remain valid under arbitrary
term substitution, the output head markers, and occurrence counts: zero
outputs contain `(a,b)=(4,9)` occurrences; positive outputs `(2,4)`. Their
spine call arities are 3 and 2. If a third marker `r` is placed once inside
each continuation as `a r` and `b r`, output counts are 13 for zero and 6
for positive. New Lean theorems plug an arbitrary term for `r` and preserve
the exact paths; the chosen head reductions do not enter those register
subtrees. This proves structural retention with duplication across the
selector macro, not later semantic preservation or frame isolation. The axiom
audit reports no dependencies for trace, substitution, and register-plugged
theorems, including a proof that each HeadSteps trace is a legal sequence in
the full contextual S-step relation; positive occurrence-count lemmas report
only `propext`. Rust
`tower_dispatch` reproduced head choices for n=0..8 (zero: K0 in 6 steps;
positive: K1 in 3). Command: `nix develop .#search -c cargo run --release
--locked --manifest-path problems/wolfram-s-combinator/search/Cargo.toml
--example tower_dispatch`; Lean ran through the existing pinned Formal
Conjectures/Mathlib cache in the Nix dev shell. A concise LaTeX draft is in
`problems/wolfram-s-combinator/paper/a01-tower-selector.tex`; its Nix paper
build could not start because the Lix daemon socket was unavailable on two
attempts, so no PDF or visual QA is claimed.

This establishes an exact native head-path branch signal for inert markers,
not a machine instruction: the branch residuals have different argument
structures, and arbitrary active substitutions may reduce inside returned
arguments. A02 is now active to find a calling convention that preserves a
second register and isolates frames. No larger leaf enumeration or CI was
run. Research remains active under the 21-package portfolio.

# State — 2026-12-01 UTC — Replacement universality goal; local verification first

Owner clarified that the previous paused Codex goal is to be replaced, not resumed verbatim. The broader Wolfram-S challenge remains unresolved; Frontier14 and initial PDF delivery are complete. New execution goal: pursue the 21-package RESEARCH_PORTFOLIO.md autonomously, starting A00/A01, with evidence-based transitions and dead-end notes. Keep using local Codex Medium. The owner must replace/resume the goal in the local Codex session; no running process is assumed.

Local verification is authoritative for routine iteration: pinned Nix, Rust tests, Lean kernel and axiom checks, content-keyed reuse, bounded memory, local manuscript builds. GitHub Actions is supplementary; no routine waits/polls or repeated remote runs. Commit source and durable verification evidence, push and verify remote SHA. Existing automated workflows remain unchanged; use remote checks only when warranted, including upstream-required CI. This supersedes historical GitHub-CI-only instructions for this campaign. No Frontier15 enumeration. Independent Frontier14 paper review remains nonblocking. See AGENTS.md and RESEARCH_CAMPAIGN_LEDGER.md.

---

# State — 2026-12-01 UTC — Frontier14 draft delivered; universality handoff

The owner confirmed the Frontier14 PDF publication is sufficient for this milestone and wants to return to the Wolfram S-combinator universality program with Codex Medium. The nine-page research draft is committed at 433b9076a63f0c0e171d82b888f9e4426a8b6c32, path problems/wolfram-s-combinator/paper/frontier14-protection.pdf. Manuscript build 46695999818 and checksum-pinned PDF publication 46700779342 passed; publication was verified in the remote tree. Separate Bootstrap run 46700779155 failed; do not interpret successful publication as a clean global CI result. Independent clean proof replay, novelty review and external acceptance remain outstanding but are not prerequisites for resuming universality investigation.

Resume the existing 21-package portfolio at A00 (targeted prior-art/model reconciliation), then A01 (Lean certification of the exact six/three-step tower selector), followed by A02 (continuation and register preservation). No larger frontier census. Follow RESEARCH_PORTFOLIO.md and RESEARCH_CAMPAIGN_LEDGER.md, including evidence-based autonomous switching and dead-end notes. The paper's initial draft/build/delivery are complete; remaining P14 verification and review are auxiliary, nonblocking. Do not overwrite concurrent work. Codex must be resumed by the owner locally; no active process is assumed. Stop for credible complete solution, genuine portfolio exhaustion, necessary owner decision or explicit stop. High reasoning reserved for strategic reassessment and difficult conceptual obstacles.

---

# State — 2026-12-01 UTC — Owner resumed Wolfram-S strategic campaign

Owner requests sustained S-combinator research, standalone Frontier14 paper and autonomous Codex execution of competing approaches, with concise dead-end notes and automatic in-scope transitions. Rust/Lean/LaTeX/Nix retained; Lisp cutover canceled. Codex's earlier owner-requested stop is superseded by this resumption, but no active Codex process is assumed. No Frontier15/general larger census authorized. Work from research/frontier14-proof-resume; coordinate with Codex, avoid concurrent edits.

Authoritative program: problems/wolfram-s-combinator/RESEARCH_PORTFOLIO.md (8178cc4), with 21 mathematical campaigns (5 primary including prior-art gate, 11 alternative, 5 deeper) and four publication stages. Execution ledger and starting instructions: RESEARCH_CAMPAIGN_LEDGER.md (aa16969). Start A00 targeted literature reconciliation and A01 exact selector theorem, then A02 continuation/register preservation; independent P14 publication lane. Switch among packages autonomously only on evidence-based exhaustion, preserving concise dead-ends notes, precise limits and revisit triggers. Do not confuse a bounded failure with a proof. Stop for credible full solution, required owner decision, genuine exhaustion or explicit stop. Medium suitable for execution; High for conceptual reassessment. No new external submissions without applicable authorization.

Planning milestone: explicit schematic reduction derivation for D=S on all Zachos tower indices, with six head contractions in the zero case and three for every positive index. Symbolic controls n=0..8 checked heads and zero endpoint, but Lean proof not yet run. Exact derivation and limitations in portfolio A01; variables are inert continuation placeholders, not actual K combinators. Different residual arities and live data preservation remain calling-convention obligations. Corrected old pivot's false strict leaf growth assertion (30167ae): delta is |z|-1, nonnegative; equal-size depth strictly decreases. Foundation.lean already had correct statements.

Frontier14 manuscript: paper/frontier14-protection.tex (a8381e4). Independent repository-data check parsed all 183 original Rust trees and replaced indicated preorder origin by H; all 183 unique trees exactly match the committed classification ledger and input crosswalk. Histogram 2/26/155 at origins 11/12/13. Final computational counts 6317434 exposed, 372956 protected, zero unknown of 6690390 divergent-origin markings; 183/183 individual residual protections locally kernel-verified according to checkpoint 412a25f and crosswalk audit, not newly independently compiled. Do not claim a full Lean formalization of exhaustive enumeration. Standalone manuscript CI build, exact clean replay, durable final axiom audit, PDF inspection and attribution/novelty review pending. Keep the preexisting broader paper; reconcile its dated 114/183 count with new checkpoint.

Prior art: Waldmann 2000, Dance of the Starlings 2017, Vatan revised 2026, public competing controlled-universality projects and November 26/28 2026 updates. Separate ordinary strategy, unrestricted regular-event, selected-path controller, and restricted obstruction models; test controller on leaf splitting, ensure fixed observation and halting reflection. Full claim-level audit remains A00. No prize solution or independent novelty claim.

---

# State — 2026-12-01 UTC — User-requested stop and universality work program

The owner explicitly requested that active Wolfram-S research stop after
Frontier14 and that future work be catalogued. Frontier14 is complete at
183/183 locally kernel verified (see the entry below). No Frontier15 search,
Minsky synthesis, or further formalization is in progress.

A bounded head-reduction synthesis found the one-leaf candidate `D = S`:
`S T_0 K0 K1` reaches a head form headed by `K0`, while `S T_1 K0 K1`
reaches one headed by `K1`. The search used a 128-head-step and 16,384-leaf
cap and stopped at its first hit. This is preliminary evidence for just the
two tested inputs, not a general zero test or machine instruction. The
reproducer is `problems/wolfram-s-combinator/search/examples/tower_dispatch.rs`.

The future-work inventory is in
`problems/wolfram-s-combinator/UNIVERSALITY_WORK_PROGRAM.md`; the previous
architecture and evidence summary is in `UNIVERSALITY_PIVOT.md`. Next action
is owner-directed resumption, beginning with a Lean proof/generalization of
the `D = S` discriminator and a complete trace audit. Research is paused.

# State — 2026-12-01 UTC — Minsky tower branch signal

After closing Frontier14, resumed the authorized Minsky architecture in
`problems/wolfram-s-combinator/UNIVERSALITY_PIVOT.md`. The current tower
recurrence yields a candidate zero/nonzero *signal*: with right counter `T_l`,
the zero case produces `T_(l+1) T_(l+1)`, while the positive case from
`T_(k+1) T_l` produces `S T_l (T_k T_l)`. The universal inequality theorem
`ztower_zero_succ_outputs_ne` is present in `Foundation.lean`. Its isolated
core compiled locally under the pinned Lean 4.33.1 environment, and the axiom
audit reports `[propext, Quot.sound]`.

The existing Rust example now probes `T_0 T_2` against `T_1 T_2`; its bounded
left-outermost trace found exactly one redex per probe and distinct outputs of
22 and 24 leaves. This is only an observable residual-shape signal, not a
dispatcher or Minsky instruction. Frontier14 is complete at 183/183 in
commit `412a25f`, pushed to `origin/research/frontier14-proof-resume`; remote
SHA was verified. Next: synthesize and falsify small pure-S contexts that
route these two outputs to different continuations while preserving the other
counter. No Frontier15 enumeration or CI was run.

# State — 2026-12-01 UTC — Frontier14 complete at 183/183 locally verified

Completed the final 13 exact historical direct protections locally under the
pinned Lean 4.33.1 environment: `f14Direct7`, `24`, `32`, `33`, and `35`–`43` (with
`33`, `38`, `41`, `42`, and `43` among the last five). Together with the
previously audited 170 protections, this closes the complete crosswalk at
**183/183 unique target protections**. Every direct certificate and
protection theorem reports only `[propext]`; the verifier rejects forbidden
axioms and Lean errors and caches source, `.olean`, log, and content key.
The mapped residuals, including Suffix47, were already verified. No Frontier15
enumeration, CI, or CI polling was run. Local proof evidence is in the shared
`.workspace/formal-conjectures` cache; the direct verifier is
`compile-frontier14-direct.sh`.

Next: commit and push this completed ledger checkpoint, verify the remote SHA,
then resume the authorized universality work from `UNIVERSALITY_PIVOT.md`.

# State — 2026-12-01 UTC — W2-EN — Frontier14 at 170/183 locally verified

Resumed the Frontier14 local proof campaign. Fixed the Suffix47 shard
assembler's Lean `fin_cases` labels and included the exact predecessor theorem
in its final module. Its 38 fixed-first-state rows, all generic certificate
fields, certificate, entry theorem, and protection theorem compiled under the
pinned Lean 4.33.1 environment. The certificate/protection report only
`[propext, Classical.choice, Quot.sound]`; the exact entry theorem is
axiom-free. The 10 mapped residuals are now complete.

Recovered the remaining exact direct-batch sources from historical commit
`6489f3b80af33eba988dd21340622d78145f78c6` and added the reusable,
content-keyed local verifier `compile-frontier14-direct.sh`. Locally compiled
and audited exact protections `f14Direct6`, `8`, `9`, `10`, `21`, `22`, `23`,
`25`, `31`, and `34`; each certificate and protection reports only
`[propext]`. These are distinct exact 14-leaf target trees per the crosswalk.
Current count: **170/183 unique target protections**, with 13 historical
direct targets open (`7`, `24`, `32`–`33`, `35`–`43`). Generated source,
olean, logs, and content keys are cached in the shared
`.workspace/formal-conjectures` checkout; reruns skip matching outputs.

No Frontier15 enumeration, Minsky dispatcher work, CI, or CI polling was
started. Next: verify the 13 remaining exact direct cases locally, ordered by
certificate state count and one Lean process at a time; stop any build before
host memory headroom becomes unsafe. Then reconcile the 183-row ledger and
resume the universality track. `compile-frontier14-suffix47-sharded.sh` and
`compile-frontier14-direct.sh` are the local reproduction entrypoints.

# State — 2026-11-30 UTC — W2-EM — Frontier14 local checkpoint

Closed tonight's target crosswalk discrepancy. The deterministic matcher now
scans the current dossier/cache and replays the historical exact-input source
at commit `6489f3b80af33eba988dd21340622d78145f78c6`. All 183 entries in
`FRONTIER14_UNKNOWN.txt` are distinct and match an exact Lean `Template`
declaration; the 43 inputs previously called unmapped were declarations in
that historical direct batch. Reconciled the 150 audited protection theorem
names to 150 distinct target trees, leaving exactly 33 targets open: 10 have
current exact input declarations but no verified protection, and 23 are
unverified cases from the historical 43-case direct batch. The exact open
tree sets are saved in `FRONTIER14_OPEN_MAPPED_TARGETS.txt` and
`FRONTIER14_OPEN_DIRECT_TARGETS.txt`. Durable summary and full 183-row crosswalk are
`problems/wolfram-s-combinator/kernel-batches/local-shards/FRONTIER14_INPUT_CROSSWALK_AUDIT.json`
and `FRONTIER14_INPUT_CROSSWALK.tsv.txt`.

Locally compiled and axiom-audited the Machine10 Case88 and Machine13 Case91
protections this session, in addition to Machine14 Cases94/95. Their scoped
commits are `3839749`, `3d7194c`, and `4e5d990`; exact details and logs remain
in the adjacent local-shard audit artifacts. The current reconciled frontier
count is **150/183 unique target protections**, with **33 remaining**. No
Frontier15 enumeration, Minsky dispatcher work, CI run, or CI polling was
started. Next session: take the 10 mapped outstanding targets first, reusing
the existing Lean certificates/caches; then address the 23 direct-batch
residuals. Keep worker concurrency memory-bounded and update this ledger after
each verified batch.

Checkpoint push requested by the owner is pending. Do not treat local evidence
as remote CI evidence; no CI run was used for this checkpoint.

# State — 2026-11-30 UTC — W2-EK — Machine13 Case91 locally verified

Locally verified exact protection `f14BacklogCase91_protected` using the
38-state Machine13 certificate. All 38 root rows compiled and were
axiom-audited, then assembled into the generic root theorem. The certificate
and protection report only `[propext, Classical.choice, Quot.sound]`; the
exact entry theorem is axiom-free. No forbidden axiom or Lean error appears.
Frontier 14 is now **150/183**, with 33 residuals still lacking an exact
Lean source mapping. Exact source, audit, and cached compiler workflow are in
`problems/wolfram-s-combinator/kernel-batches/local-shards/` and
`.workspace/formal-conjectures`.

No CI or remote push was run. Continue locally on Frontier 14; do not start
Frontier 15 or the Minsky dispatcher before all 183 exact protections are
verified and recorded.

# State — 2026-11-30 UTC — W2-EJ — Machine10 Case88 locally verified

Locally verified exact protection `f14BacklogCase88_protected` using the
40-state Machine10 certificate. All 40 root rows compiled and were
axiom-audited, then assembled into the generic root theorem. The certificate
and protection report only `[propext, Classical.choice, Quot.sound]`; the
exact entry theorem is axiom-free. No forbidden axiom or Lean error appears.
Frontier 14 is now **149/183**, with 34 remaining: one mapped target and 33
still lacking an exact Lean mapping. Exact source, audit, and cached compiler
workflow are in `problems/wolfram-s-combinator/kernel-batches/local-shards/`
and `.workspace/formal-conjectures`.

No CI or remote push was run. Continue locally on Frontier 14; do not start
Frontier 15 or the Minsky dispatcher before all 183 exact protections are
verified and recorded.

# State — 2026-11-30 UTC — W2-EI — Machine14 pair locally verified

Locally verified exact protections `f14BacklogCase94_protected` and
`f14BacklogCase95_protected` using the 40-state Machine14 certificate. All 40
root rows compiled and were axiom-audited, then assembled into the generic
root theorem. The certificate and protections report only
`[propext, Classical.choice, Quot.sound]`; both exact entry lemmas are
axiom-free. No forbidden axiom or Lean error appears. Frontier 14 is now
**148/183**, with 35 remaining: two mapped targets and 33 still lacking an
exact Lean mapping. Exact source, audit, and cached compiler workflow are in
`problems/wolfram-s-combinator/kernel-batches/local-shards/` and
`.workspace/formal-conjectures`.

No CI or remote push was run. Continue locally on Frontier 14; do not start
Frontier 15 or the Minsky dispatcher before all 183 exact protections are
verified and recorded.

# State — 2026-11-30 UTC — W2-EH — Machine15 four-case local verification

Locally verified exact protections `f14BacklogCase96_protected` through
`f14BacklogCase99_protected` using the 38-state Machine15 certificate. Its 38
root rows were independently compiled, axiom-audited, and assembled into the
generic root theorem. The certificate and protections report only
`[propext, Classical.choice, Quot.sound]`; all four entry lemmas are
axiom-free. No forbidden axiom or Lean error appears. Frontier 14 is now
**146/183**, with 37 remaining: four mapped targets and 33 still lacking an
exact Lean mapping. Exact source, audit, and cached compiler workflow are in
`problems/wolfram-s-combinator/kernel-batches/local-shards/` and
`.workspace/formal-conjectures`.

No CI or remote push was run. Continue locally on Frontier 14; do not start
Frontier 15 or the Minsky dispatcher before all 183 exact protections are
verified and recorded.

# State — 2026-11-30 UTC — W2-EG — Machine12 pair locally verified

Locally verified exact `f14BacklogCase90_protected` and
`f14BacklogCase92_protected` using the 36-state Machine12 certificate. Its
monolithic compile was interrupted at 34.5 GiB RSS before producing an
`.olean`; it was excluded. The root field was split into 36 cached
fixed-first-state rows, assembled as a generic root theorem, and reused in
the final successful certificate module. The certificate and protections
report only `[propext, Classical.choice, Quot.sound]`; entry lemmas are
axiom-free. No forbidden axiom or Lean error appears. Frontier 14 is now
**142/183**, with 41 remaining: 8 mapped targets and 33 without an exact Lean
mapping. See the Machine12 local audit and scripts under
`problems/wolfram-s-combinator/kernel-batches/local-shards/`.

No CI or remote push was run. Continue locally on Frontier 14; do not start
Frontier 15 or the Minsky dispatcher before all 183 exact protections are
verified and recorded.

# State — 2026-11-30 UTC — W2-EF — Machine9 pair locally verified

Locally verified exact `f14BacklogCase87_protected` and
`f14BacklogCase93_protected` using the 40-state Machine9 certificate. The
monolithic compile was stopped at 35.5 GiB RSS before producing an `.olean`;
it was not counted. The expensive certificate root was split into 40 cached
fixed-first-state rows, all compiled and axiom-audited, then assembled into
the generic root theorem. The certificate and protections use only
`[propext, Classical.choice, Quot.sound]`; both entry lemmas are axiom-free.
No forbidden axiom or Lean error appears. Frontier 14 is now **140/183**,
with 43 remaining: 10 exact source-mapped targets and 33 residuals without
an exact Lean mapping. Evidence and cache scripts are under
`problems/wolfram-s-combinator/kernel-batches/local-shards/` and
`.workspace/formal-conjectures`.

No CI or remote push was run. Continue locally on Frontier 14; do not start
Frontier 15 or the Minsky dispatcher before all 183 exact protections are
verified and recorded.

# State — 2026-11-30 UTC — W2-EE — Machine7 pair locally verified

Locally verified exact `f14BacklogCase15_protected` and
`f14BacklogCase77_protected` using the 23-state Machine7 certificate. One
cached module compiled both exact entry paths and protection theorems. The
certificate reports `[propext]`; the predecessor lemma and protections
report `[propext, Classical.choice, Quot.sound]`; entries are axiom-free.
No forbidden axiom or Lean error appears. The individual protection count is
now **138/183**, with 45 remaining. The exact crosswalk has 12 mapped targets
remaining and 33 residuals still lacking an exact Lean mapping. Source, audit,
compiler, and cache details are recorded in
`problems/wolfram-s-combinator/kernel-batches/local-shards/`.

No CI or remote push was run. Continue locally on Frontier 14; do not start
Frontier 15 or the Minsky dispatcher before all 183 exact protections are
verified and recorded.

# State — 2026-11-30 UTC — W2-ED — Machine4 fourteen-case local verification

Locally verified and recorded all fourteen exact Machine4 protection
theorems: `f14BacklogCase4_protected`, `Case6`, `Case21`, `Case23`, `Case30`,
`Case32`, `Case39`, `Case41`, `Case48`, `Case50`, `Case57`, `Case59`,
`Case81`, and `Case83`. The individual protection count is now **136/183**,
with 47 remaining. One isolated cached module compiled the exact 22-state
`f14BacklogMachine4` certificate, all entry paths, and all protections.
The certificate reports `[propext]`; the shared predecessor lemma and each
protection report `[propext, Classical.choice, Quot.sound]`; all entry
theorems are axiom-free. No forbidden axiom or Lean error appears. Sampled
Lean RSS was 11,459,916 KiB. Exact source, machine-readable audit, and
idempotent compiler are in `problems/wolfram-s-combinator/kernel-batches/
local-shards/`; the `.olean`, log, and content key are cached under
`.workspace/formal-conjectures`.

The exact target crosswalk is still being reconciled against individual proof
evidence. No CI or remote push was run. Continue locally on Frontier 14, reuse
the caches, and do not start Frontier 15 or the Minsky dispatcher before
183/183 exact protections are verified and recorded.

# State — 2026-11-30 UTC — W2-EC — Machine8 cases 76 and 101 locally verified

Locally verified and recorded exact `f14BacklogCase76_protected` and
`f14BacklogCase101_protected` theorems. The individual protection count is
now **122/183**, with 61 remaining. Both use the 12-state `f14BacklogMachine8`
certificate, reducing the state space to 144 ordered pairs for its root
condition. The exact certificate, entry paths, predecessor lemma, and both
protection theorems compiled in one cached module under pinned Lean 4.33.1.
The certificate uses `[propext]`; the predecessor lemma and protections use
`[propext, Classical.choice, Quot.sound]`; the entry lemmas are axiom-free.
No forbidden axiom or Lean error appears. Exact source and audit are under
`problems/wolfram-s-combinator/kernel-batches/local-shards/`.

The first isolated compile omitted the predecessor theorem and failed with
`unknownIdentifier`; it produced no `.olean` and was excluded from the count.
The successful module includes the exact confluence/predecessor proof from
`Foundation.lean`; its input fingerprint includes that source. The cache lives
in `.workspace/formal-conjectures` and will be reused. The exact target
crosswalk is being reconciled against individual theorem evidence; do not infer
verification from manifest membership. No CI or remote push was run. Continue
locally on Frontier 14; do not start Frontier 15 or the Minsky dispatcher
before 183/183 exact individual protections are verified and recorded.

# State — 2026-11-30 UTC — W2-EB — Operand65 Frontier14 proof increment

Locally verified and recorded the exact `f14Operand65_protected` theorem.
Individual protection count is now **120/183**, with 63 remaining. Operand65's
35-state root field was split into 35 fixed-first-state Lean modules. All row
sources, `.olean` files, logs, and content keys are present in
`.workspace/formal-conjectures`, and the exact row-axiom audit passed for all
35. The ordered aggregate root theorem compiled with only `propext`,
`Classical.choice`, and `Quot.sound`. The final certificate and protection
theorem use only those same standard axioms; the entry theorem has no axioms.
No forbidden axiom or Lean error appeared.

The exact generated protection source and audit are in
`problems/wolfram-s-combinator/kernel-batches/local-shards/`. At this point
the mapped/unmapped backlog partition was recorded as 31/32; that subtotal is
being reconciled against individual theorem evidence. No CI or remote push
was run. Continue Frontier 14 locally, reuse the caches, and do not start
Frontier 15 or the Minsky dispatcher before 183/183 exact protection theorems
are verified and recorded.

# State — 2026-11-30 UTC — W2-EA — Operand64 Frontier14 proof increment

Locally verified and recorded the exact `f14Operand64_protected` theorem.
Individual protection count is now **119/183**, with 64 remaining. The 44-state
Operand64 root field was split into 44 fixed-first-state Lean modules, each
checking 44² pairs. All rows passed their content-key and exact axiom-log
checks; the ordered aggregate root theorem passed with only
`propext`, `Classical.choice`, and `Quot.sound`. The remaining certificate
fields and exact protection theorem then compiled in the pinned Lean 4.33.1
Nix shell. Certificate and protection use only those three standard axioms;
the entry theorem has no axioms. No forbidden axiom or Lean error was found.

The row cache is under `.workspace/formal-conjectures`; it contains each row's
source, `.olean`, log, and content key, plus the assembled root and final
certificate artifacts. Every row was freshly compiled during this run. Peak
sampled RSS was at most 10.5 GiB per row process; the final certificate peaked
at about 11.3 GiB. Two disjoint serial batches ran concurrently, within the
memory plan. Durable exact source and audit record are in
`problems/wolfram-s-combinator/kernel-batches/local-shards/`.

No CI or remote push was run. Next continue with the mapped Frontier14
residuals, preserving these caches and avoiding Frontier15. The remaining
64 include 32 with Shared117 source and 32 still needing exact tree-to-Lean
mapping; reconcile these counts against the classification ledger before the
next batch. Do not resume the Minsky dispatcher until all 183 exact individual
protection theorems are kernel-verified and recorded.

# State — 2026-11-30 UTC — W2-DZ — first local Frontier14 proof increment

Locally verified and durably recorded the exact `f14BacklogCase89_protected`
theorem. The individual-protection count is now **118/183**, with 65 still
open. The machine-11 certificate, its generic root-field theorem, and the
case-89 entry/protection theorem compiled in the pinned Lean 4.33.1 Nix shell.
Their exact audits are in
`problems/wolfram-s-combinator/kernel-batches/local-shards/FRONTIER14_LOCAL_CASE89_AUDIT.json`:
certificate and protection use only `propext`, `Classical.choice`, and
`Quot.sound`; the entry theorem has no axioms. No forbidden axiom appears.

The root-field proof was split into 49 fixed-first-state modules, each checking
2,401 cases. Rows 0–48 all compiled, were cache-key checked, and passed their
individual axiom audits. The generic root theorem assembled those rows with
the same allowed axiom list. The case-89 certificate module compiled with the
remaining fields decided locally; sampled peak RSS was 13,877,076 KiB. The
two disjoint serial row batches used at most two Lean processes concurrently;
sampled individual row RSS stayed below 12 GiB. `.olean`, logs, and cache keys
remain in `.workspace/formal-conjectures`; tracked scripts, exact source, and
the audit record are in `kernel-batches/local-shards/`.

The count increased by exactly one because this is a complete individual
protection theorem, not just a certificate field. Of the 65 remaining
residuals, 32 map to the existing Shared117 source and 33 still lack an exact
tree-to-Lean target mapping. No CI was run, and no remote push was made. Next,
try the smaller, already mapped `f14Operand64_protected` certificate in an
isolated local module, then continue through mapped targets while preserving
all caches. Keep constructing the 33-target crosswalk from existing artifacts;
do not start Frontier 15. Do not resume the Minsky dispatcher until 183/183
has been kernel-verified and recorded.

# State — 2026-11-30 UTC — W2-DV — cases 74 and 75 kernel verified

## W2-DY — local shared-117 proof-shard pilot

User requested completion of the remaining Frontier 14 protections on this
machine, with bounded RAM and cached results; no CI runs or later leaf-count
frontiers. The audited count remains 117/183, with 66 residual theorems open.
The Shared117 source covers 33 of those 66; the other 33 are not mapped to
that source bundle.

Compiled and cached `Frontier14Machine11.olean` from the shared-117 batch-1
source using the pinned Lean 4.33.1 Nix environment. Split the machine's
ternary root closure condition by its first quantified state and successfully
kernel-compiled rows 0–8 (2,401 pairs per row). Each row audit reports only
`propext`, `Classical.choice`, and `Quot.sound`. A second invocation on row 1
reported `CACHED` and reused its `.olean` and saved audit log. Rows 3–8 took
33–40 seconds each; sampled peak RSS ranged from 8.1 to 11.3 GiB. Pilot
artifacts and idempotent script are under
`kernel-batches/local-shards/`; generated inputs, logs, cache keys, and `.olean`
files are under `.workspace/formal-conjectures`. The first measured slice
used 7.6 GB RSS; a corrected row-1 compile used 11.4 GB RSS. The initial pilot
ran serially; later expansion is capped at two serial batches concurrently.

Correction recorded: the initial pilot generator placed the row value in the
fixed initial state instead of the quantified first argument. Those erroneous
row-1/row-2 trials were discarded and are not used as evidence. Cache key v2
fixes the substitution. The direct finite check of the apparent counterexample
was false, so no certificate defect or counterexample is claimed.

This shard pilot proves no residual protection theorem and does not increase
117/183. It validates one memory-bounded proof decomposition for one field of
one candidate certificate. Remaining root rows 9–48 are being compiled in two
disjoint serial batches (two Lean processes maximum). After they pass, assemble
and verify the full root field, then check the other certificate fields before
counting any of the 33 shared-117 instances. Separately, the read-only backlog
audit confirms those 33 shared117 theorem names and inputs are recoverable in
`Frontier14Shared117.lean.txt`; another 33 residual records in the classification
ledger still lack a mapping to source theorem names, Lean input declarations,
and the required certificate fields. Build that target-to-proof crosswalk
without repeating searches. Preserve the universality pivot and its
Minsky-dispatcher plan; do not resume it until the explicit Frontier 14
milestone is actually verified, as directed. No remote CI was checked or
started in this checkpoint.

## W2-DX — pivot from leaf frontiers to S universality

Owner directive on 2026-11-30 stops exhaustive leaf-count enumeration after the
14-leaf frontier: do not start Frontier 15 or any later n-leaf sweep. The
frontier archive has 183 residual inputs with computational witnesses, of which
117/183 have individual Lean protection theorems; 66 explicit residual proofs
remain. The observation-machine families classify protection certificates,
not executable universal-machine roles. The operational audit and ranked
architecture hypotheses are in
`problems/wolfram-s-combinator/UNIVERSALITY_PIVOT.md`.

First pivot milestone: added `ztower_counter_macro`, formalizing the Zachos
countdown/reset macro with one frozen `S r _` frame per countdown. An isolated
Lean check of the exact theorem and defining relations succeeded;
`#print axioms` reports no dependencies. The full Foundation command reached
the theorem and printed the same axiom result but was interrupted while
processing the existing large axiom audit list; whole-file compilation is not
claimed. A 12-step release Rust trace in `search/examples/zachos_counter.rs`
observed exactly one redex at each step, countdown/reset on the active tower
pair, and accumulating frozen frames. This is a verified counter-like
recurrence and sampled trace, not a conditional selector or universality
result. Primary next action: search for a tower-shape zero/nonzero dispatcher
and test exact reduction paths.

The pre-existing single shared-117 batch-1 CI attempt remains live, but no
research work waits on it; it does not change the pivot or verified count. No
new leaf enumeration or large CI shard was launched.

## W2-DW — isolate shared-117 retries after runner shutdowns

The targeted rerun of shared-117 batches 1–9, run 46272274270 attempt 2,
finished without a new verified proof. Batches 1, 3, 4, 5, 6, and 7 have
captured logs explicitly reporting GitHub runner shutdown and exit code 143;
no Lean error is present in those logs. Batches 2, 8, and 9 were cancelled
before usable verifier output. The preserved batches 10–12 remain the prior
84 audited theorems. The 14-leaf count therefore remains 117/183, with 66
explicit residual proofs outstanding.

To reduce matrix contention, job 142133504059 (batch 1) was rerun alone with
`gh run rerun 46272274270 --job 142133504059`. New job 142192474444 is queued
on the same pinned source commit. Do not count it until its exact theorem axiom
outputs pass the batch inventory and forbidden-axiom audit. The isolated job
has completed dependency setup and its exact-batch Lean verifier is in
progress. Next inspect this single-job attempt; if it completes, archive the
batch and proceed one job at a time through the remaining nine batches. The
wider mathematical gap remains:
these finite residual proofs do not establish the S-combinator conjecture.

Checkpoint poll at 2026-11-30 21:44 UTC: GitHub job 142192474444 remains
`in_progress` on the exact verifier step, after setup completed at 21:25 UTC.
The live log endpoint still reports logs unavailable until completion. This is
not a Lean result and adds no verified theorem. The current count remains
117/183. Next action remains to inspect this same job; do not rerun or count it
while it is live.

The owner has resumed Wolfram S-combinator research. On isolated branch
`research/frontier14-proof-resume`, exact final-only CI run 46497874151 at
source commit `3044b3d3adea0a7976e86544c49bc14bcbe79980` passed both generated
Lean proof modules and their axiom audits. It reused certified machine
artifacts from run 46283958333 and all 512 bounded row/label block proofs from
run 46475772570. `case74_protected` and `case75_protected` each print axioms
`[propext, Classical.choice, Quot.sound]`; neither has forbidden
`sorryAx`, `Lean.ofReduceBool`, or `trustCompiler` dependencies. The generated
Lean source, `.olean`, and logs are preserved in CI artifact
`compact-large-protection-proofs`.

This raises the 14-leaf individual protection count from 115/183 to 117/183;
66 explicit residual proofs remain, and all 183 still have computational
witnesses. Current exact large-proof provenance is in
`problems/wolfram-s-combinator/compact-witnesses/LARGE_KERNEL_BATCH_MANIFEST.json`.
The explicit backlog audit found that shared-117 run 46272274270 at source
`da64198b1017c7a57459288d7dabb8ff0855f7d3` finished only groups 10–12 (84
protection theorems); their artifacts are still available and the committed
axiom archive records all 84. The other nine matrix jobs were cancelled by
GitHub runner shutdown, with no Lean errors in their logs. A targeted rerun of
only those failed/cancelled jobs is now active; batches 10–12 were preserved.
Do not count the remaining 33 explicit instances until the rerun outputs and
axiom logs are audited.
Do not expand to fifteen leaves, claim universality, or treat the standard
classical axioms as an axiom-free theorem.

---

# State — 2026-11-29 UTC — W2-DT — mathematical campaign paused by owner

Owner explicitly paused Wolfram research to migrate Lemora's active computational tooling to Common Lisp. Campaign 4 remains selected but execution_paused=true; do not advance mathematical frontier or launch new proof jobs until migration acceptance and explicit research resumption. Migration branch engineering/common-lisp-migration, planned roadmap research/COMMON_LISP_MIGRATION.md. Preserve Lean/Mathlib, Nix, LaTeX, existing proof results and pinned sources. Manual continuation only, GitHub CI; no browser automation.

Research checkpoint: 183/183 computationally witnessed, 115/183 individually kernel verified, 68 pending (66 explicit and two compressed). The previously launched case74 four-block diagnostic run 46289170548 job 141428584843 completed successfully before pause: 51 s data compile, 41 s four-block proof compile, exact row0/123 axiom-free, label0/159 standard propext/Classical.choice/Quot.sound only. Pinned source 243706395d33b487b36a5a05b9437458eb5d1d3c. Cross-run artifact reuse demonstrated; no full new residual theorem. On resume: stage case74 284 and case75 228 bounded checks with imported verified machine modules, complete aggregation and interrupted explicit groups; preserve prior archive and paper. All research CI relevant to this checkpoint terminal. No new general theorem, merge or external submission.

---

# State — 2026-11-29 UTC — W2-DS — first compressed witness verified

Campaign 4 Wolfram active; explicit manual continuation only, GitHub CI, no browser automation. **115/183 individual residual proofs Lean verified** (114 prior + compressed case14); 68 outstanding (66 explicit, two compact); 183/183 computationally witnessed. Modular case14 run 46283958333 at 6e7458c6be6a3603ab4249d157f67abc38de5f9e completed all 30 jobs successfully. All 195 unique decision rows and 218 exact axiom declarations independently audited, only standard axioms or none. Final job 141426856421 (52 s Lean command) verifies witnessMachine and case14_protected, both [propext, Classical.choice, Quot.sound]. Complete archive FRONTIER14_COMPACT_MODULE_AUDIT_COMPLETE.json commit 83e9f84ba1ff2bb0e6c0674f496dc665ed9fead9, persisted blob 3ec35fe9d603949f9dee068b44bf8e5a6459f818. Partial archive retained.

Staged case74 large-data and four-block diagnostic pilot on compact branch 243706395d33b487b36a5a05b9437458eb5d1d3c, run 46289170548 queued. Reuses pinned successful run 46283958333 compiled artifacts via cross-run download with actions read permission; does not recompute certificate machine. Exact graph/row blobs e607c9e677189e06e999b66e2a8a311730c998d1 and 5f205950128812fe247aa3e30852b42c09c034da reused, verified remotely. Pilot blob b4d12bc2596abac2796193f078ceba7f34f387ea, script cccfc86889798d8b6efa9ccaa42aede76108d919. Tests first/last row blocks 0/123 and label blocks 0/159; data and proof compile timings, exact four axiom names expected. Cross-run artifact retrieval and huge data compilation untested. Do not count pilot as full proof. Inspect pilot, then shard all 284 case74 obligations and 228 case75 obligations as warranted by timings; final proof imports compiled machine, graph, row, and check modules and must pass. Use actual blob IDs rather than stale byte sizes in old shard manifest. Keep original source and proof archives durable; compiled GitHub artifacts have finite retention. Then recover interrupted explicit groups via proven factor/sparse methods and update manuscript (still 114 until next edit). No larger frontier, main merge, general universality result, or external submission.

---

# State — 2026-11-29 UTC — W2-DR — root and head modules complete

Campaign 4 Wolfram active; explicit manual continuation only, GitHub CI, no browser automation. 183/183 computationally witnessed, 114/183 individually kernel verified (66 explicit and three compact pending). Modular case14 run 46283958333 at 6e7458c6be6a3603ab4249d157f67abc38de5f9e: 170/195 exact decision rows verified, root 65/65, head 65/65, arg 40/65. Base and coverage passed. At inspection arg35/45/50 running, arg55/60 queued; no failures. All 191 exact axiom declarations independently matched and standard only/none. Partial audit updated commit e3f9e0214d99632c5f33f805a571ee6c4e70f095, persisted blob bc6e337a6a4eebca39626eaf9561ad7fc51e1d06. Head 65 rows 89s, new root shards 127–182s, argument five-row shards 197–285s measured Lean command. Await final 25 rows and final aggregation; verify exact final witnessMachine and case14_protected axiom outputs before counting a full residual. No new CI launch or redundant retries. After case14 passes reuse certified machine for large cases74/75; inspect sharded proof sources and stage separately. Paper build passed, visual QA pending. No main merge, larger frontier, general universality result or external submission.

---

# State — 2026-11-29 UTC — W2-DQ — modular verification validated

Campaign 4 Wolfram active; explicit manual continuation only, GitHub CI, no browser automation. 183/183 computationally witnessed, 114/183 individually kernel verified (66 explicit and three compact pending). No new full residual proof. Modular case14 run 46283958333 at 6e7458c6be6a3603ab4249d157f67abc38de5f9e: base and coverage modules passed, 11/13 root modules passed (55/195 exact named rows), remaining two root modules and head module running, 13 argument modules queued at inspection. No module failures at inspection. Independently checked all 76 exact axiom declarations from 13 successful jobs (17 base + 4 coverage + 55 rows), only standard axioms or none; compiled module import and artifact transfer demonstrated by successful dependent jobs. Exact partial audit FRONTIER14_COMPACT_MODULE_AUDIT_PARTIAL.json commit e26b71cb4a582d21e02ca7f71dbd2f672e9b6a7d, persisted blob b39c36403c5a814ca6ea6c07e26ee6532477ddac. Measured Lean command 38s base, 140s coverage, 70–160s per five-row root module. Await remaining shards and final module; audit final two names and all 195 rows before counting case14. Preserve partial archive. No new CI launch or redundant retries. Paper build passed but visual QA and typography fixes pending. No main merge, larger frontier, general universality result or external submission.

---

# State — 2026-11-29 UTC — W2-DP — verified row pilots and modular kernel CI

Campaign 4 Wolfram active; explicit manual continuation only, GitHub CI, no browser automation. 183/183 computationally witnessed, 114/183 individually kernel verified (66 explicit and three compact pending). No new full residual proof. All nine concrete pilot rows in run 46282602129 passed, each only propext: root job 141407949331 (rows0/32/64, 90 s total Lean command), head job 141407949134 (same rows, 10 s), arg job 141407949407 (138 s). These are three-row timings including core elaboration, not per-row or complete certificate timing.

Staged modular exact optimized case14 verification on research/frontier14-compact commit 6e7458c6be6a3603ab4249d157f67abc38de5f9e. Directory kernel-batches/compact-modules contains CompactBase (generic framework + exact data + index bound), CompactCoverage (4 signature/coverage lemmas), 27 independent row modules (13 root x5, 1 head x65, 13 arg x5), CompactFinal (28 imports, original aggregation and protection theorem), compile.sh and manifest.json. Manifest blob 0ba242a691c5840383eb513549053614f010b876, final blob 0ba74ef28758cfa79bb746f8edeed182121004d6, workflow blob 6baebc979028b56baa11ac42c642c61058dd8772. Remote manifest confirms all 195 distinct exact named row obligations. Run 46283958333 active: compile base once, upload .olean, 28 coverage/row jobs max parallel 3, then final Lean module imports exact compiled artifacts within same run and audits witnessMachine and case14_protected. Source persisted; actual module import/export setup and full proof are unverified. Inspect base and row jobs, correct build plumbing if needed; do not count pilots or shards as a complete proof. Preserve earlier exact single-file draft and all verified inventories. Paper build passed 31 pages; overfull boxes and visual QA outstanding. No new general theorem, larger frontier, main merge or external submission.

---

# State — 2026-11-29 UTC — W2-DO — isolated proof-row pilot

Campaign 4 Wolfram active; explicit manual continuation only, GitHub CI, no browser automation. 183/183 computationally witnessed, 114/183 individually kernel verified (66 explicit and three compact pending). Optimized case14 run 46280153450 cancelled during Lean, log says operation cancelled, no concrete axiom outputs or reported Lean error; precise cause not established. Shared117 batch7 cancelled, runner shutdown confirmed in log; matrix now terminal with three successes and nine interruptions. Original matrix also terminal. Do not repeat expensive monolithic attempts unchanged.

Created isolated compact-row pilot on research/frontier14-compact commit 3865bb946907d076be9a65b8f4b5764df789bd96, source CompactRowPilot.lean.txt blob c063b43571e63f9dc3a9a3df8ca7f53aaac505fe and workflow frontier14-compact-pilot.yml blob 1d92fc31a6d32fced4efe4743d9d8caf61e04c23, verified remotely. Exact named decision rows 0/32/64 from each of root/head/arg families (9 total), reduced source to data and required functions, three independent CI jobs with max parallel 2, elapsed Lean time and axiom audit. Run 46282602129 queued. Pilot is diagnostic, not a complete certificate proof. Next inspect timings and logs, then design bounded module shards with separately compiled imports and final aggregation, or optimize evaluation if single rows are too slow. Need coverage/signature and residual final certificate checks too. Preserve prior 19-axiom complete optimized draft unchanged.

Updated manuscript build 46280446154 job 141401177918 succeeded, 31 pages. First pass undefined references, second pass completed; several overfull boxes (up to 58.84pt) remain, visual QA outstanding. No new protection proofs, no main merge, general universality result or external submission. Continue formal recovery before expanding frontier.

---

# State — 2026-11-29 UTC — W2-DN — manuscript synchronized

Campaign 4 Wolfram active; manual continuation only, GitHub CI, no browser automation. 183/183 computationally witnessed, 114/183 individually Lean verified (66 explicit and three compact outstanding). No new concrete theorem this turn. Compact optimized case14 run 46280153450 job 141400264589 in progress. Shared117 run 46272274270: 10/11/12 successful, batch7 active, 1–6/8/9 interrupted; logs for 8/9 now independently confirmed runner shutdown. Original matrix terminal. No unchanged retries.

Updated manuscript regular-separators.tex at 7dbe54243873d53766b7ea40d67bf60126bb0fb5, exact persisted blob 532b588801a6e76640b6c1d2d1f46c4bf72452ff: 114 verified/69 pending, exact batch and axiom counts, verified bounded block and root/sparse soundness, mathematical signature argument, independent check counts with explicit distinction from measured runtime. Manuscript build run 46280446154 queued, visual review outstanding. Next inspect concrete optimized case14 and shared batch7, archive any newly verified cases, check paper build, then large cases74/75 and optimized explicit recovery. No larger frontier, main merge, general universality claim or external submission.

---

# State — 2026-11-29 UTC — W2-DM — 114 residual proofs verified and optimized compact CI

Campaign 4 Wolfram active; manual continuation only, GitHub CI, no browser automation. **114/183 individual residual protection theorems kernel verified** (previous 30 + 84 new; 69 pending). Shared117 run 46272274270 head da64198b1017c7a57459288d7dabb8ff0855f7d3: batches 10/11/12 succeeded, jobs 141375617178/141375617246/141375617123, respectively 41/7/36 protection theorems, 87/18/76 axiom lines, exact expected names and only standard axioms or none. No duplicate protection names against prior 30. Exact archive FRONTIER14_KERNEL_VERIFIED114.json commit 20c45ef3dfc42a566b23910defd256550a94ef71, persisted blob a115037e76c0005ee2f4e7013613959a5bf2e6d6. Prior archive retained. Original 63-instance matrix six successes/seven interruptions (33 pending); shared117 84 verified, 33 pending including 4 active batch7, eight interrupted batches1–6/8/9. Three compressed witnesses pending. 183/183 computationally resolved.

**Sparse closure soundness verified** run 46277981703 job 141393477496, all 17 expected axiom declarations standard only/none; headLeft_of_pairs and argEarlier_of_pairs axiom-free. Staged exact optimized case14 draft on compact branch at 78fd67becf395fe27aa9d09b18cb41821f1cd0d9, persisted blob 0811d44c9449c2ab4752c5adbde7f44713001689, run 46280153450 queued. Expect 19 exact axiom names including witnessMachine and case14_protected. Concrete optimized proof not yet compiled. Next inspect its actual logs, fix elaboration/runtime failures, then verify large cases74/75 with bounded blocks. Recover interrupted explicit groups via proven root/sparse methods; retain existing successes, avoid redundant unchanged retries. Update manuscript with 114 count and verified lemmas. No general theorem, main merge, external submission, or larger frontier.

---

# State — 2026-11-29 UTC — W2-DL — axiom-free root factorization and shared-machine audit

Campaign 4 Wolfram active; manual continuation only, GitHub CI, no browser automation. 183/183 residuals computationally witnessed, 30/183 individually Lean kernel verified. **Root factorization soundness verified** run 46277402070 job 141391633375, source c70f5be14d29f47a15ec4f22fc822ce85c3166cf: all 15 expected axiom declarations standard only/none, root_of_representatives axiom-free. Sparse closure generic lemmas staged on compact branch ae9ab47e9bc06cb3e7b18cfffb28ffbebc975bb5, persisted blob 1cc99632464192cf875573988a136a8ce471840d, run 46277981703 active; expect 17 axiom declarations, inspect exact inventory and both new lemmas. Optimized concrete case14 draft remains uncompiled until sparse theorem succeeds.

Independent exact audit of all 25 shared117 certificate machines: FRONTIER14_SHARED117_FACTOR_AUDIT.json commit 9346995168c845172c227b3e94d4808b716687f7, blob e605f5d3ad1803e66b1fefd34ba152136c753cc7, verified persistence. All factored root and sparse closure triples pass: 333,518 root, 25,684 head, 244,075 argument = 603,277 vs 2,373,627 original triple checks (74.58% reduction); additional 22,903 signature pairs and 45,806 pair coverage checks. This is an independent computational audit, not Lean verification or a measured runtime speedup. After successful concrete optimized witness, reuse same method for interrupted shared117 groups; do not blindly re-run old expensive checks.

Shared117 run 46272274270: 1/2/4 cancelled, 3/5/6 failed (5 shutdown confirmed), 7/8/9 active, 10–12 queued. Original 63-instance matrix terminal six successes/seven interruptions, no new instance proof. Next inspect sparse generic CI, stage optimized concrete case14 if passing, address actual elaboration/runtime problems, then cases74/75 and interrupted explicit groups. Preserve successful logs. No main merge, general universality result, external submission, or enlarged frontier.

---

# State — 2026-11-29 UTC — W2-DK — verified block soundness and factored concrete draft

Campaign 4 Wolfram active; manual continuation only, GitHub CI, no browser automation. 183/183 computationally witnessed, 30/183 individually kernel verified. **Block aggregation verified** run 46277002009 job 141390388176 at b2a843740b3d768d22555b9a3691a692f4ffad28: all 14 exact axiom lines standard only/none, checkBlocks128_sound and blockSmoke_all [propext, Quot.sound]; both partial-block controls compiled. Root factor generic lemma staged on compact branch c70f5be14d29f47a15ec4f22fc822ce85c3166cf, run 46277402070 active; expect 15 exact axiom names. Bootstrap on block/factor pushes separately failed HTTP429 download, not Lean proof error.

Sparse closure audit FRONTIER14_COMPACT_SPARSE_CLOSURE.json commit 3bd53e61283940526211b8d314edb23c8469e704, blob 1d79f63cdf8b9fc935550f501d59da7d4aac66e3. All 52 head and 744 argument positive pairs checked against 65 suffix states; 51,740 closure triples instead of 549,250, plus 8,450 pair-coverage checks. Generic sparse soundness draft CompactSparseClosureDraft.lean.txt 16c927dabb2b2a584d0df4e7c08825037dab9988, uncompiled. Concrete CompactParallelCase14FactoredDraft.lean.txt d172256c107f55fd128cad3d69eb9c67edfbcd55, blob fbd28dae1f8a14a3e42a9de5b7511c38f62fd8b4, verified exact persistence. Uses audited 1,531 root representatives and sparse pairs, 195 named decision rows and coverage lemmas; original machine table and certificate/instance suffix unchanged. Draft uncompiled; potential dependent fin_cases/decide elaboration, no measured runtime improvement. First verify root factor generic, then sparse generic, then concrete optimized draft. If necessary split named rows into separate modules, never trust native_decide.

Original matrix 46214233607 now fully terminal, six successes, seven interrupted (batch13 cancelled log unavailable), no new proofs; do not blindly retry slow jobs. Shared117 matrix 46272274270 at check: 1/2/4 cancelled, 3/6 failed, 5/7/8 active, 9–12 queued. Batch6 shutdown confirmed, batch4 log HTTP404. Preserve successes, inspect new logs, develop factored/sparse strategy for interrupted certificates. No larger frontier, main merge, general universality result, or external submission. 

---

# State — 2026-11-29 UTC — W2-DJ — isolate block verification and factor root checks

Campaign 4 Wolfram active; manual continuation only, GitHub CI, no browser automation. 183/183 computationally witnessed; 30/183 individually kernel verified. Compact case14 run 46274089997 cancelled: log explicitly confirms runner shutdown during Lean step, no reported proof error. Original matrix 46214233607 still six successful, six interrupted, batch13 active. Shared117 matrix 46272274270 batches1/2 cancelled (1 shutdown confirmed, 2 log HTTP404), batch3 failed (shutdown), 4/5/6 active, six queued. No additional verified instances.

Isolated bounded block aggregation draft from expensive case14 machine on research/frontier14-compact, commit b2a843740b3d768d22555b9a3691a692f4ffad28, exact persisted blob cce3fe6c1abd1b82b1131038185c2325e917b5f6, new CI run 46277002009 active. Expected 14 axiom names (12 previous reflection + checkBlocks128_sound, blockSmoke_all); check exact output and two partial-block controls. Workflow only checks five core names itself; manually audit all 14 before claiming block proof. Original case14 source preserved on frontier14 and prior compact commit.

Independent factorization audit FRONTIER14_COMPACT_ROOT_FACTOR.json at f6775fc9359c05cb4053a1d2cfe38cc91a6e69dc, persisted blob ce37db7a4228b119849ec3ec33b227a262c21a2a: for fixed z, group x by (op(s0,x),op(x,z)); 1,531 representatives across 65 columns, all 4,225 signatures and 99,515 representative root triples independently checked, vs 274,625 original triples. Exact head/argument relations 52/744 pairs. No runtime improvement measured. Generic dependent-index soundness lemma draft CompactRootFactorDraft.lean.txt 2265ad38a94876d9863c623aa1c515cf0a57ec89, uncompiled. Also tested all 25 shared117 machines against case14 source/goal; none accept. Closure from actual goal state 4 reaches all 64 accepting states, partition refinement remains 65 states, so trivial shrinking of same automaton fails. Next check block CI; stage generic factor lemma and concrete representative tables after block result, consider sparse head/argument closure checks (avoid full cubic implication checks); finish three compressed witnesses, archive matrix successes. Don't blindly rerun interrupted jobs while others active. No new general theorem, external submission, or main merge.

---

# State — 2026-11-29 UTC — W2-DI — interrupted jobs and row-level fallback draft

Campaign 4 Wolfram active; manual continuation only, GitHub CI, no browser automation. Computational census unchanged: all 183 residuals witnessed; 30/183 individually kernel verified, no new successful batch. Original matrix 46214233607 now six success, two failed (8/10), four cancelled (2/5/7/9), one in progress (13). Failed 8/10 and cancelled 5 logs confirm runner shutdown; cancelled 2/7/9 log URLs return HTTP 404, cause not independently established. Shared117 run 46272274270: 1/2/4 in progress, 3 runner shutdown, eight queued. Compact case14 run 46274089997 in progress. No duplicate retries while these attempts remain active.

Prepared and remotely verified uncompiled fallback Frontier14SharedGroup3RowsDraft.lean.txt at d1aa0f09c69ce5c64ce0048d13295068356d992c (blob 28f80da6d7fd590638cb034456ca73390f975648). Group 3 machine10 (40 states): 120 named row decisions, three fin_cases aggregators replacing root/headLeft/argEarlier monolithic decide. Source transformation reversal exactly reproduces original group, original three axiom audit names unchanged. This does not reduce total cubic work; provides separable obligations for later module-level sharding if needed. No compilation, no performance claim, not activated. Wait for current runs; inspect actual errors before choosing fallback, then finish compact block/large case verification as W2-DG. Latest manuscript build 46274401641 passed; visual QA not done. No new general theorem, external submission or main merge.

---

# State — 2026-11-29 UTC — W2-DG — executable Lean reflection verified

Campaign 4 Wolfram active; manual continuation, GitHub CI, no browser automation. Complete staged Rust census: 6,317,434 exposed + 372,956 protected + 0 unknown = 6,690,390 divergent fourteen-leaf markings. All 183 original residuals individually witnessed (180 contextual paths, 3 compressed development circuits); Rust compact run 46219226137 passed all three and 27 rejection controls. 30/183 original residuals individually Lean verified, exact archive b8c5d589212a30fe54ab009993761fab4fc1d5b9. Original matrix 46214233607 retry: 8/10 failed again on runner shutdown, 2/5/7/9 active, 13 completing as of inspection, six prior successes retained. Shared117 matrix 46272274270 batch 3 shutdown, 1/2/4 active, others queued. Do not retry until current attempts finish. No new original instance counted this turn.

**Generic executable reflection passed** run 46272218087 job 141375451412, source 0f58fe2052e3ad7e3badd629033541c129746e06, all 12 exact axiom declarations only standard axioms or none, six malformed-certificate rejection propositions passed. Smoke not one of 183. Actual smallest 65-state compressed witness case14 staged on research/frontier14-compact commit 0866cc626fe3fd58827487ec130f7d43e92aa398, run 46274089997 job 141381295127 active; synchronized draft eaa1ab230f3a947b697a900dad81f17625aa9ee7. Check all 14 axiom lines (including witnessMachine and case14_protected) and actual outcome; no concrete compressed Lean claim yet. Potential 65-state finite decision cost/runner shutdown; if fails optimize/split machine obligations instead of unchanged retries.

Large cases 74/75 sharded drafts generated, not staged or Lean compiled: CompactParallelBlockDraft.lean.txt d9608d376a6afd703d2b40e98b2d28bc23702ee2 provides 128-entry range aggregation, partial-block smoke and rejection tests. Six graph/row/proof source shards under compact-witnesses; manifest LEAN_SHARD_MANIFEST.json 941b0e79bffb3fc71f6f821487e13b623f7b3351, independent exact persisted source audit LEAN_SHARD_AUDIT.json f2228679922936aacb79cc589de7c4bd3a72d3c1. 256-entry data arrays, 128-entry checks, 36,899 nodes and 28,429 proof rows in both cases, 512 bounded proof obligations. All data, finite labels, local row parameters, chain and block coverage matched original records. No Lean verification; after case14 succeeds stage and verify block lemma then cases individually, monitor kernel cost, never unfold huge term trees. Manuscript updated 157a1715b8442a182432f0d4e7161306de7e94a5 (build and visual inspection pending); research notes 4ea0b3ee75a1fa5652917352bcec4b10ce08e550. Next check current jobs, actual case14, block lemma and large fixtures, remaining matrix checks and paper. No larger frontier, no general universality/decidability or verified Left to Solve submission. Main unchanged.

---

# State — 2026-11-29 UTC — W2-DF — 30 kernel proofs and verified Rust compact circuits

Campaign 4 Wolfram active; explicit manual continuation only, GitHub CI, no browser automation. Complete staged Rust census 6,317,434 exposed + 372,956 protected + 0 unknown = 6,690,390 divergent 14-leaf origin markings. All 183 original residuals individually witnessed (180 contextual, 3 compact). Original matrix 46214233607 completed 6 successful batches 1/3/4/6/11/12, 30/183 instance proofs (added suffix51–58 and prefix59–60), 70 exact axiom lines standard only, durable archive FRONTIER14_KERNEL_VERIFIED30.json b8c5d589212a30fe54ab009993761fab4fc1d5b9. Other 7 jobs failed/cancelled; 2/5/7/8/10/13 shutdown/cancellation confirmed, 9 cancelled log unavailable (HTTP404). Requested failed-only rerun, confirmed and observed 7 restarted/queued jobs, 6 prior successes retained. No duplicate retry while running.

Rust compact CI 46219226137 job 141210021862 exact source 74dfebff72d7bdf1f0d5a95ff42866e306ce93f4 passed final19 hits=19 and all 3 compressed witnesses (14/20461/16438 DAG nodes, 8/15826/12603 parallel rows, 1/25/25 rounds) including 27 rejection controls. Generic Lean soundness already verified 46221388724. Reflection smoke 46221991589 failed elaboration (ValidRow match under let, missing final rfl, acceptance instance); corrected source 0f58fe2052e3ad7e3badd629033541c129746e06, rerun 46272218087 active. Synchronized reflection/smoke drafts 9af75cbfd7e5aaf6d4b88641124de773299a773c and ff49b5a3094b646c11203b66f180f665a15496eb. Next inspect exact 12 axiom lines and negative controls; then stage actual 65-state case14, and after success large sharded arrays. No compressed concrete Lean theorem yet.

Shared117 matrix activated on research/frontier14-shared117, base 6489f3b80af33eba988dd21340622d78145f78c6; payload c2fc3d08290ebe8d2c3a12c2fdcfd700e1b172e8, expected inventory ddf21563054df6c75143992a8e506346e6be7158, workflow da64198b1017c7a57459288d7dabb8ff0855f7d3, run 46272274270 queued. 25 shared machines, 117 instances, 259 exact axiom names, max parallel 3. Current count 30 verified, 150 explicit drafts in two matrices, 3 compact instances pending. Notes FRONTIER14.md 74f987a2aaaaca71cce2bbcd648422e2979f73ae. Latest manuscript 4372bb38db40f009c1caf568707483a09362d8e1 needs refreshed 30-proof count, verified generic soundness and Rust compact checker, build and visual review after formalization. No larger frontier; no general universality, general decidability, novelty, prize or verified external submission. Main unchanged.

---

# State — 2026-11-29 UTC — W2-DE — verified generic compact proof soundness

Campaign 4 Wolfram active; manual explicit continuation only, GitHub CI, no browser automation. Complete staged Rust census 6,317,434 exposed + 372,956 protected + 0 unknown = 6,690,390 divergent fourteen-leaf markings. All 183 original residuals individually witnessed (180 contextual paths, 3 compact development graphs). Matrix 46214233607 still 20/183 individually kernel verified (batches 1/3/4/6, 40 exact axiom lines [propext]); 2/5 runner shutdown; 7/8 running; others queued at last inspection. No new concrete original instance verified in W2-DE.

**Generic compact soundness verified:** run 46221388724 job 141216655621, exact source c881faf1909aa0fa0d6da154f1a2c3128588b87f succeeded. Five exact axiom lines local_sound, circuit_sound, labels_sound, chain_sound, accepted_chain_protected use only propext/Classical.choice/Quot.sound (no sorryAx or native axioms). This proves general graph/inference/label/chain soundness, not the new executable checker or three concrete witnesses. Seven-state marked-tree smoke fixture CompactParallelSmokeDraft.lean.txt 508eb9a3b23cee6a4ec1b4aef84f795ad6ed97e7, 10 graph nodes, 5 proof rows, zero audited crossings, 6 Lean rejection controls. Combined verified generic source + reflection draft + smoke staged on research/frontier14-compact at 3352e8da83556f719c1fa8588eb89046dc9f4e46, run 46221991589 queued. Next inspect all 12 exact axiom lines and six controls; after successful reflection/smoke stage actual 65-state case14 draft b86dc6af86c5952b7730a2a332283ebf4389ed9c, then larger sharded arrays. Smoke is not one of 183. Rust compact run 46219226137 queued. Do not duplicate retries while queued.

Shared117 source d81380f0f7f656ac5e728abd6fbedf08db9026b1 removes 4 duplicate axiom print commands, manifest 6b24649ca23d8393ea445eede25cf125dd0a9e0e. All 25 machine + 117 entry/protection pairs = 259 unique expected axiom names checked against exact source selections in 12 batches. FRONTIER14_SHARED117_EXPECTED.json c22855d710a7c131930a1b979ef55944d1910853, workflow draft Frontier14Shared117Workflow.yml.txt 8809a7108dff769c15ff97f8ad5778703e3bd113. Not activated; install on separate shared117 branch after current matrix drains; max parallel 3; exact inventory and forbidden-axiom guards. Notes FRONTIER14.md 3e070de643cdc7b18633c61d16bf817bac39db67. Latest manuscript 4372bb38db40f009c1caf568707483a09362d8e1 needs refreshed count/generic compact result and build/visual QA after formal verification. Next check queued results, fix actual failures, complete compact instances and stage shared117. No larger frontier; no general universality/decidability or verified Left to Solve submission. Main unchanged.

---

# State — 2026-11-29 UTC — W2-DD — 20 kernel proofs and grouped explicit proofs

Campaign 4 Wolfram active; explicit manual continuation only, GitHub CI, no browser automation. Complete staged Rust census 6,317,434 exposed + 372,956 protected + 0 unknown = 6,690,390 divergent 14-leaf markings (combined run 46217682665 passed). 183 original residuals individually witnessed (180 concrete paths + 3 compressed developments). Matrix 46214233607 batches 1/3/4/6 succeeded; batch 6 job 141194534768 adds f14Direct26–30, ten exact axiom lines [propext]. Total 20/183 individually kernel verified (40 exact axiom lines), 160 remaining explicit drafts and 3 compressed cases. Batches 2/5 runner shutdown, batch 7 active, remaining queued at inspection; wait for complete matrix before retrying failed jobs and preserve successful logs.

Generic compact soundness run 46218860969 failed elaboration (job 141208917001): root pattern s shadowed opened Term.s; nonempty list chain endpoint did not simplify. labels_sound alone emitted [propext, Classical.choice, Quot.sound], dependent failed declarations had sorryAx, so no complete generic verifier claim. Fixed source c881faf1909aa0fa0d6da154f1a2c3128588b87f on research/frontier14-compact, rerun 46221388724 queued; synchronized main research draft ea64ddaf8cff872f9627bc4379ed5e7e2593c6c5. Compact Rust exact source 74dfebff72d7bdf1f0d5a95ff42866e306ce93f4 run 46219226137 queued. Reflection and case14 drafts (42600f54deafd1a0de97c3383d38af21c698dd10, b86dc6af86c5952b7730a2a332283ebf4389ed9c) not yet compiled or staged; after generic proof success stage reflection and actual case14, fix errors before sharding huge arrays.

Remaining 117 explicit theorem drafts grouped by actual certificate references, four duplicate operand machine bodies eliminated. Corrected source Frontier14Shared117.lean.txt e415f412222c3eb1a96a02a0ac6f02e4535c5 (initial adjacency grouping incorrect for three typed instances, audit caught, corrected); manifest FRONTIER14_SHARED117_MANIFEST.json a115f98f51e78e8af08f423bff78b73e3e421f10. Independent audit checked all 117 original inputs and machine bindings, one certificate per group, unique names; all passed. 25 groups, 12 planned batches FRONTIER14_SHARED117_BATCH_PLAN.json 12a0f305ead014e56f82ef4565cf8ed78208f348, state count cubed proxy, max parallel 3 recommended. Not yet submitted to CI; after matrix backlog drains, stage separate shared branch, select exact group IDs, check expected axiom names and counts. Detailed notes FRONTIER14.md 1ba644eae3d76b956eceb7973636426f1a5b6a89. Latest manuscript 4372bb38db40f009c1caf568707483a09362d8e1 needs refreshed kernel count and build/visual QA after verification. Next inspect queued exact CI logs, finish compact reflection and case14, stage remaining proof groups. No larger leaf frontier, no general universality/decidability or verified external submission. Main unchanged.

---

# State — 2026-11-29 UTC — W2-DC — 15 kernel proofs and compact reflection integration

Campaign 4 Wolfram active; explicit manual continuation only, GitHub CI, no browser automation. Complete staged Rust census 6,317,434 exposed + 372,956 protected + 0 unknown = 6,690,390 divergent 14-leaf origin markings (combined CI 46217682665 passed). All 183 original residuals have individual witnesses: 180 concrete paths + 3 compact development DAGs. Matrix 46214233607 batches 1/3/4 succeeded, jobs 141194534772/141194534730/141194534776, 30 exact axiom lines all [propext], f14Direct1–5 and 11–20. 15/183 individually kernel verified; 165 other explicit drafts and 3 compressed instances pending. Batches 2/5 interrupted by runner shutdown, batch 6 executing, rest queued last inspection. Generic compact soundness CI 46218860969 queued; do not duplicate retries before reading results.

W2-DC executable Rust verifier: compact-witnesses/machine.tsv and case14/74/75.tsv exact DAG/parallel circuit/finite label exports, commits cba1d82208ee68f5667e204f54f3080e2c6f1e95, a7c9348e945e1b69a930762e76d5babb5583eece, 9a28af7008a5ab1a1c9bf9ea31250abdc0ec6a41, 2b9087388f41c9ed03a22f8088a178c2d0466d2e. search/src/compact.rs 8d6f49ef3c6ac2a0f72f63ebc98114eff156c8f4 verifies actual machine audit, DAG topology, local labels, exact original small input, all parallel rows, connected chain and accepting goal, nine negative controls per instance. Final integrated source 74dfebff72d7bdf1f0d5a95ff42866e306ce93f4, CI 46219226137 queued; compile/runtime pending. Earlier intermediate commits caused separate queued runs; verify final source, no duplicate reruns. Independent JS proof-circuit audit already passed 28,437 local rows (8/15826/12603) in W2-DB.

Formal reflection draft CompactParallelReflectionDraft.lean.txt 42600f54deafd1a0de97c3383d38af21c698dd10: executable finite row/label/range/chain predicates, soundness and reflected_protection. Actual smallest case14 draft CompactParallelCase14Draft.lean.txt b86dc6af86c5952b7730a2a332283ebf4389ed9c: 65-state table, first-coordinate split decide obligations, exact 14-node/8-row fixture and input denotation proof, negative tests. Neither staged in compact CI nor compiled; wait for generic CompactParallelDraft.lean.txt soundness run 46218860969, then fix generic errors, stage reflection + smallest real test, only after success generate sharded larger arrays and bounded range proofs. Never unfold large trees. Exact notes FRONTIER14.md 3f0bfd59c14b9360c90a6f3733141a0119770455. Manuscript regular-separators.tex 4372bb38db40f009c1caf568707483a09362d8e1 updated completed Rust census, 15 Lean theorems, compact circuit design and external controller scope; latest build/visual review pending. Prior related-work review CONTROLLER_AUDIT.md 8dadfe03212daac4d0f7dee11ead668d54a9a1fa. Next inspect actual CI logs, verify generic reflection and case14, complete other theorem groups, update manuscript. No larger leaf frontier yet, no verified Left to Solve target or submission, no claim general universality, novelty, or exhaustive kernel proof. Main unchanged.

---

# State — 2026-11-29 UTC — W2-DB — complete Rust replay and external source audit

Campaign 4 Wolfram active; explicit manual continuation only, GitHub CI, no browser automation. Confirmed staged Rust computational census: 6,317,434 exposed + 372,956 protected + 0 unknown = 6,690,390 divergent fourteen-leaf single-origin markings. Combined corrected run 46217682665 job 141205355494, exact source fe4ecd090055eba12a9655921bf4ace32b25e62d, passed in 0.05s (19 hits, all eight raw/quotient exact audits, 19 witness exports). All 183 original residuals have individual witnesses (180 explicit paths and 3 compressed developments). No general universality/decidability or exhaustive Lean theorem claim. Matrix 46214233607 batch 3 job 141194534730 passed, f14Direct11–15 certificates and protection theorems ten axiom lines all [propext]. Five new kernel-verified instance theorems, 175 other explicit instances remain draft/unverified; 3 compressed instances require formal checker. Batches 2/5 runner shutdown, remaining active/queued; inspect exact logs before retry. 

New compact proof circuits for development cases 14/74/75: 8/15826/12603 rows, each records local S/H/app/root parallel inference and earlier premise row IDs, with exact round-root chains; independent shape/dependency checker passed all. FRONTIER14_PARALLEL_PROOF_CIRCUITS.json cb1c9d7bb952f24b2fa9cc71278a6147fa53cb2d; audit 21b067e17b153a9637db3ae78f28dc70df3997a9. Generic Lean draft CompactParallelDraft.lean.txt 4e39a204799f17d61a8815d8f6afcc1a6bb68720 defines well-founded graph denotation, valid local inference, prefix-induction soundness, label soundness and chain protection. Isolated branch research/frontier14-compact, source 4a4f9a2c9b6616f4b7c722c5a622c599ddf412d4, CI workflow c344c15df1eda78770b4a141735debfb6f762265, run 46218860969 queued. Draft uncompiled; next check generic proof, implement executable index checker, concrete proof arrays/labels, reflection and malformed-certificate rejection controls. Never unfold huge trees in decide.

User-provided related work: Forage409 same pinned fd31dfb0f018e41fef08f6d5ddef6344a10d29b1; new cstrawberry/predictive-universe companion pinned 47edfaa400209dee85837e032dec0620915004e5, RootResetHeadline and Appendix F autonomous/decidable-path obstructions particularly relevant; Waldmann 1998 DOI 10.1007/BFb0052367, extended 2000 DOI 10.1006/inco.2000.2874. Related-work hypothesis mapping and links CONTROLLER_AUDIT.md 8dadfe03212daac4d0f7dee11ead668d54a9a1fa. Selected-controller universality is not automatically intrinsic; no independent external Lean replay or sponsor adjudication; don't claim false or invalid. Appendix F suggests separate all-maximal-path exactness track, alongside current unrestricted existential and ordinary fixed-order strategies; don't conflate marked-origin protection with arbitrary regular event. Research notes FRONTIER14.md bf60c5ff6bea32ef4786ff8fc3677973a8c8c426. Next finish compact verifier, remaining instance checks, update manuscript with final Rust census and five kernel proofs, review prior work hypotheses before further leaf enumeration. Prior manuscript build 46216915162 passed, latest source e47ae248556fb524d29ef6da3c89cb2b1f466673 still needs status refresh and latest build inspection. No verified Left to Solve target/lease/submission. Main unchanged.

---

# State — 2026-11-29 UTC — W2-DA — complete individual witness extraction

Campaign 4 Wolfram active; manual explicit continuation only, GitHub CI, no browser automation. Independent candidate complete accounting 6,317,434 exposed + 372,956 protected + 0 unknown = 6,690,390 divergent 14-leaf markings. Rust-confirmed accounting now 6,317,434 exposed + 372,944 protected + 12 unknown (seven-case replay 46215191603 passed). Combined replay 46216449533 failed compile E0308 (tuple reference mismatch), fixed fe4ecd090055eba12a9655921bf4ace32b25e62d, rerun 46217682665 queued at last inspection. 63-instance Lean matrix 46214233607 started; batch 2 runner shutdown, no proof error reported, other batches pending; no new kernel proofs confirmed. Prior manuscript build 46216915162 success; updated source still uncompiled/uninspected.

All 183 original residuals now have individually exported exact machine/witness records (180 concrete contextual sequences, 3 compact development sequences). Ledger 6f09c61397dcca7e6b49f70ca7a8805429ab0499. 98 missing contextual witnesses recovered and re-audited against 17 exact minimized machines: FRONTIER14_BACKLOG98_CHECKED.json b70f59f950fa0405677e43718e8faa121d53ff1f; 98 Lean drafts sharing 17 machines, Frontier14BacklogDraft.lean.txt 7c6e9256e0fcbd20c436fdeedccbc5e9779f83b5. Combined with previous 82 drafts, 180 instances prepared, only 63 staged in matrix; all await kernel confirmation. Last 3 backlog lines 14/74/75 use independently reconstructed 65-state Comp(T14-extended-unified) certificate (52 head/744 argument pairs, zero crossings), exact symbolic complete-development DAG roots at 1/25/25 rounds, FRONTIER14_BACKLOG_DEVELOPMENT.json 71cbdfbc8160f6695c104d89a80b513edd047a57. Independently replayed topologically ordered graphs and exact accepting evaluations; audit file 8ad0a3f2731f87e4085b62bbf44288d5b522e196. Line 14 16 leaves, 14 nodes; lines 74/75 exact unfolded count 89/78 digits, 20461/16438 DAG nodes. Do not unfold in Lean: implement/check compact DAG semantics, development relation and finite automaton evaluation with general soundness theorem and three exact witnesses. Earlier entryLeaves cap is not exact; audit file decimal counts authoritative. Detailed notes FRONTIER14.md cfb4a830d03cd986f6d250e128ae2589cb485b41; manuscript updated e47ae248556fb524d29ef6da3c89cb2b1f466673. Next check Rust and matrix actual logs, formal compact DAG checker, stage remaining proof groups only after matrix core verified, compile and visually inspect manuscript. Do not increase leaf frontier before verification/review. No general universality/decidability, novelty, prize or official Left to Solve submission claim. Main unchanged.

---

# State — 2026-11-29 UTC — W2-CZ — consolidated candidate fourteen-leaf result

Campaign 4 Wolfram active; manual explicit continuation only, GitHub CI, no browser automation. Complete independently audited candidate accounting: 6,317,434 exposed + 372,956 protected + 0 unknown = 6,690,390 divergent fourteen-leaf single-origin markings. Last completed Rust-replayed accounting 6,317,434 exposed + 372,937 protected + 19 unknown. Combined Rust CI 46216449533 and replacement 63-proof Lean matrix 46214233607 remain queued as of last check; earlier seven-case replay 46215191603 also queued at inspection. No new Lean checks confirmed. Both monolithic jobs previously interrupted by runner shutdown. Do not duplicate queued runs or expand to fifteen leaves.

W2-CZ: exact nested-set reconciliation of all 183 original residuals: 86+13+19+24+15+2+5+7+7+5=183 distinct classifications. 82 individual machine/path records, 101 earlier Rust-replay-only records lacking individual witness exports. Ledger FRONTIER14_CLASSIFICATION_LEDGER.json commit e11c04ed0a5d1517117a7c4ddfdba74e8180d5d8, exact 101-case extraction backlog FRONTIER14_PROOF_BACKLOG101.tsv commit b495f2fa0104b621726d2b6f142620e9ccffd930. Remaining 12 proof drafts generated and independently checked against five shared finite machines; Frontier14TypedDraft.lean.txt commit 069cf5fddb71dd35053e3bd40ea81644f3603587. All 82 exported records have Lean drafts; only 63 in queued matrix, 19 further drafts not yet staged there. Manuscript paper/regular-separators.tex commit fef587188db6583b6d7652c8597f13cf76e3876f includes complete candidate accounting, disjoint increment table, typed grammar, greatest abstract safety predicate and explicit limitations; not yet compiled or visually inspected. Research notes FRONTIER14.md commit ddce6fa72dc6191062b5a601b3db894b6b46efa7. Next inspect exact queued jobs, then extract individual witness tables/paths for 101 backlog (86 initial extensions, 13 lifts, 2 tower/shield), finish verification, integrate proof declarations, compile paper. For reachable positives preserve actual finite path provenance rather than only booleans; shared-development positives may need compact parallel-development witnesses. Do not claim all 183 Lean verified, general decidability, universality, novelty, or prize. No verified Left to Solve target/lease/submission. Main unchanged.

---

# State — 2026-11-29 UTC — W2-CY — zero candidate residuals

Campaign 4 Wolfram active, explicit manual continuation only, GitHub CI, no browser automation. Major milestone: every one of the last 19 Rust-confirmed residuals now has independently audited computational protection certificate and exact concrete entry witness. Candidate complete accounting 6,317,434 exposed + 372,956 protected + 0 unknown = 6,690,390 divergent fourteen-leaf origin markings. Historical Rust-replayed accounting remains 6,317,434 exposed + 372,937 protected + 19 unknown until combined CI passes. Do not claim full Wolfram universality or general protection decidability. Eight distinct minimized automata cover all 19, full exact observation closure recomputed over all states and all witnesses replayed, depth <=5. Consolidated exact records FRONTIER14_FINAL19_CERTIFICATES.json commit ca4a815a9738af70041280b271357b081cc9551d.

W2-CX: 7 additional protections among 12 prospective residuals (6 short-exit with typed R/C, 1 four-layer tower), exact FRONTIER14_TYPED7.json commit c3726397067b44a0d5aea8e51658aac6aa6fca9a. W2-CY: all remaining five solved by two-layer typed recurrence, 48 raw/26 quotient states, exact FRONTIER14_TYPED_FINAL5.json commit d13ed091362ebdb80d3ef7749a7e93e1e67b6835. Complete grammar specifications and results in FRONTIER14.md commit 21127dc40cd26c4fac4898ee55be3fc36e4ad216. Combined Rust replay source ad6088056b995ee8182cf2957e7566c6138b40d3 run 46216449533 queued; requires all 19 hits, exact raw/quotient audits, exports paths and tables. Earlier frozen-exit run 46214426510 passed with no hits (11 raw, 9 products, 2 caps); earlier seven-case run 46215191603 still queued at inspection, 63-proof matrix 46214233607 queued. Runner backlog persists. No new Lean kernel verification. Seven earlier pure-operand drafts saved; remaining 12 still need Lean declarations, then full manuscript consolidation and review of all fourteen-leaf classification proofs. Do NOT begin a larger leaf frontier before validating complete result, resolving formalization and consolidating manuscript; avoid duplicate CI retries. No verified Left to Solve registered target/lease/submission. Main unchanged.

---

# State — 2026-11-29 UTC — W2-CW

Campaign 4 Wolfram active, manual explicit continuation only, GitHub CI, no browser automation. Confirmed Rust-replayed accounting 6,317,434 exposed + 372,937 computationally certified + 19 unknown = 6,690,390. New independent exact finite audits and concrete entry paths support 7 additional protections, prospective 372,944 protected and 12 unknown; keep Rust-confirmed count separate until replay. Three new machines with zero accepting bad-head states and zero head/argument crossings: raw states 82/121/37, quotient 44/35/19. Key grammar G ::= (S G) Pure (not unrestricted G Pure), plus full opaque P G K pre-exit phases for two long exits. Seven original RESIDUAL19 line IDs 1,2,3,16,17,18,19, entry depths 0,0,0,2,1,3,4. Last two found via bounded contextual BFS and explicitly replayed. All seven exact records FRONTIER14_PURE_OPERAND7.json commit 1157e4753d1e4cfa951a8f2be520705cead7943a; prospective 12 remaining FRONTIER14_RESIDUAL12_CANDIDATE.txt commit ee9951c6ea61d715360cb4c2772a294bce0f6d2c; seven Lean drafts Frontier14OperandDraft.lean.txt commit aa3fa9c5a12035938abb2f052265f1ebc31d3b74 (independent finite closure and path replay checked again; not Lean checked). Detailed results FRONTIER14.md commit b8e37f8b2062f0c78c39b5df760c584146fef512.

Rust replay source 6fa2bd8ffc3f7fd6a45d4d6e2823e64339bef6ba run 46215191603 queued; earlier five-hit source e5b8021f076630fad98e83daa3974074c3a485bd run 46215040733 queued; earlier frozen-exit partition run 46214426510 queued. Both monolithic Lean jobs 46212089725 and 46213061748 failed on runner shutdown, neither emitted new f14 proof axioms, Rust verifiers passed. Replacement matrix of 63 declarations, run 46214233607, all 13 jobs queued at last inspection. Seven additional draft proofs make 70 prepared total (not all on matrix yet). Main unchanged. Next check queued CI and actual logs, avoid duplicate retries, reconcile exact results, integrate seven proofs only after matrix core is verified. Mathematical next target: remaining shorter D macro exits P=((SS)S), P=((SS)S)(S(SS)), P=((S(SS))S)(SS) and head-equivalent forms. Do not widen G with frozen K or arbitrary Pure suffix unsafely. No general universality claim; no verified Left to Solve target/lease/submission.

---

# State — 2026-11-29 UTC — W2-CV

Campaign 4 Wolfram active; manual explicit continuation, GitHub CI, no browser automation. Confirmed 14-leaf accounting unchanged: 6,317,434 exposed, 372,937 computationally certified protected, 19 unknown (6,690,390 total). Exact remaining cases FRONTIER14_RESIDUAL19.txt commit 24b8dbe3ee80a1fce286a4d6b974956f78aee9eb.

Original 43-proof run 46212089725 job 141187839908 failed on runner shutdown/cancellation, no theorem error reported, no new axiom output; Rust verifier passed. 15-proof run 46213061748 still executing Lean at last check. New branch research/frontier14-kernel-batches based on main: general core extracted verbatim from Foundation.lean (d745bbb0943b2e3141eac7a7e74cc6fc63affe5f), all 63 proof declarations and axiom commands grouped (2b0ee2e2c583c468e99b764e0ee15bae3b15055b), matrix workflow 6489f3b80af33eba988dd21340622d78145f78c6. CI 46214233607 queued; 13 independent five-proof batches (last three), max parallel 5. Check core compile and all new axiom outputs; no new Lean verification claim. Main unchanged.

W2-CV computational source c4272f5607333c9f103cd661aa397e20185a082c tests full opaque P G K exit patterns and argument subpatterns as state flags, pure head-normal P variants, exact greatest observation-safe accepting set, and product with finite head/arity/payload partition. K cannot safely be included in G because (S H)G applied to another argument exposes H. CI 46214426510 queued. New independent JS exact hash-consed observation graph diagnostic with 61 distinct previously audited instance machines, 12k observation / 70k DAG / 1500 arity caps: all 19 unknown, no exposure witness; 17 observation-limited, cases 3 and 17 DAG-limited (820/823 processed, max observed spine arity 329 versus 20–49 elsewhere). Durable output FRONTIER14_DAG_DIAGNOSTIC.json commit 8044f65326786272f225f6f0a0f8f1e0343e374f; details and caveats FRONTIER14.md commit 9f9d1658f06844d835832bd3c40c6eef1ba8c31e. Next check both new CI runs and old 15-proof run; preserve any exact results. If no additional hits, prioritize genuinely separate active/frozen payload classes and unbounded suffix-list recurrence for cases 3/17; avoid unchanged bounded scans. No general universality claim or verified Left to Solve target/lease/submission.

---

# State — 2026-11-29 UTC — W2-CU

Campaign 4 Wolfram active; manual explicit continuation only, GitHub CI, no browser auto-continuation. Fourteen-leaf frontier: 6,317,434 exposed, 372,937 computationally certified protected, **19 unknown** (6,690,390 total). W2-CU independently audited pure-prefix recurrence grammars in JS and confirmed exact Rust CI 46213441237 job 141192041396, source d56487b18b776e8fd4d50f2a4d6f7f116971a853: five additional hits (24 -> 19), all four raw partitions and quotients pass observation audit. Raw states 65/71/76/81; minimized per-hit states 26/28/29/31/31; entry depths 4/4/4/4/5.

Generalized analytical lemma: if pure Q head-reduces to S((SS)T)V for arbitrary pure T,V, then L0 Q(S H) is permanently protected, L0=S(SS)S. Mutually inductive G/J/O closure proof in FRONTIER14.md commit 73af5b5ace6b57df43f5635099fa3d4ee67a35d8; corrected explicit opaque macro exit Z R ((T Z)R), R=V Z. Analytical proof not yet Lean formalized, no external novelty claim. Exact 19 residuals FRONTIER14_RESIDUAL19.txt commit 24b8dbe3ee80a1fce286a4d6b974956f78aee9eb; five exact certificates and witnesses FRONTIER14_PURE_PREFIX5.json commit 684775e8a73acacf9fc59c5f8eba76db6bb22d45; independently rechecked all five tables and paths, generated five Lean drafts Frontier14PrefixDraft.lean.txt commit 7d6c923ae796171d1831bd7863fc4708955c2031. Full verified result FRONTIER14.md commit 2aaf0b34abe9f2c2a81f69397ffe406161445ff0.

Parallel formalization: research/frontier14-kernel43 run 46212089725 and research/frontier14-kernel15 run 46213061748 both still executing Lean; Rust verifiers passed. 43+15+5 proof declarations/drafts, none of those new 14-leaf instances yet confirmed by Lean. Next inspect both runs, verify all axiom lines, integrate successful branches and stage five new proofs. Next math target: analyze the remaining D macro exits that consume K and nested-shield S(S D) variants; avoid repeating unchanged negative closure experiments. No exact Left to Solve target/lease or submission; no general pure-S universality result.

---

# State — 2026-11-29 UTC — W2-CT

Campaign 4 Wolfram active, explicit manual continuation only, GitHub CI. Current 14-leaf accounting unchanged: 6,317,434 exposed, 372,932 computationally certified protected, 24 unknown (6,690,390 total). W2-CR run 46212608913 job 141189456875 on 82bd018649dc1e33a5d99c463a510c2d24f28842 passed: 144 distinct audited compositional closures, no hits. W2-CS run 46213000586 job 141190672614 on dc2520b3231cd2bfb9ab66f19d693e366fb098be passed: exact greatest observation-safe accepting set by reverse reachability from bad-head states, 11 raw partitions + 13 products, 21 distinct audited minimized kernels, zero hits. Do not rerun unchanged. Both negative results are abstraction-relative.

Pure-subterm bounded reduction of 24 templates yields 16 distinct common descendants, so at most 16 independent obligations; six nontrivial groups {4,8}, {5,6,9,10}, {12,14}, {13,15}, {20,21}, {23,24}. Five individual paths capped; all paths are finite, including capped endpoints, not a normality theorem. Exact records FRONTIER14_RESIDUAL24_PURE_NORMAL.json commit 075c4645cedeea110acbf8828a032cd044bc519b. Documentation FRONTIER14.md commit fa278924d6cc47fcd696fe2db31cc6f9a6436137. Next research: derive a new pure-prefix recurrence invariant for representatives 17–21 (L0 Q (S H), fourth/fifth share a one-step descendant) and analyze full macro exits that consume K; no indefinite cap increases.

Formal verification in parallel: research/frontier14-kernel43 source 3cc071da25a59fdbff305c52bc45f9a5ece65334 run 46212089725, Rust success, Lean still executing; independent research/frontier14-kernel15 source a1aafc1896e9e7f2235725e0d741c3d15e8873e3 run 46213061748 pending, 15 exact witnessed suffix proofs, 45 new axiom outputs expected. Check both exact runs and all expected axiom declarations, integrate after verified; no new kernel theorem claim now. No exact Left to Solve target/lease, no submission; no general universality claim.

---

# State — 2026-11-29 UTC — W2-CR

Campaign 4 Wolfram active; manual explicit continuation only, GitHub CI, no browser auto-continuation. User requested larger useful work batches. Verified 65 -> 41 -> 26 -> 24 unknown in this turn (41 additional computational protections). Current accounting: 6,317,434 exposed, 372,932 computationally certified, 24 unknown of 6,690,390 divergent 14-leaf markings. No general pure-S universality claim and no exact Left to Solve registered target/lease; no submission.

W2-CO run 46211183936 succeeded with 24 direct hits; W2-CP run 46212157273 on 706a04c89de2fd336778e7cc919c7c945e809adb job 141188058207 passed: 21 candidates, 14 audited, 6 rejected, 1 skipped, 5 direct + 10 reachable = 15 hits. Independent grammar reconstruction and BFS established all 15 exact finite entry witnesses (depths 0/3/4). Witness file FRONTIER14_SUFFIX_WITNESSES.json commit 80ee92eccc72597e18e9da93939a9f637d972e1c; 15 Lean drafts Frontier14SuffixDraft.lean.txt commit 9df7ae360118c0a8208ea839696df66e0867c8fa. W2-CQ run 46212405706 on 0a2cd10f44b0d85fc7b895755a6d2cae6e5a57fc job 141188814032 passed: wider fixed shield direct, extended T14 tower reachable, 2 hits. Exact 24 residuals FRONTIER14_RESIDUAL24.txt (2b0d92ff589439b0e9907374559a8e578592c069), 2 hit records FRONTIER14_TOWER2.txt (4a989d69b58086d5890dfc89175818c021355ef7). Details FRONTIER14.md at 0c2111f19dc4475b8e93e1e9b61c2690fbd6c888.

W2-CR source 82bd018649dc1e33a5d99c463a510c2d24f28842 tests compositional closure of newly synthesized audited recurrence/tower/shield languages against 24 residuals. CI 46212608913 running. Parallel branch research/frontier14-kernel43 at 3cc071da25a59fdbff305c52bc45f9a5ece65334 contains 43 new direct instance proofs, CI 46212089725: verifier success, Lean still executing as of last check. No individual new fourteen-leaf Lean proofs confirmed yet. Next inspect both exact CI runs; persist remaining cases and any witness exports; verify all 86 expected axiom lines and clean dependencies, integrate kernel43 if passed; then stage 15 witness-backed suffix proofs (already generated). If 24-case closure yields no hits, investigate rejected terminal S macro exits and pure prefix/tower families rather than indefinitely increasing caps.

---

# State — 2026-11-29 UTC — W2-CP

Campaign 4 Wolfram active; explicit manual continuation only, GitHub CI, no browser automation. User requested larger useful work batches per manual turn. W2-CO CI 46211183936 job 141185023829 on f77b07094d937bdf4fd94518d2ab1f6c063b9d38 succeeded: 24 audited/direct hits, 0 rejected, 6 skipped; the single generic G ::= Pure G production repaired all 24 previously rejected candidates. 65 -> 41 unknown. 14-leaf accounting 6,317,434 exposed, 372,915 computationally certified, 41 unknown (6,690,390 total). Exact remaining 41 in problems/wolfram-s-combinator/FRONTIER14_RESIDUAL41.txt commit 635e670e28cefab16c1d1c8142b3029f065d872d; all 43 direct W2-CN/CO machine tables and inputs in FRONTIER14_KERNEL43.json commit c6c708b2a11589d3c61edcb52cce011a53e674cc.

Parallel W2-CP formalization: branch research/frontier14-kernel43 based on main, source 3cc071da25a59fdbff305c52bc45f9a5ece65334 contains 43 ObservationCertificate definitions and 43 PermanentlyProtected theorems plus 86 axiom print commands, independently checked table closure and membership in JS. CI 46212089725 is in progress; no formal claim before actual Lean and axiom verification. Main has not been modified. Computational branch source 706a04c89de2fd336778e7cc919c7c945e809adb scans all 41 for nested D=S P(S H), tests pure suffix extension of active J and Phase, longer macro traces and larger pattern capacity, exact audit before direct/reachable classification, bounded contextual BFS for explicit exposure witnesses. Run 46212157273 in progress. Detailed record in FRONTIER14.md commit 6ba0a2a2cd680c7e9b090694b03a8e59f6267364. Next inspect both CI logs, preserve exact residuals and hits, verify 86 new kernel audit lines and integrate if passed. No exact Left to Solve target/lease, no arbitrary submission. No general pure-S universality claim.

---

# State — 2026-11-29 UTC — W2-CO

Campaign 4 Wolfram active; explicit manual continuation only, GitHub CI, no browser automation. W2-CN CI 46210722433 job 141183596315 on be6b143663f329a19ae09782c6dc4049c6bf8cbf passed (0.06s): 49 dominant macro candidates, 19 audited and direct hits, 24 rejected (all one head crossing, 1–13 argument crossings, zero bad accepting heads), 6 skipped. 84 -> 65 unknown. Exact 14-leaf totals 6,317,434 exposed, 372,891 computationally certified, 65 unknown. 19 new direct instances are not individually Lean checked. Residuals saved in problems/wolfram-s-combinator/FRONTIER14_RESIDUAL65.txt commit 6f337f04aee68c7d25256ff2bbf374bc17c76150, direct assignments in FRONTIER14_MACRO19.txt commit 7acf543127b8bbc6d1d862ee1bdd08ff27696518.

W2-CO source f77b07094d937bdf4fd94518d2ab1f6c063b9d38 tests single generic G ::= Pure G production in the fixed-D recurrence grammar for the remaining 30 dominant macro cases, with exact observation audits and direct membership test against all 65 residuals. Replays and exports full deterministic automata for all 19 prior direct proofs and successful new candidates for later Lean kernel replay. CI 46211183936 in progress, earlier full and targeted replays retained. Documentation ac53b7d2f97199066a290ebc0b06ad2d1dde0e34. Next inspect exact CI log, preserve residuals and machine exports, derive broader invariant if audited, prioritize Lean proofs of confirmed cases. No new claim until CI passes. No exact Left to Solve target/lease verified, no submission. No general universality claim.

---

# State — 2026-11-29 UTC — W2-CN

Campaign 4 Wolfram active; explicit manual continuation only, GitHub CI, no browser automation. W2-CM run 46209731269 job 141180507137 on 4ba67e959ec5e8ce6e87739efe0c4001b3fbd323 passed (356.55s). All 8 lifted languages passed exact observation audits; 4 direct + 9 reachable additional protections, 97 -> 84 unresolved. 14-leaf totals 6,317,434 exposed, 372,872 computationally certified, 84 unknown. No individual Lean verification of new 14-leaf cases. Exact 84 marked inputs committed 26182e91985a61a76ef71faa79c64d20812bb879 at problems/wolfram-s-combinator/FRONTIER14_RESIDUAL84.txt; 49 share L0((S P)(S H)) with seven-leaf P, L0=(S(SS))S. Detailed profiles/audits in FRONTIER14.md commit 9cb2b2fd504fe56bf0f92a6a58e0d4287b69ed82.

W2-CN source be6b143663f329a19ae09782c6dc4049c6bf8cbf implements candidate recurrence grammar synthesis from opaque macro trace P Z, fixed D and generalized G/J/K/Phase rules, finite state cap and exact observation audits before classification. Targeted opt-in CI run 46210722433 in progress; old complete sweep still available under fourteen_leaf_full_frontier_replay. Next inspect actual test/compile log, fix any issues, preserve all hit/residual records, compare rejected exit shapes and formalize successful certificates. No new classification claimed from unverified experiment. No Left to Solve matching registered target/lease, no submission. No general universality claim.

---

# State — 2026-11-29 UTC — W2-CM

Campaign 4 Wolfram active; manual explicit continuation only, GitHub CI, no browser automation. W2-CK complete (PR #14, run 46202281179, 173 Lean audit outputs, all 14 original thirteen-leaf residuals formally protected). W2-CL exhaustive 14-leaf sweep and focused run 46204737613 (job 141164688502, exact tested commit 7d5f885e6ce0dc6c12f0c14f2c6e8319f0975f43) succeeded: 183 -> 181 -> 179 -> 97 unknown, 82 D-family first-hit certificates; 6,317,434 exposed, 372,859 computationally certified, 97 unknown. Only 32 final residuals printed in that log. No individual Lean proofs for the new 14-leaf instances.

W2-CM source committed on research/frontier14 at 4ba67e959ec5e8ce6e87739efe0c4001b3fbd323; documentation f4c546daca8141f99f3dd7cd8363ce01f10ec46b. New isolated test exports all 97 baseline trees, profiles paths and side-subtree sizes, audits individual compositional lifts of T14 and seven D-family grammars (cap 300), tries direct membership and head-first reachability (256 nodes, 1024 leaves), and logs all residuals after lifting. Authoritative source-commit CI run 46209731269 (Wolfram pure S) is in progress; no new theorem/classification claim. Next inspect exact code-commit run and logs, persist complete residual set and profile, then derive shared suffix grammar or safe combined certificate. No exact Wolfram Left to Solve target or lease verified; no submission. No general universality/nonuniversality claim. Earlier state retained below for provenance.

---

# State — 2026-11-30 UTC — W2-DU — resumed large-certificate kernel replay

Owner explicitly resumed Wolfram S-combinator research after the recorded
Common Lisp migration pause. Work is on `research/frontier14-proof-resume`,
branched from the exact paused checkpoint `c1f3122f2f891b9a5fb8aaf6d85cf9ebb2ff642e`;
the main checkout and migration branch remain untouched. Continue the next
recorded mathematical task only: complete kernel replay of the two outstanding
large compressed witnesses, case74 and case75. At pause: 115/183 individual
residuals kernel verified, 68 pending (66 explicit and these two compressed),
183/183 computational witnesses present.

The pinned compact-certificate artifact run 46283958333 remains available and
unexpired. Its verified case74 graph/row source blobs exactly match the paused
frontier source (`e607c9e677189e06e999b66e2a8a311730c998d1`,
`5f205950128812fe247aa3e30852b42c09c034da`). Added a six-shard workflow which
imports those certified machine modules, compiles the case74/case75 graph and
proof-row data, checks every 128-entry row and observation block (284 for case74,
228 for case75), then compiles the original reflected-protection drafts using
the checked blocks. Source blob IDs are recorded in
`problems/wolfram-s-combinator/compact-witnesses/LARGE_KERNEL_BATCH_MANIFEST.json`.

No new protection theorem is proved yet. Next inspect all data, shard and final
aggregation jobs. Only count a witness after its final `case74_protected` or
`case75_protected` theorem and axiom audit succeed. Preserve the explicit
remaining 66-case backlog; do not expand to fifteen leaves. No prize,
universality, novelty, or external-submission claim.

First CI attempt 46473991865: both case data modules compiled successfully.
All six check shards stopped before Lean elaboration because generated source
was written to the temporary module directory while the existing compile
wrapper expected it in the source directory. No row or label proposition was
evaluated, so this is not a mathematical counterexample or failed certificate.
The shard wrapper now copies each generated module to the compile wrapper's
expected source path; rerun the same bounded workflow and inspect actual Lean
results.

Second run 46475772570: both case data modules passed and all six bounded-check
shards passed. Their logs contain 129 modules (22, 22, 22, 21, 21, 21) and
zero forbidden-axiom hits, covering all 512 row/label blocks. This validates
the blocks only. The final job failed before Lean elaboration because the
generated aggregate proof source also was not copied to the compiler wrapper's
expected source path. No `case74_protected` or `case75_protected` theorem is
claimed. The assembly script now stages that generated module correctly, and a
final-only workflow reuses the successful data/check artifacts from run
46475772570 plus certified modules from 46283958333. Next inspect the final
Lean and axiom logs; only on success update the 115/183 verified residual count
and resume the explicit backlog. Do not expand to fifteen leaves.

Final-only run 46491929431 imported all required artifacts, then Lean reported
maximum recursion depth in the assembled case74 module. The first interpretation
as failure in the aggregate split was incorrect: line mapping shows these are
the generated `case74Node` graph-denotation lemmas, which precede aggregation.
Run 46492590336 repeated those node errors; its log also showed aggregate chunk
declarations were emitted after the protection theorem and hence unavailable
to it. Run 46493627382 confirmed both issues: node lemmas still hit recursion
depth and the late aggregate declarations caused unknown identifiers. Run
46494522246 now passed the generated node and aggregate lemmas (their axiom
output appeared), but failed while elaborating the case74
`reflected_protection` application; case75 was skipped. The assembler now
binds row and label soundness arguments to explicitly typed local proofs before
that application, to reduce elaboration depth. Neither protection theorem is
verified; the 115/183 count is unchanged. Next rerun final-only CI and inspect
both theorem axiom logs.

Run 46496347580 still hit recursion depth on the row/label arguments. Its
uploaded generated source showed the original high-depth options were lost
when the assembler skipped the draft's aggregate declarations. The filtering
logic now explicitly emits those options around the final protection theorem;
this is the suspected cause of the repeated limit error, not a mathematical
failure. The local proof argument names remain in place. Rerun final-only CI
and inspect the generated source and both final axiom audits.

Run 46497336459 compiled both `case74_protected` and `case75_protected` in
seven seconds each, but its generated source omitted their `#print axioms`
commands: the filter had treated the sole final axiom print as belonging to a
preceding individual block theorem. Thus the proof terms compile, but the
required final axiom audit is not yet evidenced and the residual count remains
115/183. The filter now removes only per-block axiom-print commands, preserving
the two protection theorem audits. Rerun and require both outputs with no
forbidden dependencies before updating the count.

---

# State — 2026-11-29 UTC

Campaign 4 Wolfram active. User explicitly prohibited auto-continue scripts and browser UI automation; continue only on explicit user turns, using repo-backed work and GitHub CI.

W2-CK complete: PR #14 merged at 762c0786744649a57857b646c8beed6aa2dde138. All fourteen original thirteen-leaf divergent-origin residuals T1–T14 have Lean-checked permanent-protection proofs. Successful CI run 46202281179: Rust verifier passed; Lean log has 173 `#print axioms` outputs and zero forbidden dependencies. Manuscript build 46203815900 job 141161770099 passed; 26-page PDF artifact 15286562514 uploaded. First-pass citation/cross-reference warnings resolved; remaining overfull boxes need later typography QA.

W2-CL initial fourteen-leaf sweep: branch `research/frontier14`. CI run 46204023460 job 141162430942 passed the exhaustive 742,900-tree sweep. There are 477,885 divergent erasures and 6,690,390 single-origin markings: 6,317,434 exposed, 372,773 certified, zero rescued by compact-C head reachability, and 183 unknown. Unknown positions are 11:2, 12:26, 13:155; positions 0–10 have none. Exact inputs are saved in `problems/wolfram-s-combinator/FRONTIER14_UNKNOWN.txt`; structural summaries are in `FRONTIER14.md`.

T14-extended follow-up: CI run 46204439397 job 141163744238 passed (234.79s). The stronger 65-state compositional certificate raises certified markings by only two to 372,775; 181 remain unknown (positions 11:2, 12:26, 13:153). Head-first caps 128, 512, 2,048 and 8,192, leaf cap 1,024, rescued none. This is not evidence that the remaining terms are protected or exposed.

Current follow-up: commit 7d5f885e6ce0dc6c12f0c14f2c6e8319f0975f43 adds a focused retry on the 183 original residuals: T14-extended certificate, 80 rounds / 48,000-node shared development, then the T14 grammar and seven audited D-family observation languages. GitHub Actions run 46204737613 job 141164688502 is in progress; Lean/verifier jobs intentionally skipped for this isolated research sweep. Branch documentation was updated at 0eb9daee0c6b3a59760ae49006d08e3b64e1e4b8.

An intermediate run 46204445962 on commit c9336b90e35af70da9adfe665bfc01658fba560f executed zero tests because the workflow filter no longer matched the renamed test. Do not count it as verification. The test was renamed to the expected `fourteen_leaf_extended_frontier` in commit 7d5f885, which is the head tested by run 46204737613.

No PR for the fourteen-leaf campaign yet; wait for the focused run, analyze remaining residuals, then decide whether to open a PR. No general regularity, decidability, pure-S universality, or prize solution claim. Left to Solve has no exact matching registered target/lease for this Wolfram campaign; do not create an arbitrary submission. No auto-continue scripts.

---

# State — 2026-11-28 UTC

Campaign 4 Wolfram active. User explicitly prohibited auto-continue scripts/browser UI automation; work only on explicit user `continue`, repo-backed, GitHub CI only. W2-CK: final PR #14 merged 762c0786744649a57857b646c8beed6aa2dde138. Exact merged Foundation blob matches tested head a59820a62c6759e7d7ca1d22a9a45391e67ca30d. Successful CI run 46202281179: Lean job 141156965171 and verifier 141156965365 both success; Lean log 173 `#print axioms` declarations, zero forbidden dependencies. All fourteen original thirteen-leaf divergent-origin residuals T1–T14 now kernel-verified permanently protected. Manuscript updated f127b178c6ec270d9199003e94c89afa3e85ec55; paper CI run 46203815900 job 141161770099 in progress. Contribution ledger 100954832faf90d7c654318da5394edce6987688 records complete formal milestone and Left to Solve process boundary. PR14 duplicate run 46202276459 was still running at merge; not required because full successful run on identical head exists. Next verify manuscript build, then initiate next mathematical frontier only after review of current research plan; likely 14-leaf origin classification, but estimate compute/size before enabling expensive sweep. No general regularity/decidability/universality or prize solution claim. No exact Left to Solve target/lease, no arbitrary submission. Prior state historical.

---

# State — 2026-11-28 UTC

Campaign 4 Wolfram active. User explicitly prohibited further auto-continue scripts/browser UI automation; all progress is manual on explicit `continue`, repo-backed, GitHub CI only. W2-CI: PR #13 merged 1a403430b54af86fd791a5e99ee7842301c6de6c after both CI runs 46180632110/46180625492 passed; 156 Lean audit lines, zero forbidden. Seven original residuals now kernel-verified protected: T1,T2,T3,T4,T6,T7,T14; all 14 computationally certified. Paper commit 0e7227ed197071c6fe2ec841f38717bf5168f652 and contribution ledger 5cc4283fbb1d3ff7886336596b93f9bbef3449e2. PR #14 adds final seven T5,T8,T9,T10–T13, head a59820a62c6759e7d7ca1d22a9a45391e67ca30d, expected 173 audit declarations; CI runs 46202281179, 46202281198, 46202276461, 46202276459; at last check both Lean jobs in progress, verifiers and bootstraps passed. New process note in contribution ledger 3b39e5bd834885418045f1e6944f884565a28600: Left to Solve accepts only one-file PRs for exact pinned target under a desk lease, or reviewed formalize statement; current Lemora artifacts cannot be uploaded there directly. No indexed exact Wolfram S-combinator target found; don't create arbitrary PR. Need map exact target or formalize source-backed statement before submission. Next check PR14 CI; merge only after 173 clean axiom outputs and verifier success; then update manuscript and final handoff. No prize/general solution claim. Prior state historical.

---

# State — 2026-11-28 UTC

Campaign 4 Wolfram active. W2-CH: PR #13 merged 1a403430b54af86fd791a5e99ee7842301c6de6c after two CI runs 46180632110/46180625492 both Lean and verifier passed. Lean audit 156 declarations, zero forbidden; main source matches tested head. Seven original residuals formally protected in Lean: T1,T2,T3,T4,T6,T7,T14; all fourteen computationally certified. Paper updated 0e7227ed197071c6fe2ec841f38717bf5168f652 and contribution ledger 5cc4283fbb1d3ff7886336596b93f9bbef3449e2. PR #14 final seven formal proofs T5,T8,T9,T10–T13, head a59820a62c6759e7d7ca1d22a9a45391e67ca30d, runs [{"id":46202281179,"name":"Wolfram pure S","status":"in_progress","conclusion":null},{"id":46202281198,"name":"Bootstrap","status":"in_progress","conclusion":null},{"id":46202276461,"name":"Bootstrap","status":"in_progress","conclusion":null},{"id":46202276459,"name":"Wolfram pure S","status":"in_progress","conclusion":null}]. Next verify batch3 and merge after 173 clean audit outputs; then update final paper/counts and assess official submission eligibility. No more auto-continue scripts or browser UI automation. No general decision/prize claim; official eligibility unresolved. Prior state historical.

---

# State — 2026-11-28 UTC

Campaign 4 Wolfram active. W2-CE: PR #12 run 46179387185 passed both jobs, 148 Lean audit outputs zero forbidden. T1,T2,T7 original seed protection kernel checked with propext, Classical.choice, Quot.sound; all three entry paths axiom-free, two certificates only propext. Merged f5b2d0b2fd0ac6fd7e4f2bd09d71009e2b3e598a; main Foundation matches tested head. Four of fourteen residual original seed proofs formally verified (all fourteen independently computationally certified). Staged PR #13 https://github.com/sguzman/lemora/pull/13 batch 2 (T3,T4,T6), source 0160d6918e227e85110801b4ca31dda2809259f9, head 92353efc3107cd39367d6278d249f46f1880c571, expected 156 audits, CI pending. Workflow verified contains new audit: true. Next check batch 2; then integrate remaining three families T5,T8/T9,T10–T13 (17 further audit entries) using Frontier13Draft.lean.txt. Manuscript confluence build 46179601891 success, no visual QA. Official eligibility/credit unresolved, no general decision or prize claim. Prior state historical.

---

# State — 2026-11-28 UTC

Campaign 4 Wolfram active. W2-CC: updated manuscript to include kernel-verified generic observation certificates, complete-development confluence and backward protection, original T14 theorem and 140 clean audit outputs; paper commit b58ee0f073e47f0482453bb4102405b151685051 verified, build pending. Updated contribution ledger c9b5a089b0baa484ff45a873bc63e56cde73ba57. PR #12 first D batch at 3d39c2e1e1a0e916e70f91efb2db7f5140cffb57, run 46179387185 jobs [{"id":141085273633,"name":"lean","status":"in_progress","conclusion":null},{"id":141085273974,"name":"verifier","status":"completed","conclusion":"success"}]. Next check batch 1 and paper, integrate additional five family tables after first batch verifies; no general decision, prize solution or external novelty claim, official eligibility unresolved. Prior state historical.

---

# State — 2026-11-28 UTC

Campaign 4 Wolfram active. W2-CB: PR #11 corrected confluence run 46178116994 passed both jobs; Lean 141081333130 140 audit outputs, zero forbidden; symbolic_steps_confluent, permanently_protected_predecessor and t14_seed_protected depend only on propext, Classical.choice, Quot.sound. Merged 24c69580f220474d29291f6b3340db7092715d17; main tested blobs [{"path":"problems/wolfram-s-combinator/Foundation.lean","match":true},{"path":".github/workflows/wolfram-s-combinator.yml","match":true}]. PR #12 draft https://github.com/sguzman/lemora/pull/12 batch 1 of D-family tables: T1,T7,T2 with 2 minimized 24-state certificates and six entry/protected proofs, source 94c131d73f7236467ceefa505066d6024a79727a, head 3d39c2e1e1a0e916e70f91efb2db7f5140cffb57, expected 148 audit outputs, CI pending. Remaining five family definitions and ten case proofs in Frontier13Draft.lean.txt. Next check batch1, then stage additional batches preserving prior checks; update manuscript/official handoff on verified milestone. No general decision or prize claim, official eligibility unresolved. Prior state historical.

---

# State — 2026-11-28 UTC

Campaign 4 Wolfram active. W2-BY: PR #11 earlier head c7d06cee3ed1dde7b0a6d7a75f508b232847c80f run 46177075811 both jobs passed; 129 Lean audit outputs, zero forbidden. All eight new declarations verified: head/argument/bad/closure soundness and T14 seed step axiom-free, observation_certificate_sound, t14Certificate and t14_reduct_protected only propext. Later confluence run 46177171471 Lean job 141078391383 failed exactly two sizeOf termination inequalities in parallel_development_triangle (x,y after source decomposition); remainder depends on sorryAx as consequence. Replaced recursive theorem with explicit induction on natural size bound, using source equality before arithmetic; new commit a2f617d3d46fec78abb02938bd4af2e9f403b76d verified remote, runs [{"id":46178116997,"name":"Bootstrap","status":"queued","conclusion":null},{"id":46178116994,"name":"Wolfram pure S","status":"queued","conclusion":null},{"id":46178112399,"name":"Wolfram pure S","status":"in_progress","conclusion":null},{"id":46178112312,"name":"Bootstrap","status":"in_progress","conclusion":null}]. Not yet kernel verified; possible simp size arithmetic errors require actual log. PR #11 remains draft, 140 checks expected. Seven D-family drafts ready; do not integrate until confluence passes. No new general decision/prize/novelty claim or official eligibility. Prior state historical.

---

# State — 2026-11-28 UTC

Campaign 4 Wolfram active. W2-BX: PR #10 CI 46176913583 passed 113 Rust tests, 2 ignored, 121 Lean outputs, zero forbidden. Merged 853d5a3a814d64f3393b97069aa9689cbc9aaa9a, tested main blobs [{"path":"problems/wolfram-s-combinator/search/src/symbolic.rs","match":true},{"path":"problems/wolfram-s-combinator/Foundation.lean","match":true},{"path":".github/workflows/wolfram-s-combinator.yml","match":true}]. Contribution ledger 972ce6370aa69523b8ed2ad676b3173f52f7426b. PR #11 confluence/observation proof run 46177171471 jobs [{"id":141078391049,"name":"verifier","status":"completed","conclusion":"success"},{"id":141078391383,"name":"lean","status":"in_progress","conclusion":null}]. Seven minimized D-family Lean table drafts ready in Frontier13Draft.lean.txt, wait for prerequisite confluence check; no new Lean result yet. Next repair actual CI errors or merge #11 after 140 clean checks; then stage minimized tables in batches. Official eligibility/credit unresolved, no general decision or prize claim. Prior state historical.

---

# State — 2026-11-28 UTC

Campaign 4 Wolfram active. W2-BW: extracted seven tested D-family binary/unit grammars from integration head 55894d81a21ad23f66124370c06f68ea825a4156; independently minimized to 24,24,28,22,23,24,23 states (168 total vs 238 raw), exact observation closure re-audited with zero violations, head/argument pair counts 20/151,19/152,27/216,19/108,19/135,20/154,19/132. Generated literal Lean tables, 13 concrete contextual entry paths as nested SymbolicStep constructors and predecessor protection statements, 33 proposed audit entries. Persisted verified uncompiled insertion problems/wolfram-s-combinator/Frontier13Draft.lean.txt at 90776914a61862f17ad55a2483b78fa39147cc47. Depends on PR #11 generic observation certificate and confluence/backward theorem; keep draft out of CI until those pass. PR #11 latest push 46177171471 jobs [{"id":141078391049,"name":"verifier","status":"completed","conclusion":"success"},{"id":141078391383,"name":"lean","status":"in_progress","conclusion":null}]; PR #10 integration jobs [{"id":141077576820,"name":"lean","status":"in_progress","conclusion":null},{"id":141077577010,"name":"verifier","status":"completed","conclusion":"success"}]. Next inspect actual Lean errors or clean audits; merge #10 when passed, then #11 when verified, then integrate seven minimized tables in batches if kernel cost requires. No new kernel verification claimed, no general decision/prize/novelty claim, official eligibility unresolved. Prior state historical.

---

# State — 2026-11-28 UTC

Campaign 4 Wolfram active. W2-BV: drafted completeDevelopment, parallel_two_prefix inversion, triangle property by recursive source-size proof, diamond, ParallelSteps equivalence with SymbolicSteps, strip lemma, finite confluence, backward permanent protection and original T14 seed theorem. Source ad8f2e9d18be0a0584a2d6d12cb54d5841468ebe verified true. Added 11 audit entries (140 total), PR #11 head df698855ee5d1f987e705fbd7bbfaded24216782, runs []. Not yet compiled; possible dependent pattern matching/termination tactic errors in triangle, inspect CI before claiming proof. PR #10 Rust 113 passed, Lean 141077576820 last in progress. Next verify confluence proof, repair actual errors, then formalize seven minimized D tables and explicit finite entry witnesses via generic observation certificate/backward theorem. No general decision, prize or external novelty claim; official eligibility unresolved. Prior state historical.

---

# State — 2026-11-28 UTC

Campaign 4 Wolfram active. W2-BU: combined PR #10 Rust job 141077577010 passed 113 tests, zero failures, two ignored; Lean 141077576820 pending. Staged generic ObservationCertificate with head/arg/bad soundness and closure/safety theorems; minimized 11-state T14 table and concrete seed head step plus reduct protection in c4613c94fa61cc5cd0e816cb6f7ccc17c1285949. Audit eight new declarations, PR #11 https://github.com/sguzman/lemora/pull/11 head c7d06cee3ed1dde7b0a6d7a75f508b232847c80f, runs [{"id":46177075968,"name":"Bootstrap","status":"in_progress","conclusion":null},{"id":46177075811,"name":"Wolfram pure S","status":"in_progress","conclusion":null}]. Crucial formalization gap: current Lean protected_common_descendant only assumes common normal form; full symbolic confluence not formalized, so proving predecessor protection from a protected reduct requires parallel diamond/strip lemma and persistence. Next prove parallel diamond (e.g. complete development triangle), finite confluence and backward protection in Lean, then add seven minimized D tables and explicit entry paths, reuse generic certificate; do not claim seed theorem until kernel passes. Manuscript jobs [{"id":141077645588,"name":"latex","status":"completed","conclusion":"success"}]. No general decision or prize claim; official eligibility unresolved. Prior state historical.

---

# State — 2026-11-28 UTC

Campaign 4 Wolfram active. W2-BT: grammar-only run 46176698693 Rust job 141076917366 passed 110 tests, including all three new T14 and D-family exact audit/entry tests. Integrated grammar additions on fresh branch from merged solver main, preserving previous content, commit 55894d81a21ad23f66124370c06f68ea825a4156 verified remote. Draft PR #10 https://github.com/sguzman/lemora/pull/10, runs [{"id":46176913583,"name":"Wolfram pure S","status":"in_progress","conclusion":null},{"id":46176913765,"name":"Bootstrap","status":"in_progress","conclusion":null}]. Updated paper with axiom-free finite factorization and complete thirteen-leaf divergent-origin classification at 9027add03de3eb94bfafbecdb4abdbcca7347fe1; contribution ledger 79e10da79310c457ee4fc5afb56c38ffb5a3412e. Next check combined CI and manuscript, merge #10 after clean 121 checks, then formalize new grammar certificates via efficient compact literal table audit or shared generic theorem. All 14 residuals resolved, but no general completeness or prize solution; normalization attributed, official target/lease/checker/submission/credit unresolved. Prior state historical.

---

# State — 2026-11-28 UTC

Campaign 4 Wolfram active. W2-BS: all 14 thirteen-leaf residuals resolved by exact independent finite observation certificates and contextual entry witnesses. Seven D-family grammars 30/30/38/32/39/40/29 raw states, zero observation crossings/bad accepting heads; T1–13 entry depths 1,0,0,0,0,1,2,3,4,1,2,3,3. T14 previously 11-state minimum. Updated divergent-origin counts 1483251 exposed,76047 permanently protected,0 unknown,total1559298. Notes 9b37ff9d7fdc4815725768f01f8e0f992b767eb9. Rust grammar binary/unit production constructor and entry/audit tests 27869cbbc2678500db7137376b5681333da74f25 on research/wolfram-t14-grammar, runs [{"id":46176698693,"name":"Wolfram pure S","status":"in_progress","conclusion":null},{"id":46176698629,"name":"Bootstrap","status":"in_progress","conclusion":null}]. Rust and new Lean formalization pending. Solver PR #9 merged 8857205e17037873ebc69ec4660602c667454ef9 after clean 121-audit and Rust success. Grammar branch predates solver merge; integrate preserving both implementations and 121 checks, resolve append conflict if needed. Next verify exact grammar regressions, unify certificates (avoid dense blowup), update paper/ledger, then consider structural completeness vs further frontier. No general decision, novelty, original prize solution or official target/lease/submission/credit claim. Prior state historical.

---

# State — 2026-11-28 UTC

Campaign 4 Wolfram active. W2-BR: analytical generalized D macro proof resolves T10–T13 with one mutually inductive grammar. B=SS, P=S((SS)S)S, D=S P(S H), K(z)=S H z; macro D z ->* z(S z)((S z)(S z))K(z). Compressed grammar G ::= D | S G | S S G | S B G | S(S G)S | G G | J K(G); J ::= D G | (G G)G | J G | J K(G). Simultaneous structural proof of G closure and J active-prefix closure, expanded observation class including all intermediate macro phases/suffixes, gives protection for B D, (S B)D, S(S D)S seeds and D application. All four T10–13 protected by finite entry, together with T14 five resolved of original fourteen; T1–9 remain (six representatives). Detailed proof FRONTIER13.md 01272c85f7b5588c65f13f795cfc4724e01c0067, remote verified. New D proof not independently finite-audited or Lean formalized; check concrete regular grammar exact observation closure before integration. Solver PR #9 jobs [{"id":141074168881,"name":"verifier","status":"completed","conclusion":"success"},{"id":141074169108,"name":"lean","status":"completed","conclusion":"success"}]; T14 extension CI [{"id":141075831663,"name":"lean","status":"in_progress","conclusion":null},{"id":141075831879,"name":"verifier","status":"completed","conclusion":"success"}]. Next materialize D grammar and audit exact closure, adapt macro exit types to six remaining P variants. Official submission eligibility/credit and novelty unresolved, no original prize claim. Prior state historical.

---

# State — 2026-11-28 UTC

Campaign 4 Wolfram active. W2-BQ: independent exact JS saturation adds minimized T14 grammar to U: 93-state union (already minimal), Comp union 107 reachable summaries, 65 minimum, 64 accepted. All T1–T14 original terms reject direct extended certificate; T14 head reduct accepted by analytical grammar proof. No negative Pre* inference. New Rust constructor/regression on research/wolfram-t14-grammar 1ae6ed3df94d989be23c708689a6c7887926329d verified remote; runs [{"id":46176348195,"name":"Wolfram pure S","status":"in_progress","conclusion":null},{"id":46176348219,"name":"Bootstrap","status":"in_progress","conclusion":null}]. Notes bad85677063cd33bcedc3ef86f6815ef3b6477a7. PR #9 still awaiting final Lean at last check. Next prioritize new structural D-family invariant (T10–12 arity-two initial seeds not in old V grammar); check solver/grammar CI and integrate independently, preserving 121 audits. 13 unresolved origins, nine representative obligations. No official target/lease/submission/credit or novelty/prize claim. Prior state historical.

---

# State — 2026-11-28 UTC

Campaign 4 Wolfram active. W2-BP: independent JS materialization of T14 R/A/E grammar yields 13 raw states (12 accepting), 11 minimal (10 accepting), exact head/spine argument pairs 6/50 raw, 6/41 minimum, zero head/argument crossings and accepting bad heads. Notes 9b4bd8519a4be263a9287ea7679d02276d955630 verified true. Rust constructor/regression branch research/wolfram-t14-grammar b885c320a358bcc559999f36c884fa69ee5d2b6e remote verified, runs [{"id":46176224246,"name":"Bootstrap","status":"in_progress","conclusion":null},{"id":46176224309,"name":"Wolfram pure S","status":"in_progress","conclusion":null}]. T14 analytically and independently finite-checked, not Lean formalized; Rust execution pending. No exclusion from Pre*(C). PR #9 Lean 141074169108 still running last check. Next verify grammar regression and integrate #9 before grammar branch, unify T14 with existing C, return to D-family structural safety. 13 residuals, nine representative obligations. Official target/lease/checker/credit unresolved; no prize/novelty claim. Prior state historical.

---

# State — 2026-11-28 UTC

Campaign 4 Wolfram active. W2-BO: T14 analytically permanently protected. Let B=SS,V=S B,X=S V V; T14=S(S V)(S V)V H -> X X H. Mutually recursive pure grammar R ::= X | V R | A, A ::= R R | S S R A | S A A. Structural induction proves all R/A head arity>=2, A head closed and either arity>=3 or S A A. E ::= A H | E E has arity>=3 and is head closed; all its spine args pure/H/E, hence O=pure union H union E observation closed. Exact proof in FRONTIER13.md commit f9a832e3e07bfd424cadd6014dbb9dae56060599, remote verified; not yet Lean/computational grammar audit. Residual 13 origins, nine representative obligations. Next materialize grammar and exact observation audit, investigate generalized D recurrence T1–13. Do not infer exclusion from Pre*(C). PR #9 jobs [{"id":141074168881,"name":"verifier","status":"completed","conclusion":"success"},{"id":141074169108,"name":"lean","status":"in_progress","conclusion":null}]. Official target/lease/checker/submission/credit unresolved, novelty unverified. Prior state historical.

---

# State — 2026-11-28 UTC

Campaign 4 Wolfram active. W2-BN: normalized pure L/P factors of T1–12 (FRONTIER13.md), yielding common descendants for T1/T7, T4/T6, T8/T9, T11/T12. Confluence and persistent unsafety make protection equivalent across each pair, reducing 14 unresolved origins to 10 representative obligations (8 F3-like, T13,T14); no residual yet resolved. Exact head macros: L0=S(SS)S applied to D=S P(S H) reaches S(S D)(D(S D)) in two; T10 seed z=(SS)D, T11/12 seed z=(S(SS))D, same wrapper shape S z(D z). Six distinct opaque-variable P Z terminal forms derived; notes 147e1cb828aaf7205ca25b74bd248b3835cde620 verified remote. Several require Z in function position, old F3 V grammar insufficient, new closure needed. T13 seed S(S D)S with suffix; T14 active pure head prefix with trailing H. Next build generalized safe argument grammar for representative forms, checking observation closure; investigate actual exposure if closure fails. PR #9 fresh run 46175839098 jobs [{"id":141074168881,"name":"verifier","status":"completed","conclusion":"success"},{"id":141074169108,"name":"lean","status":"in_progress","conclusion":null}]. Official target/lease/checker/submission/credit unresolved, no prize or novelty claim. Prior state historical.

---

# State — 2026-11-28 UTC

Campaign 4 Wolfram active. W2-BM: PR #8 retry 46173149040 Lean 141068381549 passed 121 axiom outputs, zero forbidden, all nine new head-first theorems axiom-free; merged e85cbf49fb3fcd552096c94547922f3ef60b17b9, main Foundation blob matches tested head. PR #9 research run 46174805978 all jobs passed, frontier13 job 141070993604: 208012 trees, 119946 divergent, 1559298 origins, 1483251 exposed, 76033 certified, 0 fallback rescues, 14 unknown; 4.76s sweep, no speedup benchmark. Exact residuals and grouping persisted in problems/wolfram-s-combinator/FRONTIER13.md commit 1aed40148b907fb3ef03c2336afa583dec0a2db0. T1–T12=L(S P(S H)); T1–9 fixed L=S(SS)S, P six leaves; T10–12 fixed five-leaf P=S((SS)S)S and varying five-leaf L. T13 related enclosing context, T14 tower-like. No safety/exclusion proof for any residual yet. PR #9 workflow restored to merged 121-theorem audit and temporary expensive campaign job removed, branch head 878486a0ddf559a8f91583f03ca1dcd6c9209d31; fresh PR run 46175839098 pending. Next develop common F3-like recurrence for T1–12, isolate T13/14 separately, check PR #9 and merge after clean audit, update paper/ledger as appropriate. Official target/lease/checker/submission/credit unresolved. No original prize solution or external novelty claim. Prior state historical.

---

# State — 2026-11-28 UTC

Campaign 4 Wolfram active. W2-BL: PR #9 prior head d1f0f5f7327395807ec4922ce081835ed220cd7d both jobs passed, 110 Rust tests and existing 112 Lean checks. Added opt-in exhaustive 13-leaf campaign at 30943b8f1fe3a5462d7e4ea91322dd8e85056ee9, source blob verified true. Enumerate 208012 pure trees; use normalization table to restrict divergent cases, shared C origin classifier (40 rounds/12000 DAG nodes), then head-reachability rescue only unresolved marks (8/32/128 concrete nodes, 512 leaves). Record exact counts and residual templates; no results yet. Temporary branch-only 30-min CI job at e9cc6dd053850d832ebb9dbd305301712e834812, runs [{"id":46174805985,"name":"Bootstrap","status":"queued","conclusion":null},{"id":46174805978,"name":"Wolfram pure S","status":"queued","conclusion":null}]. PR #8 retry jobs [{"id":141068381549,"name":"lean","status":"in_progress","conclusion":null},{"id":141068382850,"name":"verifier","status":"completed","conclusion":"success"}]. Next inspect results; merge #8 only with clean 121-theorem audit, reconcile #9 workflow (remove temporary campaign job, preserve all 121 audit entries), then verify integration and investigate genuine 13-leaf residuals. No general completeness, novelty or official submission claim. Prior state historical.

---

# State — 2026-11-28 UTC

Campaign 4 Wolfram active. W2-BK: PR #9 Rust job 141066744719 passed 110 tests, zero failures, one ignored. Actual nocapture benchmark at budgets 8/32/128 and leaf cap 512 certifies all six known F1–F6 via C reachability; G direct 0/6, C direct 2/6, head-first solver 6/6 at eight nodes. All 18 state-set searches incomplete, no timed baseline/speedup claim. Notes b29c36486713f48e068fa5d051064dcfe69717fa. Main merged CI 46172995957 passed both jobs. PR #8 Lean run 46173149040 failed due to runner shutdown, not a reported theorem error; failed-job retry requested successfully, latest attempt jobs not yet returned. PR #9 Lean 141066744922 in progress. Next audit retry and integrate #8/#9 preserving all 121 theorem audit entries, then investigate new single-origin obstructions. Official submission eligibility unresolved, no external submission/credit. Prior state historical.

---

# State — 2026-11-28 UTC

Campaign 4 Wolfram active. W2-BJ: Rust head-first solver push run 46173233773 job 141066131342 passed 109 tests, zero failed, one ignored; exact contextual BFS and compact predecessor regressions passed. Added six-case known frontier benchmark (F1–F6, budgets 8/32/128 concrete nodes, leaf cap 512) in 290a0438b64fdc2427c3968c6dc6ccc0c84fa141; CI nocapture diagnostic d1f0f5f7327395807ec4922ce081835ed220cd7d. Internal draft PR #9 https://github.com/sguzman/lemora/pull/9 at latter head, runs [{"id":46173427159,"name":"Wolfram pure S","status":"queued","conclusion":null},{"id":46173427125,"name":"Bootstrap","status":"queued","conclusion":null}]. Benchmark results pending; do not infer speedup. PR #8 Lean job 141065851850 status in_progress. Next inspect PR #8/9, merge #8 only after clean 121-output audit, then reconcile PR #9 workflow with merged theorem audit before integration (retain all 121 checks; temporary extra diagnostic step may be removed after recording actual counts). Official submission eligibility unresolved; no general decision or prize claim. Prior state historical.

---

# State — 2026-11-28 UTC

Campaign 4 Wolfram active. W2-BI: implemented bounded memoized head-first state reachability in Rust, using concrete dependency equations, independently chosen argument states and reverse-dependency least fixed point. Sound lower bound under cuts, exact on uncut graph or saturation of all globally realized states; no negative claims for incomplete results. Two new regression tests compare small exact contextual BFS and nine-leaf compact-certificate predecessor. Branch research/wolfram-head-reachability head 148322259eba0af6cabc586189eeace851636823, verified persistence, runs [{"id":46173233759,"name":"Bootstrap","status":"in_progress","conclusion":null},{"id":46173233773,"name":"Wolfram pure S","status":"in_progress","conclusion":null}]. Notes a773366c32bdf6946379df6062b390410921802e. PR #8 run 46173149040 Rust passed; Lean 141065851850 in progress. Updated manuscript build 46173025358 passed, artifact 15274336932 available (not visually inspected). Next verify PR #8 121 declarations and new Rust solver, repair and merge only on success; compare budget and coverage on established frontier. No general decision or novelty claim; official submission eligibility unresolved. Prior state historical.

---

# State — 2026-11-28 UTC

Campaign 4 Wolfram active. W2-BH: extended finite head-first factorization from one parallel round to arbitrary symbolic reductions. HeadSteps followed by pointwise SpineSteps iff SymbolicSteps, via pullback of finite head prefix through SpineParallel using existing spine_parallel_head and parallel_head_factor. Reachable abstract states equal union over finite head descendants of independent argument reachable-state folds; least recursive witness relation complete by target-size induction, not a negative decision procedure. Notes 86d72404600c089fe021b1798f1bde16f224f837. Internal draft PR #8 https://github.com/sguzman/lemora/pull/8 head 08c868deef82423846a7d94f38acef352602343a, nine new audit declarations (121 total), runs [{"id":46173149040,"name":"Wolfram pure S","status":"in_progress","conclusion":null},{"id":46173149070,"name":"Bootstrap","status":"in_progress","conclusion":null}]. Not yet kernel checked. Main merged CI 46172995957 jobs [{"id":141065370681,"name":"lean","status":"in_progress","conclusion":null},{"id":141065370794,"name":"verifier","status":"completed","conclusion":"success"}]. Manuscript runs [{"id":46173025358,"name":"Research manuscripts","status":"in_progress","conclusion":null},{"id":46173025448,"name":"Bootstrap","status":"completed","conclusion":"success"}]. Next verify PR #8, then implement a fair memoized goal-directed state-reachability semidecision or structural predecessor refinement; no claim of classical standardization novelty or prize solution. Official contribution target/lease/credit unresolved, local Codex dispatch unchanged. Prior state historical.

---

# State — 2026-11-28 UTC

Campaign 4 Wolfram active. W2-BG: corrected PR #6 run 46172053710 both jobs passed; Lean 141062441532 emitted all 112 clean declarations, including 24 new head shape/closure/maximality theorems and 14 concrete contextual edge witnesses. Merge 91d76a0200baf7ed479c3965349ef3a538b506c1. PR #7 run 46171762877 both jobs passed (107 Rust tests established on exact branch head c87e54f23175e849a8a2eee819feafe12698ecb3); merged 3069796322fa0a4f7e305e8ec19a54c0117d543e. Main Foundation.lean and workflow match tested PR #6 head 010c11baf210ea453be084c1490b43ab7238ebdc, symbolic.rs matches tested PR #7 head. Combined main CI not yet verified. Manuscript updated 5e9b4c07a62e1f6fdd599a6b0b0d6a57b03fab21, build pending; contribution ledger 21e87123d3b8692999c0e755f4e1c06be211046d. Next resume structural investigation of single-origin safety beyond C=Comp(U), prioritizing exact backward/observation methods over arbitrary cap escalation. Check merged CI and manuscript build when registered. No general completeness or prize solution; normalization table is attributed input. Official target/lease/checker/submission/credit unresolved, coordinated local Codex dispatch unchanged. Prior state historical.

---

# State — 2026-11-28 UTC

Campaign 4 Wolfram active. W2-BF: optimized PR #6 run 46171002538 Rust passed; Lean 141059174281 failed, log shows root parser error at reserved field `prefix` (1489) causing structure/Decidable cascade, plus doc comment before scoped set_option (1655). All 88 prior theorem outputs clean; 100-error cap prevented new audit outputs. Renamed field hasPrefix and changed misplaced documentation comment to ordinary comment, preserving definitions and intended theorems. Corrected head 010c11baf210ea453be084c1490b43ab7238ebdc, remote blob verified; new runs [{"id":46172053710,"name":"Wolfram pure S","status":"queued","conclusion":null},{"id":46172053660,"name":"Bootstrap","status":"in_progress","conclusion":null}]. PR #7 fresh run 46171762877 Rust 141061536383 passed, Lean 141061536080 in progress; push already verified 107 Rust tests and 88 existing Lean axioms. Next audit corrected PR #6 and repair any remaining independent errors, then merge verified branches. No mathematical counterexample found by failed Lean run, but new theorems not kernel verified. Official target/lease/credit unresolved, no external submission. Prior state historical.

---

# State — 2026-11-28 UTC

Campaign 4 Wolfram active. W2-BE: unified research branch head c87e54f23175e849a8a2eee819feafe12698ecb3 push run 46170898142 passed both jobs: 107 Rust tests (one ignored), 88 existing Lean axiom outputs without forbidden axioms. Opened internal draft integration PR #7 https://github.com/sguzman/lemora/pull/7; fresh PR runs [{"id":46171762854,"name":"Bootstrap","status":"in_progress","conclusion":null},{"id":46171762877,"name":"Wolfram pure S","status":"in_progress","conclusion":null}]. New unified results not themselves formalized in Lean. Milestone index updated 6f4bdbd57720a9e5f296aae50980d5d2d6b35447, verified. Optimized head-provenance PR #6 run 46171002538 Lean 141059174281 in_progress (no verdict). Next inspect PR #6, audit 112 declarations and merge only if clean; then verify/merge PR #7, keeping exact tested blobs, and resume structural single-origin research. No exact official Left to Solve target/lease or external submission/credit verified. Prior state historical.

---
# State — 2026-11-28 UTC

Campaign 4 Wolfram active. W2-BD: PR #6 initial Lean proof step 141054560321 was cancelled before verdict (log retrieval BlobNotFound; no mathematical error identified, cause unconfirmed). Replaced expensive full 37-state relation closure with independently saturated seven-pair six-state quotient relation (row masks 0,0,52,8,48,32). Each cubic check now 216 instead of 50653 tuples. Existing verified gHeadProjection_op and gHeadProjection_accept transfer closure to full states by induction on StateStep; 14 concrete edge witnesses and full 37-state greatest-predicate statement retained unchanged. Corrected branch head e1973c267559ce0748c7f36d069e5582b64fa710, remote source verified; CI [{"id":46171002538,"name":"Wolfram pure S","status":"queued","conclusion":null},{"id":46171002576,"name":"Bootstrap","status":"in_progress","conclusion":null}]. No new Lean acceptance yet. Unified research branch run 46170898142 Rust job 141058851569 passed including nine-leaf head-predecessor regression; inspect full result and Lean status. Next verify corrected PR #6, audit all 112 declarations, merge only if clean, then integrate verified unified branch. Official contribution target/lease/credit remains unresolved; no external submission. Prior state historical.

---

# State — 2026-11-28 UTC

Campaign 4 Wolfram active. W2-BC: independent exact leaf-size summary search finds strict one-head predecessor of 55-state compact C=Comp(U) at nine leaves, none through eight. B=SS,A=BS,X=SA,t=S X B S H -> (X S)(B S) H; t rejects C, reduct accepts C, hence t permanently protected by confluence/persistent unsafety. Exact single-mark summary counts 1,2,5,12,21,38,73,129,184 through size nine, one gain at nine. This proves C incomplete, not exclusion from Pre*(C) or any general result. Both dense ordinary/head-only preimage constructions exceed 3000-state cap; use structural/on-demand approaches rather than arbitrary cap escalation. Notes f9a5a245e5b4f9684709acb7ac0cd8711306ab4f, Rust witness regression c87e54f23175e849a8a2eee819feafe12698ecb3 on research/wolfram-unified-certificate, runs [{"id":46170898142,"name":"Wolfram pure S","status":"in_progress","conclusion":null},{"id":46170898082,"name":"Bootstrap","status":"in_progress","conclusion":null}]. Prior fixed-point Rust job 141058413686 success; PR #6 Lean 141054560321 still in progress. Next inspect verification runs, merge verified head provenance, then integrate verified unified research branch. Explore structural backward/observation closure for C; avoid claiming full prize resolution. Official contribution target/lease/credit unresolved, no external submission. Prior state historical.

---

# State — 2026-11-28 UTC

Campaign 4 Wolfram active. W2-BB: unified branch initial Rust push run 46170626070 job 141058003233 passed 105 tests, zero failed, one ignored; exact W2-BA regression passed. Independent finite calculation gives C=Comp(U): 91 reachable antichain summaries, 55 minimal (54 accepting), 29 head and 498 argument pairs, zero observation violations; 98 ordinary contextual pairs, 13 forward crossings (not ordinary inductive). Comp(C) quotient same size, M(C) 218 reachable summaries/55 minimal and exact joint 218-state saturation with zero acceptance disagreements; C=M(C). Thus C contains both U and U union M(U), is strictly stronger than U and smaller than either previous minimum. No exclusion from Pre*(U) by joint 165-state ordinary abstract reachability; inconclusive concrete entry, no general completeness. New regression branch research/wolfram-unified-certificate head 81fec0ce0e3e315c19b78f3a6c3639e72b868aa6 push run 46170751942 queued/in progress; unverified. Proof notes 3dfded9b675da4745706d091451c7a065c5cb561 verified remote. PR #6 Lean job 141054560321 in_progress (no verdict). Next inspect both runs, repair/merge head provenance first, then integrate verified unified branch; investigate single-origin obstructions to C and predecessor recognition. Official exact target/lease/credit still unresolved; no external submission. Prior state historical.

---

# State — 2026-11-28 UTC

Campaign 4 Wolfram active. W2-BA: PR #6 run 46169531736 Rust job 141054560151 success; Lean job 141054560321 still in progress, no kernel verdict. Updated manuscript build 46169542297 passed twice (23 pages, 264754 bytes), artifact 15273491394. Owner renewed official submission instruction; ledger 659009b7d2532030d42a6a7c08f0eac3db84fdd6, no exact matching official target/lease/credit or external submission. Resumed structural research: independently reconstructed U=G union F3 union O exact 84-state product, 83 accepting, 55 head pairs/1316 argument pairs, zero observation violations; no enlargement possible by fixed-table observation acceptance. Independent-mark audit 640 triples, 48 violations (36 projection losses, 12 mixed gains); M(U) 626 reachable/72 minimal; U union M(U) 797 reachable/93 minimal, 38 newly accepting joint states. Comp(U) strictly extends U on a 13-leaf single-origin witness p(S H), p=(ZZ)S, Z=S(SS)(SS). Proof/counts in SYMBOLIC_CERTIFICATION.md W2-BA commit c4c6f188422c03957e9bf32faf12c4734edc4fc9. Reusable Rust code and regression on separate branch research/wolfram-unified-certificate commit 28cdc2f1456100508d4685e424e5df131a95d78a, push run 46170626070 in progress, no Rust execution verdict yet. Do not claim ordinary inductiveness of origin completion or general completeness. Next inspect PR #6 and branch CI; repair/merge verified provenance, reconcile updated manuscript, then rebase/integrate verified unified branch via internal PR. Use Comp(U) for new single-origin structural obstructions, not arbitrary bound escalation. Prior state historical.

---

# State — 2026-11-28 UTC

Campaign 4 Wolfram active. W2-AY: verified compositional correspondence merged (W2-AX below). Internal draft PR #6 https://github.com/sguzman/lemora/pull/6 integrates staged head-kernel shape homomorphism, relation closure and greatest forward-closed arity-safe predicate proof; source 6c4d8f8467b6b2be6503f2b61d4e3226712deaa1, 24 new axiom audit declarations (112 total), head a0dfbe58f2fef72631fd6100b52d698128f960a8. Runs [{"id":46169531742,"name":"Bootstrap","status":"in_progress","conclusion":null},{"id":46169531736,"name":"Wolfram pure S","status":"in_progress","conclusion":null}]. Kernel acceptance not yet verified. Updated manuscript 9c138507c9f348c8c5dd15706136fdf7c1aa71ee (new build pending), contribution ledger 7eb2ca4bceef710ecc3621555f6c5f6b41c0139a. Next inspect PR #6 CI, fix any errors, check all 112 axiom outputs, merge only on clean verification; then reconcile manuscript and remaining structural research obligations. No official target/lease/submission/credit verified. Prior state historical.

---

# State — 2026-11-28 UTC

Campaign 4 Wolfram active. W2-AX: corrected PR #5 run 46167872561 passed Rust and Lean jobs (141049359661 and 141049359382); all 88 Lean axiom outputs, no forbidden axioms, no errors. g_high_level_correspondence and f3_no_g_compositional_descendant use only propext, Classical.choice, Quot.sound. Merged eb3543dcc6098a78f2f09cd3cf7c2c06e28d9e91; main Foundation.lean, workflow and symbolic.rs blob SHAs match tested head 8de003585e6a881e8985cfcefdd09937e4276b73. Compositional recurrence correspondence now kernel verified for fixed normalization/head-kernel tables; provenance of the latter remains separate. Next integrate HeadKernelProvenanceDraft.lean.txt on internal verification branch and verify closure/maximality; manuscript and contribution ledger to reflect milestone. No external novelty or official eligibility/credit confirmed. Prior state historical.

---

# State — 2026-11-28 UTC

Campaign 4 Wolfram active. W2-AW: recovered successful manuscript push CI through repository Actions run collection (previous PR-only workflow lookup missed it). Research manuscripts run 46166404198 at 522584e9d5e8afcb46b1e11384715449a846d037, latex job 141044795203, both pdflatex passes succeeded; final regular-separators.pdf 23 pages, 264207 bytes. Artifact lemora-research-drafts 15271817055 available, not expired. Main manuscript blob 87f02aaef3765ba1f1cec530353ba5dd06e3dc4e identical to compiled revision. Second pass has six overfull hbox warnings (largest 96.60333pt at lines 267–268); no unresolved citation warnings in final pass. Publication visual QA not performed. Corrected PR #5 CI 46167872561 Rust job 141049359661 success; Lean job 141049359382 in_progress (no final verdict). Next inspect corrected Lean results and merge only after clean 88-output audit, then integrate and verify staged head-kernel provenance proof. Update manuscript after kernel milestone. No official target/lease/credit or external submission verified. Prior state historical.

---

# State — 2026-11-28 UTC

Campaign 4 Wolfram active. W2-AV: PR #5 initial run 46166979705 Rust 141046583187 passed 104 tests, zero failed, one ignored; Lean 141046583487 failed solely at Foundation.lean:1451 gSummary_accept (maximum recursion depth). Ten of 13 new declarations emitted clean axiom results including gFastJoin_correct, gSummaryOp_checked, gSummaryOp_hom, and both projection/evaluation chains. Remaining three (gSummary_accept, g_high_level_correspondence, f3_no_g_compositional_descendant) affected by sorryAx from the failed finite acceptance check. All 88 axiom outputs emitted; do not claim successful overall verification. Corrected acceptance check to fin_cases x <;> decide under scoped maxRecDepth 100000 / maxHeartbeats 0; branch commit 8de003585e6a881e8985cfcefdd09937e4276b73, remote source verified. Latest head CI []. Next inspect corrected head CI, verify all axioms, merge only after clean results. HeadKernelProvenanceDraft.lean.txt remains staged, uncompiled; manuscript compilation and official eligibility/credit still outstanding. No external submission. Prior state historical.

---

# State — 2026-11-28 UTC

Campaign 4 Wolfram active. W2-AU: PR #5 run 46166979705 Rust verifier 141046583187 passed 104 tests, zero failed, one deliberately ignored; exact G correspondence regression passed. Lean job 141046583487 in_progress; no kernel verdict claimed here. Independently checked head shape transitions, all 239 contextual pairs, 19 rejected states (7 arity below 3, 12 with rejection paths of at most 3 edges), and only 14 contextual edge witnesses needed to prove maximality. Staged uncompiled HeadKernelProvenanceDraft.lean.txt b00b98aa686dbe1703ba7d7ff17a5b529cd0b570 with shape homomorphism, relation closure and explicit witnessed maximality proof, 24 proposed axiom outputs; verified remote file contents. Do not import until PR #5 resolved; next inspect Lean job, fix and merge only after audit, then integrate provenance draft and verify; manuscript compilation pending. No official target/lease/submission/credit verified. Prior state historical.

---

# State — 2026-11-28 UTC

Campaign 4 Wolfram active. W2-AT: independently reconstructed original 37-state head kernel (239 contextual pairs, 18 accepting) and its 6-state congruence quotient; reproduced 225 reachable full compositional summaries, reduced to 80 with compact head states, 47 distinct normalization masks, and exact onto homomorphism to existing 26-state G table. All finite checks verified in independent JS enumeration; no Lean acceptance claimed. Internal draft PR #5 https://github.com/sguzman/lemora/pull/5 integrates compositional recurrence with fixed 38x38 normalization and 37-state head-kernel tables, separated 47x47 raw mask joins, 80x80 summary and quotient checks, structural induction and f3_no_g_compositional_descendant. Source cb94dd530f17e110b808d47f0ce302e5dc3fc20d, rewrite robustness 1afb913992f1508534c02ab4d4376e14953144e8, audited head a408a41d04d71b82ccdc0788381f84d31c11fa36. 13 new axiom outputs (88 total expected); CI pending. Fixed head-kernel generation/provenance is still separate from the compositional recurrence correspondence, even if CI passes; manuscript build still pending. Next check PR #5 CI, repair elaboration or resource errors, verify axioms and merge only on clean evidence, then close head-kernel provenance gap. Official target/lease/credit unresolved, no external submission. Prior state historical.

---

# State — 2026-11-28 UTC

Campaign 4 Wolfram active. W2-AS: optimized internal PR #4 run 46165998989 passed both jobs. Rust 141043531452: 104 passed, 0 failed, 1 intentionally ignored (previously separately passed). Lean 141043531700: 75 axiom outputs, no forbidden axioms; f3_no_g_table_descendant uses only propext, Classical.choice, Quot.sound. Merged b7b17e08542e89ab52ddaefc3820f397cc26df7c; main source/workflow blobs identical to tested ae8fd0059e44beb3fd5c69223832522566e863da. F3 permanent protection and all-future non-entry into literal G table are now kernel verified; exact Rust correspondence connects table to original high-level G recognizer. Fully Lean high-level G construction/correspondence is still outstanding. Corrected historical W2-AF side macro transcription b431abdea6c471c5bf21d93484efdef17359736b; manuscript updated 6995eb691578a4174d31f61d5e62dfa1aff8faed and 522584e9d5e8afcb46b1e11384715449a846d037, current manuscript compilation unverified. Next formalize high-level G materialization correspondence using a 225-state summary table with checked operations and acceptance, or a smaller equivalent finite representation; avoid claiming high-level Lean theorem until verified. Official exact target/lease/credit remains unresolved; no external submission. Prior state historical.

---

# State — 2026-11-28 UTC

Campaign 4 Wolfram active. W2-AR: PR #4 run 46165583309 Rust job 141042267511 SUCCESS: 104 passed, zero failed, one deliberately ignored (previously passed separately); exact literal_lean_g_table_recognizes_materialized_g passed. Lean job 141042267280 still running on costly 60-state cubic audit. Optimized exclusion proof on same branch: the product F projection is uniquely consistent on all 60 realized states; F3 table states {16,19,20} form a closed core under already kernel-verified F3 relation, and exactly product states {53,56,57} map into core, each projecting to rejected G state 3. Thus only two 60x60 homomorphism checks, core closure on 23x23, disjointness on 60, and seed acceptance are needed; no cubic product relation audit. Code 83c192c1af8a293ad56b35e9bfa5f2445d7e146c, updated CI audit 75 names ae8fd0059e44beb3fd5c69223832522566e863da. Latest head pending CI. Older run may finish but latest optimized head must be checked before merge. Rust exact correspondence is verified; Lean full high-level G definition is not formalized. Next retrieve latest PR head runs and inspect axiom results, merge if clean. No new official submission/credit evidence.

---

# State — 2026-11-28 UTC

Campaign 4 Wolfram active. W2-AQ: internal PR #4 https://github.com/sguzman/lemora/pull/4 on verify/wolfram-exclusion integrates ExclusionDraft.lean.txt into Foundation.lean (94385f14bc74c35fafb37ff9a0045ec07b8912ca), with finite root/context/projection checks sliced by outer index via fin_cases and ordinary decide. CI audit extended to 74 declarations (470ac25eaeea190c3b3216dd5d6015f2d65c949a). Added exact Rust language-equivalence test literal_lean_g_table_recognizes_materialized_g comparing literal 26-state Lean G table against original 225-state compositional materialization, using reachable synchronous pairs (not bounded input enumeration); head cbc4bc81851218157f877bca0fd8ecc10c60a5b3. Initial PR run 46165549667 was in progress before Rust correspondence change; latest head run pending lookup. Next poll current head CI, repair errors, merge verified changes, distinguish cross-language exact Rust correspondence from Lean-only theorem against literal G table. No official submission or credit verified. Prior state historical.

---

# State — 2026-11-28 UTC

Campaign 4 Wolfram active. W2-AP final: corrected PR #3 run 46165079479 passed both jobs. Rust job 141040688901: 103 passed, 0 failed, 1 intentionally ignored (previously separately passed); Lean job 141040689171: all 66 axiom outputs, zero forbidden axioms. f3Certificate, symbolic_certificate_sound and f3_permanently_protected depend only on propext. PR #3 merged as b5e7983b7753ac73d5035fbfc0fcd86b7bf99ef5; main Foundation.lean, symbolic.rs and workflow blob SHAs verified identical to tested head f23ce67fe820a77fcd26d9e811a9aef6dfba75ce. ExclusionDraft.lean.txt at dfe8fffc859923eddc074c444b5c47bf8174dbae remains uncompiled, with literal G quotient and product projection. Next integrate and verify exclusion proof on internal branch; distinguish literal G-table language from original compositional G until correspondence established. Optimize finite checks if resource usage demands. No official matched target/lease/submission or credit verified. Prior state historical.

---

# State — 2026-11-28 UTC

Campaign 4 Wolfram active. W2-AP: corrected PR #3 run 46165079479 Rust job 141040688901 passed 103 tests, zero failed, one intentionally ignored; new finite_product_excludes_all_future_g_entry passed. Lean job 141040689171 still in progress at axiom check; no final verdict available. Staged exclusion proof draft in problems/wolfram-s-combinator/ExclusionDraft.lean.txt, commit dfe8fffc859923eddc074c444b5c47bf8174dbae: literal 26-state G quotient, 60-state product, pair masks and projection, generic forward certificate and evaluation homomorphism, theorem f3_no_g_table_descendant. This is NOT yet compiled or imported; the finite proof obligations via decide may need optimization (60^3 enumeration), and the literal G table still needs correspondence with the high-level compositional recognizer. Keep draft separate until positive F3 proof PR #3 resolves. Next poll Lean job, verify axioms and merge if clean; then integrate/verify exclusion draft, preferably using a smaller certificate or efficient finite checks if needed. Official target/lease/credit unresolved; no new submission. Prior state historical.

---

# State — 2026-11-28 UTC

Campaign 4 Wolfram active. W2-AO: simplified F3 exclusion by finite product. Independent JS reconstructed 26-state G and 23-state F3 recurrence language F; reachable product has 60 states, exact 55 contextual pairs. F intersect complement G accepts exactly three realized pairs (G,F)=(3,16),(3,19),(3,20), zero forward crossings, seed (3,16). Thus F intersect complement G itself is a regular inductive safety certificate separating F3 from all future G entry, no infinite recurrence required for exclusion. Quotient 23 states, three accepting, 14 contextual pairs. Rust regression committed 5774743fd4538927dff989e6aebe9e49eabe1aea, also copied to verification branch f23ce67fe820a77fcd26d9e811a9aef6dfba75ce. Lean PR #3 initial run 46164718512: Rust passed; Lean job 141039593574 failed only final seed Decidable synthesis; four generic certificate theorems and f3Certificate construction emitted clean axioms (only propext where applicable). Fix e951b47c3417eaaea55764a2bb592619973a134b exposes f3Accept (symbolicEval 0 1 f3Op f3Seed). Corrected PR head f23ce67fe820a77fcd26d9e811a9aef6dfba75ce, rerun pending. Next inspect jobs; merge verified fix, then encode product exclusion in Lean with concrete G table and explicit correspondence to G (do not claim full original G definition formalized by table alone). Official target/lease/credit unresolved; no new external submission.

---

# State — 2026-11-28 UTC

Campaign 4 Wolfram active. W2-AN: exhaustive PR #2 run 46164309258 succeeded (Rust 141038335366, Lean 141038335394). Routine 102 tests plus the ignored frontier test passed separately; exact Rust reproduction: n=11 divergent=6829 exposed=72772 certified=2346 unknown=1, n=12 divergent=29288 exposed=337180 certified=14271 unknown=5; same six origin/tree cases as W2-AC. PR #2 closed without merge. Started F3 positive-half formalization: generic SymbolicSafetyCertificate and four theorems in 14b6507e6b8645319efd1c2127773d9d34b71f33, 23-state F3 table and theorem f3_permanently_protected in adaea4407b9c459e55e0669daf1309cfdd9887a3, audit extension 253890dca97f788ecb253243691f8b689374b346. Independently reconstructed 23-state quotient, 14 contextual pairs, bad set {3}, seed state 16 accepted, accept mask 8126455; no unsafe accepting or forward crossing. Lean finite obligations via decide, not native_decide, still unverified. Internal draft PR #3 https://github.com/sguzman/lemora/pull/3, branch verify/wolfram-f3, head df90624bcccd4a207e3121427ab7eb797aec73b3, additionally audits f3Certificate construction, 66 total axiom outputs. Next poll CI head; repair proof elaboration/decide resource errors; merge only verified fixes. Exclusion of F3 from B=Pre*(G) remains separate unformalized proof. Official target/lease/credit unresolved; local Codex dispatch handoff persists. No new external submission.

---

# State — 2026-11-28 UTC

Campaign 4 Wolfram active. W2-AM: refreshed official Left to Solve join.txt and current upstream tools/oma.sh, confirmed exact registered target/leased team step required for proofs/notes; no matching Wolfram S-combinator target found in site indexed search or upstream code/PR search (not proof of absence). Site /api/problems?q=Wolfram, q=combinator, /a/sguzman and /api/pending inaccessible here; upstream author:sguzman PR search returned zero results, credit unknown. Official target, lease, checker and email privacy cannot be verified here; no external action taken. Named local Codex dispatch owner with exact verified theorem and bounded query/check instructions in contribution ledger. Started separate internal draft PR #2 https://github.com/sguzman/lemora/pull/2, branch verify/wolfram-frontier, head 81f3fbd8aae2430613d3994d76cc84499a14718b, to run opt-in exhaustive Rust test exhaustive_eleven_twelve_origin_frontier against W2-AC recorded counts. Do not merge expensive trigger into routine CI. Next fetch PR head workflow runs and inspect verifier results; retain ordinary 102/102 passing and 60/60 Lean baseline. No new official submission or credit verified. Prior state historical.

---

# State — 2026-11-28 UTC

Campaign 4 Wolfram active. W2-AL: verified corrected internal PR #1 run 46163889271. Rust job 141037029429 SUCCESS: 102 passed, 0 failed, 1 intentionally ignored exhaustive regression. Lean job 141037029687 SUCCESS: all 60 axiom outputs, no forbidden axioms, only propext, Quot.sound, Classical.choice across the file. parallel_head_factor and observation_parallel_closed axiom-free; observation_safe_iff_permanently_protected depends only on propext. Verified PR head bb82696d31c13c4364b13bb9d9f7f062cf584180 merged as 73191583c5fec3a73871c1f2902e41bf1355fbae; main Foundation.lean, symbolic.rs and workflow blob SHAs match tested head. Formal observation equivalence now kernel checked. Analytical F3 exclusion, frontier classification and novelty not fully Lean formalized; ignored exhaustive Rust regression has not run. Next actively reconcile official Left to Solve target/lease/checker and prepare eligible scoped contribution, then run opt-in frontier regression or formalize F3 recurrence. Do not claim prize solution, novelty or official credit without evidence. No upstream submission verified.

---

# State — 2026-11-28 UTC

Campaign 4 Wolfram active. W2-AK: internal PR #1 run 46163604374 completed. Rust job 141036148740 SUCCESS: 102 passed, 0 failed, 1 ignored (opt-in exhaustive frontier regression), doc tests 0. Lean job 141036148380 failed at Foundation.lean:736 because spine_argument_unsafe_lift induction hypothesis requires SymbolicSteps argument hs. All 60 axiom outputs emitted, 57 no sorryAx; three affected by this error (spine_argument_unsafe_lift, permanently_protected_observation_closed, observation_safe_iff_permanently_protected). Head factorization and observation_parallel_closed reported axiom-free. Fixed exact error on verification branch in commit bb82696d31c13c4364b13bb9d9f7f062cf584180 (ih hs instead of ih); new kernel check pending. Next fetch PR workflow runs for corrected head SHA, then job logs and verify all 60 axiom entries, zero forbidden axioms; merge/reconcile verified fix to main only after evidence. Do not expand frontier before verified results. Rust warnings: unused variable n and frontier_side dead code; no test failure. Official matched target/lease/checker/credit and novelty unverified, no external submission. Prior state historical.

---

# State — 2026-11-28 UTC

Campaign 4 Wolfram active. W2-AJ: solved CI visibility blocker using an internal draft verification PR #1 (https://github.com/sguzman/lemora/pull/1), branch verify/wolfram-observation, workflow-only commit a104f3561bc5d6d990cdc937572d929fac7aeb26 enabling existing Nix-first jobs on internal PRs. Verified PR-triggered run 46163604374 (https://github.com/sguzman/lemora/actions/runs/46163604374) is in progress; Rust verifier job 141036148740 running cargo test, Lean job 141036148380 restoring cache before setup/check. Bootstrap run 46163604449 also in progress. Static audit of branch: 60 theorem declarations with matching print axioms and CI names, zero missing and zero standalone sorry/admit/axiom lines; 69 symbolic.rs test declarations including opt-in exhaustive test. This is static inspection only, not successful compilation/kernel acceptance. Main still contains prior proofs; workflow change not merged. Next poll run jobs by ID, obtain logs for failures and repair on verification branch, then reconcile verified changes to main. No need for human action; no external PR, official submission or credit. Do not expand frontier before checking actual results. Local executables cargo/rustc/lean/lake/nix/gh absent; direct Actions webpage unavailable, but PR connector now works. Novelty and official eligibility unresolved.

---

# State — 2026-11-28 UTC

Campaign 4 Wolfram active. W2-AI: drafted full Lean formalization of W2-AG observation characterization using existing Template, SymbolicStep, SymbolicSteps, Parallel and Unsafe. New HeadStep/HeadSteps, SpineParallel, SpineArgument, BadHead, ObservationClosed, ObservationSafe (union of all observation-closed predicates), PermanentlyProtected. Sixteen theorem drafts including parallel_head_factor, spine_parallel_head, observation_parallel_closed, observation_safe_left, observation_safe_not_unsafe, spine_argument_unsafe_lift and observation_safe_iff_permanently_protected. Commits faaabe625b4c61bfc70af59f9bb9e6c664b63c7b and 179effa6a0b211e452cc9b7560c2169762b59b9e; CI axiom audit extended f40ab085cf846e556fd314a36756160a8b91067d. No sorry or new axioms introduced in drafts. Lean/Cargo/Nix unavailable in current container, and existing workflow lookup only exposes PR runs; no kernel or current Rust execution verified. Next obtain actual CI results if available, fix compile/elaboration errors, and audit historical Rust tests, then prioritize eligible scoped official contribution delivery. Do not expand frontier until verification backlog addressed. Novelty and official target/lease/checker/credit unresolved; no submission verified.

---

# State — 2026-11-28 UTC

Campaign 4 Wolfram active. W2-AH: relaxed correlated tower parameters in W2-AG to independent regular grammar, determinized 37 reachable states, minimized to 24 (23 accepting). Exact head relation 22 pairs, argument relation 177 pairs, zero accepting-to-rejecting observation edges and zero accepting applied-hole heads. Ordinary contextual relation has 44 pairs and three forward crossings, so language is observation closed, NOT ordinary inductive; W2-AG gives permanent protection nevertheless. Initial 25-state grammar failed one minimized head crossing because first F argument was restricted to positive tower; broadened to full Z and removed redundant F1 production, verified exact audit. F5 and F(0,0) directly accepted, F1 reaches F5; F2/F4/F6 safe via earlier lifting/substitution. Generic observation_audit and literal 24-state table committed 8f763183bb9b4990fffb52b41b5caa139533c3bf, Rust test not executed. Next consolidate current theorem/CI backlog and formalize observation theorem or its key factorization; do not expand frontier enumeration before verification. Novelty, official eligibility and submissions unverified. Prior state historical.

---

# State — 2026-11-28 UTC

Campaign 4 Wolfram active. W2-AG: head-observation characterization of permanent protection proved using parallel-step head factorization. Each parallel reduct t=>u factors as finitely many head steps t->h* v then pointwise parallel reductions of the arguments of an identical head spine. The greatest observation-safe class (head contraction and descent into any spine argument, no applied-hole head) is parallel closed by coinduction, hence exactly actual permanent protection. Applied to W2-AF: finite phase schemes F/K/W plus pure terms, inert leaves, and pure QQQ shields; append any finite list of members to head-active phases/shields. All phases head-closed and spine args pure/H/spawned W or trailing members; W0 transitions to shield. Thus F1,F5 permanently protected, F2 frozen wrapper, F4 protected substitution, F6 appended pure S. Together with F3 all six frontier cases are now proved safe. Full actual protection classification through 12 leaves: 426,575 divergent origins at 11–12 leaves, 409,952 exposed and 16,623 protected, including six analytical resolutions; normalizing and multi-mark cases follow earlier theorems. Not completeness of B (F3 outside B). Independent checks: 34,491 templates /40,026 parallel pairs through six leaves, all factorized; 335 phase/argument controls. Rust head_observation_search and two tests committed 507824fd47a9ca4f75cc12d7fa74f3cc974c53af, unexecuted. Next derive a regular head-observation certificate for generalized frontier family using independent tower parameters or analyze exclusion from B, then consolidate the milestone and formalization/CI backlog. Novelty, Lean formalization, push CI and official eligibility unresolved; no submission verified.

---

# State — 2026-11-28 UTC

Campaign 4 Wolfram active. W2-AF: exact head macro recurrence for F1/F5 remaining frontier family. Define Z0=S(SS)(SS), Z_(n+1)=SS Z_n; F(i,j)=S x (z x) S H, z=Z_i, x=Z_(j+1). F1 enters F(0,0) in 3 head steps, F5 in 2. In 5 head steps for i>0 or 6 for i=0, F(i,j) -> F(i-1,j) W or F(j+1,j+1) W, where W=(Z_j S)((z x)S)H. Infinite protected head-only trace proved, NOT arbitrary-contextual protection. Side obligations W_k=(Z_k S)((z x)S)H for fixed i,j satisfy W_k ->^3 K W_(k-1) (k>0), K=z x S H; K reaches next F in 1/2 steps; W0 -> (SSS)(SSS)((z x)S)H, QQQ-shielded. Independent JS 25 F macros, 25 K macros, 20 side identities verified. Rust constructors and two tests committed c18b63eea27ad8c618761301b3e377a494dc10f8, fixed fixed-x side index dd832e5df1d8dbd83c1cdc3aa24ff64f46af074b; unexecuted. Pure prefix of F1 reaches head arity 2 after 6 steps, so earlier pure-left shield approach cannot solve it. Next prove contextual safety of recursively spawned F/K/W components, e.g. establish a sound head decomposition theorem or regular inductive invariant; F2 frozen wrapper, F4 protected substitution if F1 safe, F6 extra application requires head-boundary argument. Five candidates still unknown; F3 resolved. Novelty, CI, full formalization and official eligibility unresolved; no submission verified.

---

# State — 2026-11-28 UTC

Campaign 4 Wolfram active. W2-AE: converted F3 recurrence into a regular inductive safety language using normal forms N, V grammar, active-prefix class C, and frozen contexts F. Independent JS powerset grammar saturation: 25 reachable states, 23 accepting; minimum 23 states, zero unsafe accepting states, zero forward crossings. F3 accepted; the other five frontier cases rejected by this new direct recognizer (not classified unsafe). Rust f3_recurrence_algebra and regression committed b96dbde7ab292194d13fd8e463eb3d8bc419b503, unexecuted. Union with G is a strictly stronger regular inductive certificate since F3 lies outside Pre*(G); closure under substitution and predecessors is sound, not known complete. Next analyze F1/F5 common head-divergence family; derive recurrence or stronger invariant and use F2/F4/F6 context relations. Full formalization, novelty, CI and official eligibility unresolved; no submission verified. Prior state historical.

---

# State — 2026-11-28 UTC

Campaign 4 Wolfram active. W2-AD: rigorous counterexample to completeness of B=Pre*(G). F3 = (S (S S) S) D, D=S P (S H), P=S A S, A=SSS. Two contractions yield S(SD)(D(SD)). V ::= S D | S V (S V), independent children. Each D z (z in V) has a finite unique-redex protected macro to D w (w in V) with normal trailing arguments; proof by descent along first V child. All active stages have exactly one redex; frozen outer contexts preserve uniqueness. Thus permanent protection. Independent G quotient calculation: V states exactly {4,1}, D state 1, both D z states 3 rejecting; G forward closed, hereditary. Every macro endpoint rejects, so no intermediate or initial term enters G. F3 safe outside B and every G_k/J_k, including unbounded union. Five concrete macro controls independently verified (max 7 steps). Rust seed and two regression tests committed 1017fb5e44bf4c1cc4a26618deeb5f95e0a44d84, unexecuted. Next generalize the V recurrence into a regular safety certificate, examine remaining five related head-family frontier candidates. External novelty, Lean formalization, current CI and official contribution eligibility unverified; no full prize solution or submission verified. Prior state historical.

---

# State — 2026-11-28 UTC

Campaign 4 Wolfram active. W2-AC: exhaustive eleven/twelve-leaf divergent classification, independent JS from committed tables: 6,829/29,288 divergent trees, 75,119/351,456 origins; respectively 72,772/337,180 exposed, 2,346/14,271 entered G, 1/5 unknown. Combined 426,575 origins, 409,952 exposed, 16,617 certified, six unknown, no conflicts. Initial cap 40 rounds / 12,000 nodes; deeper single-mark DAG checks (300 rounds /180,000 nodes) still unresolved, five related to one head trajectory, sixth slower-growth case. Exact six inputs/indices and budgets retained in SYMBOLIC_CERTIFICATION.md. Opt-in Rust regression reuses materialized G across enumeration, commit edd0b9321d375bc2a45a869b8a9eeabdb8ed0a41; not executed. Next analyze sixth case, 12-leaf (((S(SS))S)((S((S((SS)S))S))(SS))) with final origin marked, whose head path stalls after two steps; look for regular inductive safety and G exclusion. Then analyze common 11-leaf head family and wrappers. No unknown is a counterexample yet. General completeness, novelty, CI, formalization and official eligibility unresolved; no new submission verified. Prior state historical.

---

# State — 2026-11-28 UTC

Campaign 4 Wolfram active. W2-AB: simultaneous G-entry/exposure classification on a shared labeled pure development DAG, caching the 26-state G evaluation of each single-origin projection per node. Independent JS enumeration through ten leaves: 6,918 pure terms, 1,800 divergent by Waldmann table, 17,636 initial origins in divergent terms; 329 certified by entry into G (109 immediately), 17,307 exposed, zero unknown/conflicts/node caps, at most 22 rounds (40-round/12,000-node budget). Thus B agrees with actual permanent protection on every template with pure erasure through ten leaves, by W2-AA/W2-P and the already proved normalizing case. Separate exclusion search: products of pure head summaries retaining 3/4/5 argument flags with G restricted to pure terms, excluding arity <3 and G(LH) acceptance, had 68/104/170 states, 269/777/2,600 exact contextual pairs, empty inductive kernel in each; no exclusion witness, not proof of completeness. Rust classify_origins and two tests committed 4338762c1a94936f6d4698782d12ded5f27adf63, not executed. Next extend the bounded classification to eleven and twelve leaves and inspect any unresolved single-origin trajectory; search stronger exclusion invariants if needed. General B completeness/regularity, external novelty, formalization, CI and official eligibility unresolved. No new submission verified. Prior state historical.

---

# State — 2026-11-28 UTC

Campaign 4 Wolfram active. W2-AA: exact independent-mark property for G (26-state minimum): 136 reachable triples, 18,496 ordered applications, zero acceptance-equivalence violations; independent JS also verifies zero forward crossings. For B=Pre*(G), membership iff each single-initial-occurrence projection belongs to B. Necessity projects a witnessing path; sufficiency uses actual permanent-protection independence, lifts each projected witness to the original safe template, and joins all finitely many paths by confluence. Forward closure and mark independence of G then certify the joined descendant. Thus regularity/decidability of B equivalent to regularity/decidability on single-occurrence inputs; explicit bottom-up all-single-markings transform (erased state and set of all single-mark states). Rust independent_mark_audit, all_single_markings and two tests committed 5266f6dde5bfa95f00285cf485d6b0704789e4ab, unexecuted. B is also semidecidable by cofinal complete development, including simultaneous per-origin certificate tracking. Next analyze single-mark residual paths, especially divergent examples not reaching G, with a new invariant or nonregularity argument; no need to construct multi-mark alternating automata. General protection completeness, B regularity, novelty, formalization, CI and official submission eligibility unresolved. No new submission verified. Prior state historical.

---

# State — 2026-11-28 UTC

Campaign 4 Wolfram active. W2-Z: independently checked Comp(G)=G by exact synchronous product of the two 26-state minimized algebras, 26 realized product states, zero acceptance disagreements. Consequently B=Pre*(G) is substitution closed: normalize the certified fillers into G first, lift the permanently protected skeleton path into G, then use Comp(G)=G for the resulting instance. B is backward closed by definition, hence contains every J_k; conversely G_k subset J_k by monotonicity. Thus the ordinary and alternating sequences have identical unbounded unions, even though no fixed G_k contains J1. Concrete nine-leaf J2/J3 separating witness extracted, rejected by J2 and one contextual contraction reaches J2: (((((S(SS))S)((SS)S))S)H) -> (((((SS)((SS)S))(S((SS)S)))S)H). Independent JS weighted realizability/pair closure; Rust exact language_equivalent and two tests committed 23d2c4fca4e7ad16babfd181faef95adf5b77a1f, not executed. Next investigate whether B is a regular language or whether there are permanently protected terms outside B; use a structural obstruction rather than growing alternating automata. General protection decidability, eventual alternating stabilization, novelty, full formalization, current CI and official contribution eligibility unresolved. No new submission verified. Prior state historical.

---

# State — 2026-11-28 UTC

Campaign 4 Wolfram active. W2-Y: second alternating extension J2=Comp(J1 union Pre(J1)) completed by independent JS saturation of committed tables. J1 minimum 52 states; reflexive preimage 3,058 compressed summaries, minimum 183; compositional closure 178 summaries, minimum 168 (167 accepting). Exact contextual relation: zero unsafe accepting states, zero forward crossings, 79 backward crossings. J2 is a strict regular inductive enlargement of J1, and J3 strictly enlarges J2; third preimage construction hit 4,000-state cap before completion. No conclusion of eventual stabilization or general completeness. Rust alternating_safety_extension and second-stage regression committed f6616df8986bcdd455e4e8df161408c17457fdc5; tests not executed. GitHub combined status and PR-only workflow lookup for W2-X state commit both returned empty lists, not evidence of passing push CI. Next extract a concrete J2-to-J3 boundary witness and analyze single-mark delayed head activation, or find a smaller stable certificate; avoid simply increasing the global construction cap. Full formalization, novelty and official contribution eligibility unresolved; no submission or prize solution verified. Prior state historical.

---

# State — 2026-11-28 UTC

Campaign 4 Wolfram active. W2-X: generic regular substitution closure of any regular language of permanently protected skeletons. Bottom-up pruning states, cut an entire subtree to a hole only after membership proved, compress by contextual implication. Protected-skeleton projection/lifting works without finite closure: every outside contraction is a skeleton step, and filler reductions preserve their own protection. Thus closure is sound even if seed is not inductive. Independent JS from committed tables: G1 minimum 57 states; its compositional closure J1 has 53 reachable compressed summaries (52 accepting), minimized to 52 states (refinement 19,43,52,52). Exact contextual relation has zero accepting-to-rejecting pairs and 17 rejecting-to-accepting pairs; J1 is inductive by soundness and closure audit, but incomplete by backward crossing. J1 contains G1 and all T_n from W2-W, even n arbitrarily large, so no fixed G_k contains J1. Independent finite controls T_1..T_12 all accepted, G1 only T_1. Rust generic compositional_closure / forward_crossings / is_protection_invariant and two tests committed 8938aa0b9b34023e05a260f96066ff54fbfdcc47; Rust tests unexecuted. Next test alternating exact preimage and compositional closure J2=Comp(J1 union Pre(J1)), determine whether language stabilizes or find an analytical obstruction. CI, full Lean formalization, novelty and official contribution eligibility unresolved; no prize solution or submission verified. Prior state historical.

---

# State — 2026-11-28 UTC

Campaign 4 Wolfram active. W2-W: proved strict growth of G_k (bounded contextual predecessors of G) for every finite k, not just through G3. G is hereditary under subtrees (noncertified child has empty mask and is not pure, forcing empty parent mask), and S u v belongs to G iff u,v in G. Frozen composition S u v reduces only inside u,v, so minimum entry distance to G is additive (including infinity). Base T=(((B B) S) H), B=S(S A), A=SSS, is rejected by G and has exactly one immediate contraction to an accepted term (independent JS checks from committed tables). Define T_0=S, T_(n+1)=S T T_n; exact entry depth n. Independent BFS n=1..6 verified depths 1..6, visited 2,6,20,70,252,924 states respectively. Rust family constructor and bounded exact entry-distance BFS committed 8f5a6f606f2e588758b2155687b5d2e5bedfce33; two tests drafted, not run. The chain NEVER stabilizes at a finite stage; this does NOT imply its union is nonregular (indeed this witness family is regular). Next avoid global bounded-step iterations: construct substitution-closed regular enlargement of G1 or a certificate for unbounded independently evolving components, prove soundness and investigate remaining hard marks. Current CI, full formalization, external novelty and official contribution eligibility unverified; no full prize solution. Prior state historical.

---

# State — 2026-11-28 UTC

Campaign 4 Wolfram active. W2-V: contextual-implication preorder compresses exact reflexive preimage summaries by retaining maximal representatives of successor-state sets, while original state and short head spine remain exact. Independent JS from committed tables: G minimum 26 states; first compressed preimage 776 raw vs 1,379 uncompressed, minimum 57; second compressed preimage 3,494 raw, minimum 166. Both 57- and 166-state automata have exactly five rejecting-to-accepting contextual pairs; strict extensions G0 < G1 < G2 < G3 proved (G3 not materialized). Concrete nine-leaf boundary witnesses extracted for G1 and G2, see SYMBOLIC_CERTIFICATION.md. Generic Rust preorder, compressed_reflexive_preimage and backward_crossings committed 6287618143306a1a7bd9e439059d0746a599498f; two tests unexecuted. Next investigate whether strict growth persists for all k by parameterized delaying families or a stable alternative regular certificate; avoid escalating explicit materialization without reason. General protection decision, novelty, full Lean formalization, CI and official contribution eligibility unresolved. No new official submission verified. Prior state historical.

---

# State — 2026-11-28 UTC

Campaign 4 Wolfram active. W2-U: materialized G head-shield automaton: 225 reachable states (189 accepting), minimized to 26 by contextual congruence (refinement 12,23,26,26); exact contextual relation contains five rejecting-to-accepting pairs. First reflexive preimage G union Pre(G): 1,379 reachable states (1,277 accepting), minimized to 57 (28,50,57,57); strict inclusion proved by exact reachable summaries. Second preimage exceeded 1,500-state cap; no stabilization conclusion. Generic materialization/preimage/quotient/backward_closed implemented d51cb6f9e674fba72ca15eb4538de30a90806936, two Rust tests unexecuted. Independent small multi-label materialization 81 states; all 3,873 templates and 432 contextual contractions agree with concrete successor-state sets. Next determine strictness of second extension via exact 57-state pair relation, investigate sparse/on-demand or symbolic subset compression before attempting much larger explicit automata. No unbounded regularity, general protection decision, novelty, formalization, current CI or official contribution eligibility verified. Prior state historical.

---

# State — 2026-11-28 UTC

Campaign 4 Wolfram active. W2-T: settled both remaining initial nine-leaf hard cases from W2-R. B=SS, A=SSS; terms (A B S B)H and (S B S S S B)H. Pure prefixes reach head arity two in 9/10 head contractions, so perpetual head divergence cannot certify them. Full marked terms reach G-certified 52-leaf descendants in 10/11 head contractions respectively (independent JS execution; all intermediate terms protected). Confluence and persistent unsafety certify initial safety, although G rejects both initial terms. Bounded head_predecessor and generic exact one-step concrete successor-state summary implemented c53df6292e8061ff2e45f9b91d01d1bbcbe7382d; two Rust tests unexecuted. Independent 3,873 templates / 432 contextual steps, zero exact summary discrepancies. Exact one-step preimages of arbitrary regular languages are regular; finite bounded preimages via iteration, no unbounded closure theorem. Next materialize budgeted generic preimage automata and test whether bounded preimages stabilize or further hard counterexamples remain. Current Rust/Lean CI, full formalization, novelty and official contribution eligibility unverified; no new submission or prize solution. Prior state historical.

---

# State — 2026-11-28 UTC

Campaign 4 Wolfram active. W2-S: 37-state pure head-shield algebra, retaining Q, first three head-argument Q flags, QQ and QQQ-prefix. Exact contextual saturation 239 pairs; maximal forward-closed kernel excluding arity <3 has 18 states, including both QQQ-prefix and new guarded states. Extended regular class G generated by pure terms, inert leaves, finite protected skeleton substitution and applications of certified left/right operands with left erasure in head kernel. Proof by membership derivation and no boundary contraction. Both W2-R counterexamples now certified without rewriting. Independent JS enumeration through 11 leaves: 23,714 pure trees, 8,629 divergent, 92,755 single-origin markings of divergent inputs; old rejects 91,913, new rejects 91,779, 134 gains (1 at nine,14 at ten,119 at eleven), zero losses. Rust head_shield_algebra / HeadShieldProtection + three tests committed d9bbec4e15126a3858d636db9b4601ba23dd2645; tests not executed. First of previous three hardest prefixes certified; second and third remain outside current head kernel. Full theorem informal, current CI and novelty unverified. Next characterize their head obligations / enlarge kernel with stronger argument features, test generic safety completeness; no prize solution or official submission confirmed. Prior state historical.

---

# State — 2026-11-28 UTC

Campaign 4 Wolfram active. W2-R: COUNTEREXAMPLE to completeness of compositional C / 19-state certificate. Let A=SSS, H inert. The 9-leaf term (S A S A) H is rejected by C but reduces inside its pure left operand in one step to ((A A)(S A)) H. Left operand belongs to Waldmann QQQ (Q contains pre-redex S x y); Q and QQQ proved closed under all contextual steps, so its spine stays >=3, blocking the outer H application forever. Confluence and persistent unsafety lift safety backwards to the 9-leaf input. Simpler direct witness (A A A) H has 10 leaves. Independent JS verified both C rejections and QQQ membership; 6,918 pure trees through 10 leaves, 6,733 Q steps including 15 QQQ steps, zero violations. Provenance search through 11 leaves: 23,714 pure trees, 8,629 divergent, 91,913 uncertified origins, 1,834 unresolved under 64 rounds/20k DAG cap; extended first three nine-leaf cases to 209/81/82 rounds under 500k nodes without exposure of rightmost mark. Only first rigorously classified here. QQQ criterion attributed to Waldmann 2000 as reproduced in Dance of the Starlings Theorem 4 pp10–11, inspected PDF images. Rust shield classifier and three tests 650fb3aebba24e9ae6988c67f59be5b3820bee43, unexecuted. Full formalization and novelty unknown. Next incorporate QQQ shielding into a larger regular compositional invariant, distinguish prior art vs own results, and check whether it captures other unresolved cases. General protection decision, prize problem, CI and official submission eligibility unresolved. Prior state historical.

---

# State — 2026-11-28 UTC

Campaign 4 Wolfram active. W2-Q: exact simultaneous single-origin exposure semidecision on the pure complete-development orbit, by tracking original leaf identities through duplication and deletion. Before first exposure, each single-hole projection commutes with a full development; hence first exposure is detected at the same round as in its inert symbolic trajectory. Unexposed origins at a pure normal form are permanently protected; divergent unexposed origins remain unknown. Hash-consed provenance DAG implementation 0f7f076d6182e3fd5802b1c602fad0d9c0192c44, cumulative node/round caps, two Rust tests unexecuted. Independent JS unfolded enumeration through seven leaves: 197 pure terms, 1,275 marked projections, zero discrepancies through eight rounds, 193 normalizing trajectories completed. Next analyze unresolved rejected single origins on divergent pure trajectories, derive finite residual/context obligations or prove a permanently protected rejected example. General completeness, novelty, full Lean formalization, current push CI and official submission eligibility remain unverified. Prior state historical.

---

# State — 2026-11-28 UTC

Campaign 4 Wolfram active. W2-P: exact independent-mark reduction for actual permanent protection (projection/lifting at protected templates); C likewise decomposes over initial marks by exhaustive 19-state quotient triple product, 101 reachable states / 10,201 ordered applications / zero acceptance equivalence violations (66 first-coordinate accepting, 35 rejecting). Hence C completeness iff complete on single initial marked occurrences, so multi-mark counterexample searches redundant. Implemented audit_mark_union and uncertified_mark_addresses with bottom-up pure state/top-down context maps in 5dcfb492b84827cc9ebf98a955701dea32c687b8; three Rust tests unexecuted, prior push CI unverified. Full proof informal, novelty unverified. Next derive exact single-mark residual/context obligations or find a distinct invariant certifying a rejected single-mark term. General permanent-protection completeness and prize problem unresolved. No new official submission or credit verified. Prior state historical.

---

# State — 2026-11-28 UTC

Campaign 4 Wolfram active. W2-O exact finite audit of compositional C: 51 realized summary states, 132,651 root triples, 35 contextual pairs; zero forward/backward acceptance crossings and zero unsafe accepting states. Minimization refinement 10,17,19,19 yields minimal 19-state recognizing algebra, all 6,859 S identities hold. Independent JS checks, Rust materialization 3c90fb3d5098ed54fc7dc8be5718f67aeb4fd866 and minimizer 39e637aa823b6ccaad20682de3ff4ac223612444; three Rust tests pending. This rigorously excludes the W2-N predecessor-separation strategy at any size. General safety of rejecting terms unresolved; next direct exposure proof or distinct invariant witnessing permanently protected rejected term. Generic exact preimage for other languages still unfinished. Local Rust/Lean absent, CI unverified, novelty pending. Official protocol checked, profile inaccessible and no exact official target/lease/submission verified. Prior state historical.

---

# State — 2026-11-28 UTC

Campaign 4 Wolfram active. W2-N: exact multi-constant finite-algebra contextual state relation and unsafe states; maximal protected forward-closed state union via backwards closure. Existence of a certificate in some finite algebra iff regular inductive separator exists. Implemented SymbolicAlgebra 030645ecde24a0944b73c106ba0a33036128dc9e with three Rust tests pending CI. Independent 3,873 templates / 432 steps agree with exact three-state example. Separation search: 90,316 protected single-hole templates through 11 leaves rejected by C; none had a one-step C successor. Not a completeness proof. Next exact one-step preimage automata / inverse contraction with differing duplicated-subtree prunings, or invariant beyond C. Local Rust/Lean tools absent, push CI unverified, full proof informal, novelty unknown. Official join.txt retrieved; profile unavailable, no matched target/lease/submission/credit verified. Prior state historical.

---

# State — 2026-11-28 UTC

Campaign 4 Wolfram active. W2-M: regular substitution-closed perpetual-protection class C generated by pure terms, inert leaves and arbitrary finite protected skeletons with certified fillers. Exact bottom-up probe-state mask recognizer, linear time for fixed algebra; forward closure proof by protected skeleton projection. Strictly extends frozen domain: S S S (S H Z) with Z pure divergent Zachos seed, actively duplicates infinite marked component, old rejects/new accepts; both immediate successors certified. Independent JS 20,134 small templates, 838 certified, 273 outgoing steps, zero invariant violations; small range alone no strict gain. Rust 0a2200d75659e9ec2142cd53d2d3996ae9969fbb and three tests pending CI. No Rust/Lean toolchain in container; Actions web page unavailable. Full proof informal, novelty unverified. Next generic multi-constant regular safety certificates / exact bounded backward exposure and example outside C. Official join protocol reread; profile inaccessible and no matched task/lease/dispatch confirmed. Prior state historical.

---

# State — 2026-11-28 UTC

Campaign 4 Wolfram active. W2-L: stronger exact regular finite protected closure classifier using normal probe p=S(S((SS)S))(SS), seven leaves, state 30 of published normalization algebra; p applied to any pure S argument rejects. Substitute p for all holes: substituted normalization iff finite protected closure; linear-time bottom-up recognizer without reduction. Also regular sufficient perpetual-protection domain closed under frozen S unary/binary contexts with arbitrary pure divergent and finite protected arguments. Implementation 48aa93f3f7d3bf44089b7c8375689b4f2fce925f. Independent 20,134 templates through 7 leaves (836 accepted, 19,298 rejected; 256 nonnormalizing erasures), zero discrepancies. Four new Rust tests pending CI; full proof informal, prior normalization theorem attributed, novelty unverified. Next exact multi-constant algebra certificates and completeness/interaction frontier; verify outstanding push CI when accessible. Contribution ledger updated; no verified official submission. Prior state historical.

---

# State — 2026-11-28 UTC

Campaign 4 Wolfram active. W2-K: complete-development trajectory cofinal for symbolic S via parallel triangle property; persistent exposure reachable iff witnessed on that single trajectory, with no normalization premise. This is a semidecision only. Independent JS 3,238 templates / 3,998 parallel pairs, zero failures. Rust implementation 43796036cd62288c1d1728ebba78a96b47e23ce4, three new tests; six supporting Lean drafts 1ec297613c1ad00e2b83ad567cbcfe67659173f8. CI audit extended; push CI not independently verified. Full triangle/cofinality proof informal, standard technique acknowledged, novelty unknown. Next build exact multi-constant finite-algebra safety certificates and investigate completeness on infinite symbolic domains. Contribution ledger: no verified official match/dispatch. Prior state historical.

---

# State — 2026-11-28 UTC

Campaign 4 Wolfram active. W2-J: exact protection-only classification for decorated infinite Zachos configurations: holes in the active pair eventually expose; holes confined to frozen tower siblings never expose. JS independent finite controls 775 marked pairs of tower levels 0..2, all exposed within 14 steps. Rust classifier and two tests committed 1a61426fd2b2c386ac3d5f4af4f7689986bae82c. Four Lean drafts of unsafe persistence/common descendant criterion committed 09bb4f2086294655088024b88b991e3fb4673c10, CI axiom checks added d81a4402c9bd8b8e542df1aad285417e8e696213. CI connector returned empty PR-triggered run lists for prior commits, so W2-G onward Rust/Lean status remains unverified. Next verify actual push CI if accessible, extend protection-only decision to broader active skeletons (fair reduction or finite-state mark tracking); full decorated theorem informal, novelty unknown. No official target/lease/checker match or submission verified; existing Codex dispatch ledger updated. Prior state historical.

---

# State — 2026-11-28 UTC

Campaign 4 Wolfram active, Sun parked. W2-I: recovered published Waldmann Fig.11 table (Dance of the Starlings p16) with rejecting sink 38; independently checked all 59,319 root identities and exact normal-form state set 0..37 in JS, zero discrepancies. Rust integration 4a066ca55764c74763f91358b6a635f0ada13985. New single-path finite protection decision theorem: unsafe Hole(i) u subtree persists under symbolic rewriting (non-erasing, fixed rule spine headed S); symbolic system orthogonal and strongly normalizing if erasure normalizes; every descendant reaches unique symbolic normal form. Thus combined finite/protected property needs only erasure test plus one symbolic normalization path, not full BFS. Implemented classify_protection in 43616cc26e1cd2f531d50e913c257a23f2c6ef02. Five new Rust tests pending CI; W2-G/H CI not yet confirmed. Published completeness relies on Waldmann, single-path argument informal and novelty unverified. Next verify Rust/Lean/manuscript CI, formalize persistence and investigate infinite active-region holes. Official join protocol reviewed, profile inaccessible, no exact official target/lease/submission verified; ledger handoff updated. Prior state historical.

---

# State — 2026-11-28 UTC

Campaign 4 Wolfram active, Sun parked. W2-H: derived exact normal-form state grammar and maximal realized-state forward-closed divergence certificate for any finite algebra; implemented normal_form_states, certified_divergent_states and explore_certified with four regression tests in c396262d890c5b7e70ac504f6b7e47272b7457eb. W2-F Lean job 141012318533 confirmed all 32 audited declarations, permitted axioms. W2-G CI still unverified. Published normalization automaton located (Barendregt et al. Fig. 11, https://www.cs.ru.nl/~henk/BEKW.pdf, printed p16); inspected screenshot. Initial manual transcription failed 141 of 39^3 model identities and was discarded; direct PDF download blocked by DNS. Do not treat approximate table as exact. Next obtain/check exact table (or primary regular grammar), test model and normal-form acceptance, then integrate complete finite protected classifier; inspect active-hole infinite skeletons thereafter. Official join protocol reviewed; no exact official target/lease or qualifying submission verified. No universality, novelty or credit claim. Prior state historical.

---

# State — 2026-11-28 UTC

Campaign 4 Wolfram active, Sun parked. W2-G: finite protected symbolic closure is decidable via erasure to S and Waldmann's normalization theorem (weak=strong), no cycles and finite branching; protection alone for nonnormalizing erasures remains open. Implemented general Rust symbolic closure explorer and conditional exact future-state union (Complete/Unsafe/Budget), not total normalization precheck. See SYMBOLIC_CERTIFICATION.md. W2-F verifier 141012318724 and manuscript 141012318610 passed, Lean 141012318533 pending at inspection. Added five Rust tests and two supporting Lean drafts, updated manuscript. Next integrate exact published normalization grammar; investigate infinite protected skeletons with active-region holes. No general universality, prize, novelty or official credit verified. Prior state historical.

---

# State — 2026-11-28 UTC

Campaign 4 Wolfram active, Sun parked. W2-F protected-hole symbolic skeleton theorem: exact descendant-state sets by union over protected symbolic descendants with independently reduced hole occurrences. Finite protected closure gives regular domain construction and exact safety languages. Specialized two-phase head activation S(SS)yz with y,z arity<=1 now implemented; root contraction creates another active root, then frozen skeleton. See PROTECTED_SKELETONS.md. W2-E Rust 31/31 passed (141011772199), W2-D Lean 24 passed; W2-E Lean and manuscript pending at inspection. Three new Rust tests, three Lean drafts, manuscript updated. General explorer not implemented and full automata proof informal. Next bounded symbolic explorer, then unbounded protected skeletons/function-position interaction. No novelty, general universality, prize or official credit verified. Prior state historical.

---

# State — 2026-11-28 UTC

Campaign 4 Wolfram active, Sun parked. W2-E compositional regular domain D with arbitrary independent active components and nested guarded duplication of nonnormalizing terms: D includes K, S, S u, S u v, S S y z for y=S or S a, all child configurations in D. Exact future-state set for guarded duplicator is union of pre-root states and independently reduced post-root copies. Relative backward-event and safe languages effectively regular, separator completeness on D, not arbitrary pure S or fixed scheduling. See COMPOSITIONAL_DOMAINS.md. Previous corrected Rust 27/27 passed (141011309598); W2-C Lean 21 declarations passed; W2-D Lean/manuscript pending at inspection. Four new Rust tests, five Lean drafts, manuscript extension pending. Next investigate head activation with spine-one first argument and phase closure. No novelty, general universality, prize or official credit verified. Prior state historical.

---

# State — 2026-11-28 UTC

Campaign 4 Wolfram active, Sun parked. W2-D regular backward-event language on entire tower configuration family K: active pair T_k T_l and arbitrary frozen S T_r wrappers, unique redex/forward closure. Exact finite bottom-up future-state summary implies effective regular safety language and separator completeness for all inputs in K, not arbitrary S. See ZACHOS_CONFIGURATIONS.md. Rust on-demand evaluator (not full materialized automaton), 4 new tests, 3 Lean structural drafts. W2-C Rust failed E0282 missing closure argument types, fixed this commit; prior 20/20 Rust and 15 Lean verified; W2-C Lean/manuscript pending at inspection. Updated manuscript. Next extend to independent products under frozen contexts then investigate interacting redexes. No general universality, novelty, full formalization, prize or credit. Prior state historical.

---

# State — 2026-11-28 UTC

Campaign 4 Wolfram active, Sun parked. W2-C exact regular-event decision on unique infinite Zachos orbit, seed AA with A=S(SS)(SS). Finite macro tuple (tower state, context transformation, per-state powers, exact offset-state sets) evolves deterministically, decides all regular events on this orbit by repeat detection, no concrete size bound. Orbit closed form prior art in pinned Forage409 source inspected; finite-state algorithm independently derived, novelty unverified. See ZACHOS_EVENTS.md. Previous Rust 141010266959 passed; previous Lean and manuscript pending at inspection. New 3 Rust tests and 6 supporting Lean drafts, manuscript extended. Complete orbit/finite macro argument informal. Next actual regular inductive separator construction or counterexample on rigorous infinite orbit; no general decision, universality proof, prize or credit. Prior state historical.

---

# State — 2026-11-28 UTC

Campaign 4 Wolfram active, Sun parked. W2-B complete bounded-slice event subclass: for a checked regular inductive invariant I containing t, if I∩H or I minus H is finite, compute exact leaf bound via live grammar cycle detection and DP, then finite BFS (crossing bound is negative pruning or positive event respectively). Negative cases have explicit regular inductive separators. Both detector/complement can be infinite; general completeness unresolved. See BOUNDED_SLICES.md. Previous 16-test Rust verifier 141009593020 passed, manuscript 141009592617 passed; previous 3 new Lean theorems pending at inspection. New 4 Rust tests, 2 Lean drafts, updated manuscript pending. Next broad invariant construction or rigorously characterized infinite orbit obstruction. No novelty, prize or official credit verified. Prior state historical.

---

# State — 2026-11-28 UTC

Campaign 4 Wolfram active, Sun parked. W2-A: exact existential one-step finite-algebra pair saturation (shared duplicated z-state), exact regular forward-closure test, sound negative certificates; product refinement proves existence of such a certificate iff regular inductive separator exists. Unbounded S regular-event decidability remains unresolved: no general separator-completeness theorem. Concrete three-state diagonal counterexample and parity false-positive diagnostic. Waldmann 2000 Theorems 55–56 and deterministic diagonal backward closure inspected in full extracted text; PDF screenshots blocked 403. Genet 2018 general completion prior art noted. Initial Rust job 141008979510 passed 12/12; Lean 141008979809 pending at inspection. Four new Rust tests, three Lean drafts, first LaTeX draft pending CI. See REGULAR_SEPARATORS.md. Next investigate constructive separator families or obstruction to regular separability, not generic completion assumptions. No novelty, prize or official contribution credit verified. Prior state historical.

---

# State — 2026-11-28 UTC

Campaign 4 Wolfram active, Sun parked. W1 independent Rust and Lean model committed: exact address contraction, five fixed orders, size-preflight and budget-aware fixed-target BFS, separate leaf-split automaton closure. Twelve Rust tests and ten supporting Lean declarations drafted; CI pending, no verification claimed. See problems/wolfram-s-combinator/REWRITE_MODEL.md. Corrected stale top-level active/campaign queue fields from transition. Next verify CI and study regular-event automata for S, especially duplicated-argument correlation; audit Waldmann prior art. No full prize solution or official credit verified. Prior state historical.

---

# State — 2026-11-28 UTC

Campaign 4 Wolfram active, Sun parked. W0 controller audit at pinned Forage409 fd31dfb0: inspected actual pfSelectAddress/pfSelect/PFTrace, halt/readback, trivial-rule controller theorem and shortcut monograph sections. Selected trace equivalence not unrestricted reachability. Independent elementary results: unrestricted leaf splitting regular-event reachability decidable by bottom-up possible-state closure; finite/bounded accepted-size pure-S event reachability decidable by nondecreasing leaf count. Unbounded regular-event S and ordinary fixed-order dynamics remain unresolved; no independent competitor kernel replay, committee adjudication, or novelty/prize claim. See problems/wolfram-s-combinator/CONTROLLER_AUDIT.md. Next W1 independent minimal Rust/Lean rewriting model and exact bounded reachability, leaf-split regular-event reference control; W2 pursue substantive detector reachability or fixed-order compiler. No external submission, no human action required. Prior state historical.

---

# State — 2026-11-28 UTC

Campaign 3 Sun A308734 parked after sustained approach review, no full proof or disproof. Closure and explicit reopening criteria: problems/oeis-308734/CLOSURE.md. Final research head 8fdf24d, 26 commits since selection including policy updates, 36/36 Rust and nine supporting Lean declarations passed in 46154216440; latest manuscript jobs [{"id":141007626945,"name":"latex","status":"completed","conclusion":"success"}]. All files retained, analytical drafts unreviewed, novelty/payout/credit unverified. Campaign 4 Wolfram S-combinator now sole active target per prior owner authorization. W0: sponsor interpretation of ongoing computation, known Waldmann normalizability and Vatan no-K result, very recent public formalization at Forage409/pure-s-combinator-universality-lean4@fd31dfb0f018e41fef08f6d5ddef6344a10d29b1 (Nov 27) verified repository/source, not independently built. Read problems/wolfram-s-combinator/RESEARCH.md; next audit exact controlled universality, trivial-rule controller separation, spurious multiway halts and intrinsic frontier against sponsor criteria. No duplication or external submission; no human action required. Prior state historical.

---

# State — 2026-11-28 UTC

Campaign 3 active: Sun A308734, sustained one-problem research. Owner explicitly approved exhausting credible Sun leads before moving to Wolfram S-combinator. M0 source audit: Banerjee preprint theorem statements and sieve cutoff proof sections inspected; published full text blocked, full independent proof audit outstanding. Almost-prime result does not solve exact smoothness. Elementary four-adic reduction and CRT finite-menu obstruction recorded in FOUNDATION.md. M1 initial exact Rust representation/certificate library and three Lean arithmetic lemmas, CI pending. Next verify tests and formal proofs, then M2 quantify finite-menu obstruction and explore variable-exponent congruence constraints. No new full proof or novelty claim, no prize payout or submission. Prior state historical.

---

# State — 2026-12-01 UTC — A03 suffix-stable continuation push verified locally

Saved checkpoint on `research/frontier14-proof-resume`, based on pushed
checkpoint `6622e67ec0076d737b34a424d037faaf5cfafec4`. Remote branch was
fetched before this checkpoint and matched that base. The suffix-preservation
extension is now documented in the A03 note and campaign ledger.

Lean proves `loSteps_lift_over_argument_suffix`: a guarded strict-LO step
under a source with at least three spine arguments lifts through every finite
left-associated suffix. The specialized theorem
`s_continuation_push_suffix_lo` proves the active-frontier continuation push
remains the selected LO step with arbitrary appended terms, including
reducible terms. Its printed axiom dependencies are `propext` and
`Quot.sound`; no `sorryAx` or `trustCompiler` was reported. The pinned Lean
file check succeeded locally.

The Rust `a03_garbage_frontier` regression passed; output recorded 1,024
positive, 256 zero, and 576 suffix cases (suffix lengths 0–8). These tests
match exact residuals and do not establish that the trailing branch remains
inert or that a complete machine transition exists. Earlier active-frontier
evidence remains below. Next: synthesize a decoder that re-enters one explicit
configuration on both branches and stores the trailing branch as garbage.

Commit and push are being completed for this requested evening checkpoint;
after remote SHA verification, stop work for the night.
## Checkpoint detail — B02 uniform active iterator descent

Current branch: `research/frontier14-proof-resume`, based on pushed checkpoint
`d183eb8dc5416adaa539ba493fff1d9eef05b118`. Frontier14 remains closed; do not
start Frontier15.

The active iterator's exact LO behavior is now formalized for every tower
index and every finite list of retained arguments. `zPositive_active_iterator_drain_args_lo`
lowers one positive layer in four steps and prepends the generated continuation;
`zPositive_active_iterator_descends_to_zero_lo` composes the recurrence to
index zero, with history `[g_0, ..., g_(n-1)] ++ G`; the five-step
`zZero_active_iterator_drain_args_lo` activates the zero body without changing
that history. `zPositive_active_iterator_to_zero_activation_lo` combines both
macros. Focused local pinned-Nix Lean compilation through these declarations
succeeded. The list-context helper audits to `propext, Quot.sound`; the four
iterator declarations audit to `propext, Classical.choice, Quot.sound`, with
no `sorryAx` or `trustCompiler`.

The Rust `b02_zero_wait_base` run exactly matched the ten-step archive prefix,
each four-step positive layer, and the final five-step zero activation for
starting indices 0, 1, 2, and 3; generated suffixes and the right continuation
were included in every residual comparison. The edited example passed
file-scoped `rustfmt --check`. A crate-wide `cargo fmt --check` reports many
pre-existing formatting differences in unrelated files; no broad formatting
was applied. Nix daemon access failed inside the sandbox; the same local
verification succeeded outside it, with no service changes. `paper/b02-tower-iterator.tex`,
`B02_COUNTER_ENCODINGS.md`, and the campaign ledger now record the result and
the remaining boundaries. The six-page paper built twice in the pinned paper
shell without warnings; pages 5–6 were visually inspected. The global
`cargo fmt --check` emitted unrelated pre-existing formatting differences,
while file-scoped `rustfmt --check` passed for the edited example. Nix daemon
access failed inside the sandbox, then the same local verification succeeded
outside it; no service changes were made. Pending commit/push and remote SHA
verification. Next investigate an injective decoder for the retained history
under later strict-LO evolution, especially at the zero-labelled outer frame.
# Historical state — 2026-12-04 UTC — terminal-cell positive expansion formalized

Added `terminalRuntimeCell_positive_expand_lo` to `B06ArchiveDispatch.lean`.
For every `k`, `x`, and suffix, it proves the exact four-step strict-LO path
from `T_(k+1) (B x) (T_1 (B x))` to
`(T_1 (B x) C_k) ((x (T_1 (B x))) C_k)`, where
`C_k=T_k (B x) (T_1 (B x))`; the suffix is preserved. The proof composes the
existing positive tower iterator and generic `B`-iterator lemmas. Pinned
local Lean compilation succeeded, and `#print axioms` reports
`[propext, Quot.sound]` with no `sorryAx` or `Classical.choice`.

At this checkpoint only the inner cell expansion was formalized; the outer
call and record construction were completed in the later positive-macro
checkpoint at the top of this file. The zero boundary remains separate.
Evidence is in `.workspace/b06-lean-positive-cell.log` in this worktree. No
Frontier15.

# State — 2026-12-04 UTC — generalized B06 suffix interface checkpoint

Generalized the B06 resumed LO lemmas for steps 1–16 to accept an arbitrary
caller suffix, retaining `b06ProbeRest` as each theorem's default so existing
fork wrappers remain unchanged. Added a candidate closed suffix by replacing
the final passive hole with the closed partial application `S S S`, together
with syntactic closedness and normal-form helper proofs. The pinned local Lean
compile exited 0; the first and sixteenth resumed-step audits report only
`[propext, Quot.sound]`, and the existing sixteenth-output distinctness audit
reports no axioms. `git diff --check` passed. This checkpoint does not yet state
or prove a 16-step path instantiated with the closed suffix: that is the next
step. No Frontier15. Stop here for the night.

# State — 2026-12-04 UTC — widened B06 grammar and 1,024 LO windows

Added `b06TaggedCallInput_first_step_lo`. For arbitrary tag, payload,
continuation, argument, and finite history, it proves the exact first
leftmost-outermost contraction from the widened `S tag payload continuation
argument ++ history` frame. Its audit is `[propext, Quot.sound]`; the pinned
Lean module compile completed successfully. This theorem does not describe
the second contraction for application-shaped tags. The strict `B`-tagged
two-step macro and the previously proved S-headed continuation closure remain
the only general two-step results here.

The focused Rust probe replayed 1,024 two-contraction LO windows for each of
three seeds (`S`, `B`, and `T₀`) under the widened parser. All 3,072 windows
remained decodable, all first redexes occurred at the expected left-spine
prefix, all selected first and second redex addresses were left-only, and the
continuation shape condition held in every decoded state. Tag transitions
between `S` and applications were observed. Maximum leaf counts were 358,890,
216,880, and 94,474, respectively; one marker remained in each final term.
These are bounded parser/LO observations. The second contraction is not shown
to instantiate the Lean strict B-call macro when the tag is an application,
and these traces do not establish an unbounded invariant, a machine, or
universality. Full transition matrices and address-depth measurements are in
`RESEARCH_CAMPAIGN_LEDGER.md` and the focused Rust probe output from this
checkpoint.

Next: derive and prove the second LO contraction by tag shape, then establish
or refute closure of the widened grammar. Frontier14 is closed; do not start
Frontier15.

# State — 2026-12-04 UTC — S-headed arbitrary-tag second-step lemma

Added `b06TaggedCallInput_second_step_s_head`. Assuming the decoded tag is
S-headed, it proves the next LO step is the first saturated S redex along the
extended spine `spineArgs tag ++ [continuation, payload continuation,
argument]`; the remaining tag arguments and retained history stay in the
returned suffix. The complete pinned Lean module compiled successfully, and
the new theorem is included in the module's `#print axioms` audit. The result
does not cover variable-headed tags or give a uniform application-tag case.

Extended the Rust probe's diagnostics and replayed 1,024 windows for each of
S, B, and T₀. All 3,072 decoded tags were S-headed, and the first and second
redexes matched their predicted left-spine prefixes in every window. Tag
spine-arity buckets (0, 1, 2, 3+) were S: [402,0,578,44], B:
[493,10,68,443], and T₀: [494,10,260,260]. Maximum leaf counts were
358,890, 216,880, and 94,474. These remain bounded empirical observations;
they do not establish closure, a machine, or universality. Frontier14 is
closed and Frontier15 remains prohibited.

Next: prove a complete second-step case split for all widened decoded tags,
or find a counterexample to S-headedness/grammar closure beyond the sampled
windows. Then continue B06 machine-semantic work only if that invariant
survives.

# State — 2026-12-05 UTC — closed-term widened-parser counterexample

Formalized `b06TaggedCallInput_s_head_grammar_counterexample`. The closed
configuration `S B S S S` (`B = S S`) takes exactly two leftmost-outermost
steps to `S B (S B) S`. The result has only three spine arguments, so the
four-field widened call decoder rejects it. The Lean theorem proves both the
exact two-step path and parser rejection; its audit is `[propext, Quot.sound]`
and the complete pinned module compile exited 0. This refutes uniform closure
of the widened grammar even for closed pure-S terms. It does not refute the
three wrapped-payload seed orbits or universality.

Focused literature refresh found no new public update beyond the already
recorded Nov. 26/28 Forage409 v2 and cstrawberry comparison; these are
author-reported results, not independently replayed by this check. See
`LITERATURE_WATCH_2026-12-03.md`.

Next: analyze the next dispatched state in the fixed S/B/T₀ payload orbits.
Extract a stronger orbit-specific invariant over tag arity and continuation
shape; do not rely on arbitrary-tag grammar closure. Keep Frontier14 closed
and do not start Frontier15.

# State — 2026-12-05 UTC — spine-operand refinement remains nondeterministic

Refined the Rust signature diagnostic to include every stored tag and
continuation spine operand's first-argument signature. Over the same 1,024
windows per seed, this yielded 24/22/16 refined state signatures and
37/34/21 distinct signature transitions for S/B/T₀. The edge count exceeds
the state count for each seed, so the empirical transition graph has at least
one state with multiple successors in every run. This is evidence that the
coarse active-spine shape is insufficient to predict the next signature; it
does not refute a payload-aware invariant or determine universality. Filtered
outputs are saved at
`problems/wolfram-s-combinator/search/results/b06-tag-operands-2026-12-05.txt`.

Next include payload-role signatures in the abstraction and test whether
they predict the successor pair. If not, stop enriching a finite shape table
and switch to a symbolic orbit invariant or a fresh data-bearing relay
architecture.

The updated B06 LaTeX source compiled successfully with the pinned `.#paper`
environment to `/tmp/lemora-b06-paper-check/b06-archive-dispatch.pdf` (5
pages, 227,028 bytes). The tracked PDF was not regenerated; the source and
reproduction command are the durable artifact.

# State — 2026-12-05 UTC — fourth data-bearing B06 re-entry

Added `archiveActive_zero_endpoint_BP_wrapped_payload_fourth_reentry`. It
extends the existing six-step retained-history route by two more LO
contractions: the third state has continuation `q = B (B x)`, and the
generic B-continuation lemma yields the fourth decoded call state with
payload `B x`, continuation `secondArg`, and argument `T₀ q secondArg`.
Every older history item remains in the exact suffix. The theorem is uniform
in `x` and the caller suffix, audits to `[propext, Quot.sound]`, and the
complete pinned Lean module compile exited 0.

The focused Rust option `--b06-fourth-reentry-only` compared the first four
decoded states against Lean's formulas for payload seeds S, B, and T₀; all
assertions passed. The filtered strict-parser traces are in
`search/results/b06-fourth-reentry-2026-12-05.txt`. This is an eight-step
data-bearing macro path, not an unbounded machine invariant or universality
result.

The payload-aware shape diagnostic, with bounded spine signatures for
payload and argument as well as tag and continuation, still had 52/44/27
states and 56/58/29 edges for the three seeds. The extra features did not
make the observed relation deterministic. The descriptor experiment is
classified bounded-inconclusive in
`dead-ends/B06-bounded-spine-signature-state.md`; stop expanding that table
until a symbolic orbit invariant identifies which payload roles matter.

Next: analyze `secondArg` in the fourth state and test whether its active
continuation carries a branch-distinguishing datum across another exact
dispatch while preserving arbitrary suffixes. Then check the retained-zero
suffix under unrestricted reduction for spurious observer events.

The latest B06 manuscript, including the eight-step result and bounded
refinement limits, compiled under `.#paper` to a temporary 5-page PDF
(237,541 bytes). The tracked PDF remains unchanged.
