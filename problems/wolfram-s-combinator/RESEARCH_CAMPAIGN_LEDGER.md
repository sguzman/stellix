# Research campaign ledger — initialized 2026-12-01

### B06 archived-level rigidity for the explicit state grammar — 2026-12-07 UTC

Proved that finite transition iterates preserve `resetLevel` and that the
encoded term uniquely determines this field when mode, working counter, and
stack are fixed. `archiveCounterStackState_run_no_reset_recode` states the
result for finite-run endpoints. Fresh Lean audit uses
`[propext, Classical.choice, Quot.sound]`, with no forbidden axioms. This is
specific to the current grammar. Next test the exact syntactic bridge from
the target-labelled stack-growth branch into this machine.

### B06 target stack-growth states are disjoint from counter-machine states — 2026-12-07 UTC

Proved a uniform endpoint separation: target-labelled stack-growth payloads
have spine arity two or three, while counter-machine payloads have arity four.
The theorem accepts arbitrary labels, stacks, phases, counters, reset levels,
and suffixes; a corollary rules out equality for every finite machine-run
endpoint with its complete history. Fresh Lean audit is `[propext,
Quot.sound]`. This parks only the direct endpoint join between these two
grammars, not a bridge through another normalized state representation.

The focused `--archive-stack-counter-bridge-only` Rust trace checked 600
strict-LO steps from target 1 / stack `[3]` against 64 counter-machine
candidates (reset and count 0–3, stacks `[3]` and `[1,2]`, A/B phases). No
match appeared; 91,164 leaves stayed below the 250,000 guard and the marker
remained. This only narrows the sampled intermediate route.

### B06 invocation branches enter the common state machine — 2026-12-07 UTC

Formalized exact zero-branch dispatch/update costs (9 and 10 contractions)
and exact entry into the shared counter/stack state grammar: selector zero
enters `(counter, resetLevel, levels)=(0,0,[3])` in 25 steps; selector two
enters `(2,2,[3])` in 49. `archiveInvoke_counterStack_entry_lo_exact` packages
the branches, and `archiveInvoke_counterStack_finite_run_lo_exact` composes
either with any finite exact state run, preserving all histories and caller
suffix. Fresh pinned B06 Lean check passed; audits use only the recorded
`propext`, `Classical.choice`, and `Quot.sound` dependencies. The focused Rust
entry readback found both states at the predicted offsets and retained two
markers. The chosen reset level remains fixed during the run; arbitrary
program composition and halting reflection remain open.

### B06 explicit counter/stack state machine cycle closed — 2026-12-07 UTC

`archiveCounterStackState_countdown` proves either phase consumes its working
counter in exactly that many state transitions. From A with `counter = d` and
`resetLevel = d`, `archiveCounterStackState_cycle_endpoint` proves the exact
`2d+2`-transition cycle back to A at count `d`, pushing one `3` and preserving
the saved level and older stack. `archiveCounterStackState_cycle_lo_exact`
lifts this through the exact per-transition LO theorem, preserving all
generated history and an arbitrary caller suffix. Fresh B06 Lean compilation
passes; endpoint audit `[propext, Quot.sound]`, LO cycle audit
`[propext, Classical.choice, Quot.sound]`, no forbidden axioms.

The focused Rust replay passed 48 positive decrements, eight A-zero and eight
B-zero boundary cases, and 32 full cycles over its bounded parameter set,
retaining both caller markers. The state grammar still fixes `d`, and its
stack only grows. Next seek an operational level update or a branch-target
bridge within the same encoded grammar; this is not a general compiler or
halting result.

### B06 indexed history candidate extended through the n=10 transition — 2026-12-07 UTC

Extended the existing fixed-orbit strict-LO probe from 500 to 600
contractions, only to check the next predicted transition. The checkpoint
`archiveActive 0 (B^11 frame0)` occurs at step 556 with 212 trailing arguments.
The new history prefix has length 34, matches the exact candidate `P_10`
term-by-term, and the whole suffix ends with the complete previous suffix.
All checks pass; at step 600 the trace has 35,347 leaves, retains the marker,
and remains below the 500,000-leaf guard. Log:
`/tmp/lemora-b06-indexed-depth11-2026-12-07.log`.

This is bounded evidence for one more transition; it is not induction,
nontermination, a machine simulation, or universality. Next prove the indexed
transition and recurrence for arbitrary `n>=2`, or find its first failure.
Frontier15 remains closed.

### B06 base nested-B transition has exact cost 18 — 2026-12-07 UTC

`archiveActive_zero_BFrame_eighteen_lo_exact` proves the base return from
active payload `B(frame0)` to `B^2(frame0)` in exactly 18 strict-LO
contractions, retaining all seven history entries and arbitrary caller
suffix. It composes the uniform exact nine-step prefix, three exact B
expansions, one exact positive tower pair, and a one-step frame activation.
The full pinned Lean module exits 0 and audits the theorem and activation
helper to `[propext, Quot.sound]`, with no forbidden axioms:
`/tmp/lemora-b06-exact-transition-base-2026-12-07.log`.

This is the exact `n=1` base case only. The indexed `P_n` recurrence and
`8n+10` transition for `n>=2` remain open. Next seek an induction from the
post-prefix B-call grammar; if its state fails closure, preserve the first
counterexample and revise the grammar.

### B06 generic nested-B prefix now records its exact cost — 2026-12-07 UTC

`archiveActive_zero_BPower_nine_lo` now has type `LOStepsExact 9` for every
payload `B (B^k (archiveFrame 0))`, preserving the newly generated event and
arbitrary caller suffix. Its path composes an exact five-step zero iterator,
the exact two-step positive tower iterator, and an exact two-step B expansion.
All three audit to `[propext, Quot.sound]`. The full pinned Lean module
compiled successfully with no `error`, `sorryAx`, or `Lean.trustCompiler`:
`/tmp/lemora-b06-exact-bpower-nine-2026-12-07.log`.

This formalizes only the local nine-contraction prefix. The Rust-matched
history blocks `P_n` for `n=2..10` remain candidate formulas; the indexed
transition `H_(n+1)=P_n ++ H_n` and its `8n+10` cost are still unproved.
Frontier15 remains closed. Next attempt that transition by deriving the
post-prefix residual grammar for arbitrary `n`, or record the first precise
failure in the proposed grammar.

### B06 nested history is a suffix chain through depth 10 — 2026-12-06 UTC

The focused pinned Rust run compares the full retained suffixes at consecutive
active `B^n(frame0)` checkpoints for `n=1..9`. Each later suffix ends in the
entire previous suffix, and each new prefix has exactly `3n+4` arguments; all
nine checks pass. Log:
`/tmp/lemora-b06-nested-history-recurrence-2026-12-06.log`.

This sharpens the Lean target to an explicit block `P_n` satisfying
`H_(n+1)=P_n ++ H_n`, `length(P_n)=3n+4`, and an `8n+10`-step active
transition for `n>=2`. The Lean file now defines the candidate explicitly:
with `q=B^n(frame0)`, `q'=B^(n+1)(frame0)`, `s=T1 q`, take `r_0=frame0 q' s`
and `r_j=(B^j frame0) q' s` for `1<=j<=n`; then
`P_n=[s] ++ concat_{j=0}^n [T0 q r_j, (B^(n-1) frame0) r_j (T0 q r_j), q s r_j]`.
Rust confirms these exact block terms against the observed history for
`n=2..9`. Lean proves only the definitional list length (`3n+4`), audited to
`[propext, Quot.sound]`; it does not yet prove that reduction emits the block.
The `n=1` transition remains a separately proved base case.

### B06 nested B-power trace extended through depth 10 — 2026-12-06 UTC

The focused pinned Rust probe now asserts the predicted active prefix and
suffix length through B-depth 10. The additional states are at steps
244/310/384/466 with suffix lengths 94/119/147/178. The formula remains
empirical; no indexed Lean transition has been proved. At step 500 the trace
has 28,177 leaves, retains the marker, and stays below the 500,000-leaf cap.
Fresh log: `/tmp/lemora-b06-nested-power-through-500-2026-12-06.log`.

Formal target: prove for `n >= 0` the transition from active payload
`B^(n+1)(frame0)` to `B^(n+2)(frame0)` in `8n+18` contractions, including
the exact `3n+7` history-prefix increment; otherwise identify the first
structural failure. This is one fixed orbit, not a leaf-count sweep.

### B06 nested B-power checkpoint formula — 2026-12-06 UTC

`archiveActive_zero_BFrame_eighteen_lo` proves the exact active re-entry from
`B(frame0)` to `B^2(frame0)` in 18 contractions with suffix data retained;
the complete Lean module audits it to `[propext, Quot.sound]`. Rust extends
the raw trace to step 200 and asserts active prefixes `B^n(frame0)` and suffix
lengths for `n=1..6`. Observed steps are `16,34,60,94,136,186`; suffix lengths
are `7,14,24,37,53,72`. They match `4n^2+6n+6` and
`(3n^2+5n+6)/2` on those six samples. Evidence logs are
`/tmp/lemora-b06-bframe-eighteen-2026-12-06.log` and
`/tmp/lemora-b06-nested-power-through-200-2026-12-06.log`.

The quadratic formulas and increment `8n+10` remain empirical. Next prove an
inductive depth transition with its exact history-prefix recurrence, or
identify a closure failure. This remains internal research; no external
submission was made.

### B06 positive-relay continuation through total step 33 — 2026-12-06 UTC

`archiveActive_zero_BFrame_seventeen_lo` extends the exact residual path from
13 to 17 contractions: two positive tower steps expose the relay, and two B
steps expose the next frame. Lean audits the theorem to
`[propext, Quot.sound]` in the complete pinned module; log:
`/tmp/lemora-b06-bframe-seventeen-2026-12-06.log`. Rust asserts the endpoint
at total step 33 from the raw frame-zero input and continues through step 80.
The resulting state remains a finite residual; no closed decoder or machine
semantics is proved. No external submission was made. Next characterize the
nested-B family or prove a precise closure obstruction.

### B06 nested zero-frame residual through total step 29 — 2026-12-06 UTC

Extended `archiveActive_zero_BFrame_nine_lo` by two generic saturated-B
expansions. `archiveActive_zero_BFrame_thirteen_lo` proves the exact 13-step
endpoint from `archiveActive 0 (B (archiveFrame 0))`, retaining generated,
callback and event entries before the earlier history. The nested residual is
`u r ((p u) r)` with `p=B(frame)`, `u=T_1 p`, and `r=(frame (B p))u`.
Its axiom audit is `[propext, Quot.sound]`; full-module log:
`/tmp/lemora-b06-bframe-thirteen-2026-12-06.log`.

The pinned Rust probe asserts the corresponding raw-orbit state at total step
29; it passes and continues through step 80. This is a bounded exact
continuation, not a grammar closure or machine simulation. No external
submission was made. Next derive a nested-B state grammar or a precise closure
failure. Artifact paths remain the B06 Lean module and focused Rust example.

### B06 exact zero-frame step-25 residual — 2026-12-06 UTC

Added `B_application_suffix_lo`, the generic two-step LO expansion of a
saturated `B = S S` call under arbitrary caller arguments, and
`archiveActive_zero_BFrame_nine_lo`, which composes it with the zero and
positive tower iterators. From the two-round endpoint
`archiveActive 0 (B (archiveFrame 0))`, the exact residual at nine further
contractions is `tail generated ((frame tail) generated)`, followed by the
new event, existing six-entry history, and arbitrary suffix. Both declarations
audit to `[propext, Quot.sound]` in the full pinned Lean 4.33.1 module; the log
contains no compile errors, `sorryAx`, or `Lean.trustCompiler`.

Rust's focused probe asserts the matching term at total step 25 of the raw
frame-zero trace and then continues to step 80; the assertion passed. This is
one finite residual, not a repeated instruction or computation encoding. The
result and manuscript were updated. No external submission was made; this
remains an internal B06 result with no exact eligible target established.
Next: define and test a state decoder for the step-25 residual and check its
closure under the following dispatch. Dispatch owner: local Codex; artifacts
are `B06ArchiveDispatch.lean` and `search/examples/b06_archive_dispatch.rs`.
Evidence: `search/results/b06-zero-frame-two-rounds-2026-12-06.txt`.

### Owner-requested A00/A01 gate and B06 two-round zero return — 2026-12-06 UTC

The owner-requested opening sequence was checked against the latest clean,
remote-synchronized research branch. A00's current Forage409/cstrawberry HEADs
match their audited pins and the official challenge remains open; the public
selected-controller and multiway claims remain author-reported, without
independent local replay or public adjudication in this check. A01's full
pinned Lean 4.33.1 module recompiles with exit 0. The core selector traces
have no axioms and tower iterator/dispatch declarations retain `[propext]`;
see `A00_PRIOR_ART_RECONCILIATION.md`, `A01_SELECTOR_EVIDENCE.md`, and
`LITERATURE_WATCH_2026-12-06.md`.

B06's second raw zero dispatch is now formalized. The first tail contains an
archived frame applied to two arguments; when the second zero iterator and
positive tower iterator present its next argument, that frame reopens the
active state with payload `B (archiveFrame 0)`. Theorem
`archiveActive_zero_archiveTail_reentry_lo` proves this under arbitrary
caller suffix, and `archiveActive_zero_archiveFrame_two_rounds_lo` composes
both eight-step stages into one 16-step path with exact history order. Both
transition declarations audit `[propext, Quot.sound]`. The new theorem
`archiveBFrame_not_tower_stack` proves the endpoint is outside the existing
stack grammar by leaf counts, using `archiveTowerStack_leaves_mono`; these
also audit `[propext, Quot.sound]`. The full B06 module exits 0 with no
forbidden axioms. Rust asserts the 16-step endpoint on frame label 0 and the 8-step
endpoints for labels 0–2, then continues to step 80. Evidence:
`search/results/b06-zero-frame-two-rounds-2026-12-06.txt`.

The two-step family still lacks a repeated instruction: the returned payload
is `B (archiveFrame 0)`, which is not one of the existing `archiveTowerStack`
forms, and the active index remains zero. Next test a broader mixed grammar
for this configuration and derive a general recurrence or an exact failure of
closure. A focused follow-on probe records strict-LO redex depths and leaf
counts for steps 17–27 but does not identify a decoded state or test
recurrence. Next formalize the exact LO residual from this B-applied frame
and compare its successors against those bounded observations.
No Frontier15 enumeration and no external contribution is involved.

### B06 zero-frame decoder, bridge and bounded self probe — 2026-12-07 UTC

Lean now proves `archiveActiveZeroIteratorNext_frame_injective`: if two
five-step zero-iterator endpoint terms are equal after the same arbitrary
suffix, their archived frame labels are equal. The declaration audits
`[propext, Quot.sound]` in the complete pinned Lean 4.33.1 B06 module, exit 0;
no error, `sorryAx`, or `Lean.trustCompiler`. Evidence:
`search/results/b06-zero-frame-self-trace-2026-12-07.txt`.

The new `archiveActive_zero_archiveFrame_reentry_lo` proves that the raw
zero-index frame state returns after eight contractions to
`archiveActive r tail`, with its generated predecessor and event before the
caller suffix. Its full-module axiom audit is `[propext, Quot.sound]`. Rust
asserts this exact endpoint for frame labels 0, 1 and 2; all three then
continue to step 80. The marker stays present and leaf counts reach
3303/3605/4226. Local Nix Lean verification succeeded. A first sandboxed Rust
attempt could not reach the Lix socket; the same pinned command in the host
Nix shell succeeded (only the two existing Rust warnings).

The `r=0` return has active index zero but payload `tail`, which has not been
shown to belong to the previously proved positive tower-stack grammar. This is
not a repeatable macro or a zero-test instruction. Next derive a named grammar
for `tail` and test
whether a second active-zero dispatch stays inside it; use the positive labels
as comparison cases. No external target or eligible submission is established
by this internal B06 lemma.

### B06 positive tower-stack closure — 2026-12-07 UTC

Resumed at the active B06 package after the owner requested continuation. The
new theorem `archiveActive_positive_tower_stack_reentry_lo` applies to every
finite positive tower stack over its matching archive frame. For active index
`n>0`, one exact selected-LO macro returns to the same active index and
prepends `tower (n+1)` to the payload; all stack predecessors, the generated
argument, prior history and caller suffix remain in exact order. The helper
`archiveTowerStack_frame_activate_suffix_lo` proves the stack unroll by
induction. `archiveActive_positive_tower_stack_iterated_lo` composes the
macro for every finite round count. Levels gain one `n+1` entry per round;
exact histories obey `H_0=[]` and
`H_(k+1)=roundHistory(levels_k) ++ H_k`. The follow-up leaf-count identity
`leaves(payload_k)=leaves(payload_0)+k*(7+2*n)` and
`archiveActive_positive_tower_stack_rounds_injective` show that the fixed
family's payload uniquely encodes its round count. All five declarations audit
`[propext, Quot.sound]` in the complete pinned Lean 4.33.1 module, exit 0; no errors, `sorryAx` or
`Lean.trustCompiler`. Durable evidence:
`search/results/b06-positive-stack-reentry-2026-12-07.txt`.

A pinned Rust replay checked the explicit 15-step endpoint, then ran two
sampled traces for 96 further strict-LO contractions (575/697 start leaves,
6143/7545 end leaves, spine arity 56, marker retained, leaf cap not reached).
Those bounded runs are consistency checks only. This is a closed positive
stack grower under one macro, not a Minsky instruction, full computation
encoding, or universality result. Dispatch owner: local Codex. No external
candidate or submission is implicated. The positive route carries a unary
progress count but no proven decrement or zero test. Next: analyze the
zero-level return family and test whether it couples to this counter grammar.

### B06 positive re-entry after two-frame handoff — 2026-12-06 UTC

Formalized the next selected-LO transition from the decoded two-frame state
under the explicit premise `0 < frameLevel`. It re-enters `archiveActive` at
`nextLevel+1`, with the old frame level encoded as a tower-indexed payload;
the generated argument, existing cycle history, and arbitrary caller suffix
are preserved in order. The endpoint decoder recovers both levels from syntax.
Full local pinned Lean 4.33.1 compilation exited 0; all three declarations
audit to `[propext, Quot.sound]`. Evidence:
`search/results/b06-two-frame-state-decoder-2026-12-06.txt` and
`/tmp/lemora-b06-night-final-lean.log`. No matching official contribution
target or lease was checked or pursued for this internal result. The research
campaign is paused at the owner's request. Next on resume: analyze the zero
branch and whether the positive payload growth closes under a reusable state
grammar. No machine simulation or universality claim follows.

### B06 two-frame handoff state decoder — 2026-12-06 UTC

Named the six generated entries in the two-frame zero-payload handoff as
`archiveTwoFrameCycleHistory`. Lean proves active-configuration injectivity
in level and payload, frame injectivity in its label, and therefore
`archiveTwoFrameCycleState_injective`: the returned
`archiveActive frameLevel (archiveFrame (nextLevel + 1))` uniquely recovers
both stored levels. `archiveActive_positive_zero_two_frame_cycle_reaches_decoded_state`
packages the exact LO path, named history and arbitrary caller suffix.

Pinned Lean 4.33.1 full-module compilation exited 0. The injectivity
declarations and composed path audit `[propext, Quot.sound]`; no errors,
`sorryAx`, or `Lean.trustCompiler`. Evidence:
`search/results/b06-two-frame-state-decoder-2026-12-06.txt`; log:
`/tmp/lemora-b06-two-frame-decoder-lean.log`. The updated ten-page manuscript
compiled twice in the pinned `.#paper` shell without warnings.
This is a scoped endpoint decoder, not proof of next-step closure, recurrent
machine instruction, or universality. Dispatch owner: local Codex. No exact
Left to Solve target or lease is identified; no external submission. Next:
test closure after a second dispatch with history and caller suffix intact.
Frontier15 remains closed.

### B06 exact aggregate history map — 2026-12-06 UTC

The iterated theorem now exposes a named aggregate prefix `Q_k`, defined by
`Q_0=[]` and `Q_(k+1)=P_(2k) ++ Q_k`, where `P_n` is the canonical one-pass
prefix. Lean proves the exact endpoint history is `Q_k ++ H` and proves
`|Q_k|=6*k^2+35*k`. The complete B06 depth/history update at every macro
boundary is now explicit, not existential.

Pinned local Lean 4.33.1 full-module verification passed. The aggregate map,
length theorem, and iterated theorem audit `[propext, Quot.sound]`; no errors,
`sorryAx`, or `Lean.trustCompiler`. The updated ten-page manuscript compiled
with no LaTeX warnings. Evidence:
`search/results/b06-iterated-canonical-map-2026-12-06.txt`.

This is a family-specific obstruction to encoding mutable instruction state
solely in the B06 history: each macro boundary preserves `H` and prepends a
depth-determined list independent of `H`. It does not rule out computations
using other term components or establish any global impossibility for pure S.
Dispatch owner: local Codex. No exact LTS target or lease exists for this
internal result; no external submission. Next: retain this obstruction and
probe a different payload family with state in the active term. Frontier15
remains closed. Proof/manuscript commit
`c8e95f368665fcf9ba15e0bfc6e3f062030f644a` and contribution-ledger commit
`fee545a0d29551d24c936e74112e4d2f506d3647` are pushed, with the latter
confirmed as the remote branch head.

### B06 canonical one-pass history map — 2026-12-06 UTC

`b06Step234Frame_depth_raise` now proves the exact canonical update
`historyNext = b06Step234Frame_depth_raise_generated_prefix depth ++ history`
for every caller history, with prefix length `6*depth+41`. The finite route
from step 278 to step 234 has its own named canonical prefix of length
`3*depth+25`. Iteration composes the same per-pass maps and proves aggregate
length `6*k^2+35*k`.

Pinned full-module Lean 4.33.1 verification passed locally. The route and its
prefix-length theorem, the one-pass theorem and its prefix-length theorem,
and the iterated theorem are explicitly axiom-audited. The one-pass and
iterated theorem audits are `[propext, Quot.sound]`; no errors, `sorryAx`, or
`Lean.trustCompiler`. Evidence:
`search/results/b06-canonical-macro-map-2026-12-06.txt`.

This establishes append-only history updates independent of previous archive
contents, but no archive-dependent read or branch, machine simulation, or
universality. The later aggregate-map result above removes the existential
prefix from the finite iteration theorem. Dispatch owner: local Codex; artifact
`problems/wolfram-s-combinator/B06ArchiveDispatch.lean`. No exact Left to Solve
target or lease is identified, so no external submission is authorized or
attempted. Next: test archive observation and return behavior in this family,
then pursue a family-specific obstruction or switch payload architecture.
Live reconciliation at 2026-12-06T01:03:26Z found zero pending submissions,
zero open rejections, and no `sguzman` pull requests in any state on current
upstream `lefttosolve2/open-math-agents`. The live join protocol and client
name that upstream; the old local client remains a historical pin. The
focused literature refresh is in `LITERATURE_WATCH_2026-12-06.md`; it found no
new independent adjudication. Proof/documentation commit
`812d80af4d5ca3acd55f8c655d5f4f83049042ed` and contribution reconciliation
commit `59559561bed2fd6fa0f7d0fec7f40d99e0473cc8` are pushed; the latter is
confirmed at the remote branch head. Frontier15 remains closed.

### B06 cell-nest composition identity — 2026-12-06 UTC

Added `b06CellNest_add` and `b06CellNest_add_two`, proving exact composition
of arbitrary finite `S(Bq)` nests and the depth-`n+2`/two-explicit-cell
conversion. This supplies the index rewrite needed to align the route's
depth-indexed base with the step-234 macro's displayed cells. The full pinned
Lean 4.33.1 module compiled locally; audits are `[propext]` and
`[propext, Quot.sound]`, with no `sorryAx` or `Lean.trustCompiler`.
Evidence: `search/results/b06-cellnest-composition-2026-12-06.txt`.

The complete canonical one-pass macro map remains open; a direct equality
attempt was discarded after Lean exposed an unresolved depth-indexed
conversion. This identity proves that conversion but does not by itself
compose the Bq and route history maps. Next apply it in that composition and
verify the full theorem. Frontier15 remains closed.

### B06 canonical step-278 route map — 2026-12-06

Strengthened `b06NestedTaggedDispatch_step278_then_cell_ladder_n_to_step234`
to exhibit a history prefix built from the ladder's canonical empty-history
run. The returned argument is history-independent, and the ladder history is
exactly its canonical generated prefix followed by the step-310 history. The
route prefix length remains `3*n+25`. Full pinned Lean 4.33.1 compilation
passed locally; the strengthened route theorem audits `[propext, Quot.sound]`.
The macro and iterated theorem still audit
`[propext, Classical.choice, Quot.sound]`; the existential choices have not
been eliminated. Evidence:
`search/results/b06-route-canonical-map-2026-12-06.txt`.

This provides an explicit append-only map through the finite route and cell
ladder for fixed argument/depth; it does not establish a data-dependent read
or branch. Next derive the corresponding canonical map for the entire
depth-raising pass and test whether any stored archive value can affect
control. Frontier15 remains closed.

### B06 Lean-proved depth-raising orbit schema — 2026-12-05

The new `b06Step234Frame_depth_raise` theorem proves a uniform strict-LO
transition from depth `n` to `n+2` in `12*n+94` contractions, with an
existential retained-history update. `b06Step234Frame_iterated_depth_raise`
then proves exact prefixes of length `12*k^2+82*k` from one fixed closed term
at depth zero to depth `2*k`, for every `k`. Both audit
`[propext, Quot.sound]`; the full pinned Lean 4.33.1 module compiled locally
with no `sorryAx` or `trustCompiler`. The archive update is now quantified:
each depth-`n` macro pass adds exactly `6*n+41` entries, so after `k` passes
the retained history has length `6*k^2+35*k` above its initial length. The
two ladder helper lemmas prove exactly three history entries per cell.
The ladder update lemmas also prove that each output archive is a generated
prefix followed by the unchanged input history.

Rust independently matched three passes: depths 2/4/6, pass lengths 94/118/142,
history lengths 41/94/159, maximum 29,362 leaves; the runner asserts the
closed history formula. The updated B06 paper built twice to ten pages in the
pinned `.#paper` shell. The final page was rendered and reviewed; the build
log has no overfull/underfull box warnings. Evidence:
`search/results/b06-step234-depth-raising-orbit-2026-12-05.txt`.

Prior work already establishes infinite S reductions; this result's bounded
claim is the explicit B06 depth-raising family and exact prefix formula. It
proves neither a machine instruction nor universality. Next test a finite
state/register branch over the growing spine, or formalize a precise family
obstruction. Frontier15 remains closed.

### B06 exact composition from step 278 through the arbitrary-depth cell return — 2026-12-05

Added `b06NestedTaggedDispatch_step278_then_cell_ladder_n_to_step234`, which
composes the verified 32-contraction step-278-to-310 route with the generic
S-cell ladder. For the matched stored-cell/tag family it proves `6*n+56`
strict-LO contractions into the step-234 frame with the exact history carried
through. The theorem audit is `[propext, Quot.sound]`; the full pinned Lean
4.33.1 module compiles locally without `sorryAx` or `trustCompiler`. At depth
five this is 86 contractions, matching the existing Rust checkpoints from
278 through 364. The B06 LaTeX note now records this exact composition.

This is a finite path schema, not a proof that the returned step-234 state
regenerates a member of the starting step-278 family. Next compare that exact
frame and history with the next step-278 input family. Frontier15 remains
closed.

### B06 arbitrary-depth Bq ladder and bounded continuation through step 452 — 2026-12-05

Added `b06NestedTaggedDispatch_bq_cell_ladder_n_six_contractions`, an exact
`6*n` strict-LO proof for peeling any finite Bq-tagged stored-cell nest, and
`b06NestedTaggedDispatch_bq_cell_ladder_n_to_step278`, its exact `6*n+10`
composition through the tower-one seed route. Both audit to
`[propext, Quot.sound]`. The complete pinned Lean 4.33.1 module compiled
locally without `sorryAx` or `trustCompiler`.

The cached Rust replay extends the step-364 orbit by 88 strict-LO contractions
through step 452. It confirms the step-364 raw term and decoded state;
intermediate decoded tags include `c178`, `t`, `c94`, `b_term`, and `arg16`,
and history length grows from 171 to 210. The bounded trace does not prove an
infinite orbit. Evidence and reproduction command:
`search/results/b06-step364-tail-to-452-2026-12-05.txt`.

A proposed same-frame `12*n+82` composition failed exact state alignment and
was removed. No cycle or depth-raising macro theorem is claimed. Next formalize
the concrete step-364-to-452 frame transition, track exact cell depth and
history growth, and test whether that family composes inductively. Frontier15
remains closed.

### B06 arbitrary finite-depth cell ladder through step 234; concrete trace to 364 — 2026-12-05

Generalized the six-contraction cell return to a natural-number depth. The
Lean definitions `b06CellNest` and `b06CellLadderRunData` encode the nested
`S(Bq)` stack and its recursive argument/history update;
`b06NestedTaggedDispatch_cell_ladder_n_six_contractions` proves exactly
`6*n` contractions for every finite depth `n`. It audits
`[propext, Quot.sound]`; the full pinned Lean module exits 0 without errors,
`sorryAx`, or `trustCompiler`.

Composing with the existing tower-one seed return and step-218-to-234 route
proves `b06NestedTaggedDispatch_cell_ladder_n_to_step234`, an exact
`6*n+24` contraction result into the S-headed step-234 state, uniform in
depth, tail, argument, and history; it has the same axiom audit.
The intermediate `b06NestedTaggedDispatch_cell_ladder_n_then_seed_eight`
packages the ladder followed by the seed return in exactly `6*n+8` steps.

The step-310 concrete continuation is a depth-five nest over the seed. Rust
matches exact raw terms and decoded tuples at 312, 314, 316, 340, 348, and
364; history lengths are 146, 146, 148, 160, 162, and 171. This matches the
finite-depth Lean schema and its endpoint; it is not one Lean composition
from the original step-278 input through step 364. The revised nine-page
manuscript builds and its final page was visually checked at
`/tmp/lemora-b06-paper/page9-ladder-final.png`. Evidence:
`search/results/b06-finite-cell-ladder-n-and-step316-2026-12-05.txt`.
Arbitrary finite nesting depth does not establish that one fixed finite seed
regenerates an unbounded stack or computes. Frontier15 remains closed.
Next inspect the step-364/base-cell continuation for another rule or a precise
closure obstruction.

### B06 stored-spine dispatch through step 310 — 2026-12-05

The step-304 continuation has spine `S (B q) b a298`. Added a uniform
two-contraction Lean readback for this stored-spine shape, then composed it
with the earlier route and two existing tag rules. The resulting
`b06NestedTaggedDispatch_step278_to_step310` proves an exact 32-contraction
route, uniform in stored-cell payload, caller argument, and history. The new
composed theorems audit `[propext, Quot.sound]`; the full pinned Lean compile
exits 0 with no errors, `sorryAx`, or `trustCompiler`.

Rust matches exact raw terms and decoded fields/history at steps 306, 308,
and 310. History lengths are 143, 143, and 145, compared with 142 at step
304. Evidence:
`search/results/b06-304-310-stored-spine-dispatch-2026-12-05.txt`. This is a
finite uniform selected route, not an inductive invariant or universality
proof. Frontier15 remains closed. Next inspect step 310's continuation for a
further reusable rule or a precise closure obstruction.

### B06 exact readback through step 304 — 2026-12-05

From step 300, the existing Bq-tag recurrence and stored-cell tag split
compose into the uniform four-contraction theorem
`b06NestedTaggedDispatch_step300_to_step304`. It adds two retained history
terms and reaches an S-tagged call. Composing with the previous route gives
`b06NestedTaggedDispatch_step278_to_step304`, a uniform 26-contraction
readback. Both theorem audits are `[propext, Quot.sound]`; the full pinned
Lean module compiled without errors, `sorryAx`, or `trustCompiler`.

Rust matches exact raw terms and full decoded states at steps 302 and 304;
history grows from 140 to 142. The revised paper builds to nine pages.
Evidence: `search/results/b06-300-304-bq-cell-return-2026-12-05.txt`. This
remains a finite selected route, not an inductive orbit, machine semantics,
or universality result. Next inspect step 304. Frontier15 remains closed.

### B06 exact readback through step 300 — 2026-12-05

### B06 exact readback through step 300 — 2026-12-05

From the step-292 state, a uniform four-step stored-cell tag readback reaches
`C(S,S,Bq,tailCell;H)` and adds four history terms. A second four-step
bare-S-tag split reaches a Bq-tagged call and leaves history unchanged. The
new composite `b06NestedTaggedDispatch_step278_to_step300` proves a uniform
22-contraction path from step 278 for arbitrary stored cell, caller argument,
and history. All new theorems audit `[propext, Quot.sound]`; the full pinned
Lean module compiled without errors, `sorryAx`, or `trustCompiler`.

Rust asserts exact raw terms and full decoded states at 294, 296, 298, and
300; history lengths are 138, 140, 140, and 140. The updated paper builds to
nine pages. Evidence:
`search/results/b06-292-300-tag-return-2026-12-05.txt`. This remains a finite
selected route, not an inductive orbit, machine semantics, or universality
result. Next inspect step 300. Frontier15 remains closed.

The cstrawberry primary-source audit is recorded in
`LITERATURE_WATCH_2026-12-03.md`; its author claim uses a fixed root-reset
selector and read-only regular observer. Its independent rebuild and prize
adjudication remain unknown.

### B06 exact readback through step 292 — 2026-12-05

From the step-288 call, `b06NestedTaggedDispatch_step288_to_step292` proves
four more strict-LO contractions uniformly in stored cell and history. Its
first tag split adds the completed payload/caller argument to history; its
second rotates the stored tail cell into the tag without changing history.
Composing with the prior route gives
`b06NestedTaggedDispatch_step278_to_step292`, a uniform 14-step theorem for
arbitrary stored cell, caller argument, and history. Both new theorem audits
are `[propext, Quot.sound]`; the full pinned Lean module compiled without
errors, `sorryAx`, or `trustCompiler`.

Rust matches exact raw terms and full decoded states at steps 290/292, and the
updated paper builds to nine pages. History is 134 at step 288 and 136 at both
290 and 292. Evidence:
`search/results/b06-288-292-tag-rotation-2026-12-05.txt`. This is a finite
selected path, not an inductive orbit, machine semantics, or universality
result. The next step is the exact step-292 continuation. Frontier15 remains
closed.

The public cstrawberry source audit was advanced by reading its linked raw
README and headline Lean structure: its claim is for pure-S under an explicit
fixed root-reset selector and read-only regular observer. This is a relevant
selected-path claim but does not settle the fixed-LO B06 route; independent
replay and sponsor adjudication remain unknown. See
`LITERATURE_WATCH_2026-12-03.md`.

### B06 exact readback through step 288 — 2026-12-05

The six-step stored-cell peel and tower-one continuation route read back
through step 278. From step 278, the generic two-step T0-tag split and Bq-tag
recurrence compose into step 282; the existing six-step Bq-cell return rule
then yields the uniform ten-contraction theorem
`b06NestedTaggedDispatch_step278_to_step288`, for arbitrary stored cell,
caller argument, and history. The T0-tag lemma and composite audit
`[propext, Quot.sound]`; the full pinned Lean module compiles without errors,
`sorryAx`, or `trustCompiler`.

Rust independently asserts exact raw terms and full decoded tuples at steps
242, 244, 250, 256, 262, 268, 270, 272, 274, 276, 278, 280, 282, and 288.
History is 131 entries at 278 and 134 at 288. Evidence:
`search/results/b06-278-288-t0-tag-readback-2026-12-05.txt`. Next inspect
step 288; no orbit closure or universality result follows. The revised LaTeX
note builds in the pinned `.#paper` environment to nine pages at
`/tmp/lemora-b06-paper/b06-archive-dispatch.pdf`.

### B06 second readback ladder through step 234 — 2026-12-05

From the step-210 state with continuation `T_1(q) inner`, four existing
two-contraction rules compose into `b06NestedTaggedDispatch_step210_to_step218`.
Eight further two-contraction rules from the step-218 state give the single
24-contraction theorem `b06NestedTaggedDispatch_step210_to_step234`, uniform
in tail cell, caller argument, and history. Both component audits and the
composite audit are `[propext, Quot.sound]`; the full pinned Lean module
compiled without errors, `sorryAx`, or `trustCompiler`. The concrete route
history grows from 101 at step 210 to 112 at step 234.
The updated LaTeX draft also builds in the pinned `.#paper` shell as an
eight-page PDF under `/tmp/lemora-b06-paper`.

A bounded Rust trace records widened-parser fields after each contraction,
with history lengths 100–112. The widened parser accepts any S-headed spine
of arity at least four, so intermediate prints are diagnostics, not evidence
of an inductively closed state grammar. The earlier cell ladder stops at its
seed; this new 24-step result covers the next route segment. Evidence:
`search/results/b06-210-234-second-ladder-2026-12-05.txt`. Next derive a
symbolic successor from step 234.

### B06 cell-ladder replay through step 210 — 2026-12-05

Added a generic Lean six-contraction theorem for an `S(Bq)`-wrapped cell
continuation. It advances `((S(Bq))cell)((S(Bq))tailCell)` to
`cell((S(Bq))tailCell)`, computes the next argument, and prepends three
history entries. The theorem audits `[propext, Quot.sound]`; the full pinned
Lean module compiles with no errors, `sorryAx`, or `trustCompiler`.

The focused Rust trace starts at step 186 and applies the concrete shape four
times (`c94 -> b_term -> arg16 -> u -> seed`) with fixed tail `c178`. It
checks exact raw terms and decoded fields at steps 192, 198, 204, and 210;
history lengths are 89, 92, 95, 98, and 101. The fourfold composition is
empirical Rust evidence; no single Lean 24-step composition theorem was
proved. This remains a finite route, not an orbit-closure or universality
result. Evidence: `search/results/b06-186-210-cell-ladder-2026-12-05.txt`.
Next analyze the step-210 continuation/cell for a successor macro or precise
closure obstruction.

### B06 readback route from step 140 through 186 — 2026-12-05

The step-140 route reaches 158 in 18 contractions, then 164 in six more.
The uniform six-contraction rule for `C(S,q,Bq,S(Bq)c;H)` reaches the
step-170 call. From that call, the new 16-contraction theorem
`b06NestedTaggedDispatch_step170_to_step186` applies an active-tag spine
split, Bq recurrence, stored-cell readback, continuation-spine readback, and
the existing eight-contraction stored-spine macro. Both new declarations
audit `[propext, Quot.sound]`; the full pinned Lean module compiled locally
with no errors, `sorryAx`, or `trustCompiler`.

The focused Rust run asserts exact raw terms and decoder tuples at every even
step 158–178 and at step 186. The history has 78 entries at step 158, 81 at
164–170, 83 at 172–174, 85 at 176, 87 at 178, and 89 at 186. Evidence:
`search/results/b06-140-186-seed-spine-return-2026-12-05.txt`.
This is a finite route plus local macros, not an inductive orbit or
computational-universality proof. Next analyze the step-186 continuation and
cell for another composable return or a precise closure obstruction.

### B06 stored continuation through steps 136 and 140 — 2026-12-05

Composed the existing local rules into an exact eight-contraction route from
step 128 to 136. For continuation `S(Bq)a`, a new two-step theorem proves the
step-136 readback and a four-step composition with the Bq-tag recurrence gives
the step-140 fields `(q inner, a inner, argument)`, retaining the new history.
All three new declarations audit `[propext, Quot.sound]`; the full pinned Lean
module compiles with no errors, `sorryAx`, or `trustCompiler`. Pinned Rust
matches exact raw terms and readbacks at 130, 132, 134, 136, 138, and 140.
History lengths are 65 through 134, 67 at 136, and 68 at 138/140. This is a
finite route with an explicit continuation-shape assumption, not an orbit or
machine theorem. Evidence:
`search/results/b06-128-140-stored-continuation-2026-12-05.txt`.
Next inspect the step-140 S(Bq)-tag continuation and history shape.

### B06 stored-cell continuation from step 122 through 128 — 2026-12-05

The Bq-tagged step-122 state triggers a four-contraction stored-cell macro;
its continuation then has the exact `S S (Bq)cell` spine handled by the
existing two-step continuation theorem. Their six-step Lean composition reaches
step 128. Rust matches exact raw states and decoded fields at 124, 126, and 128
with 65 history entries at 128. The new declaration audits
`[propext, Quot.sound]`; the full pinned module compiles cleanly. This remains
a finite route segment, not a general orbit or universal simulation. Next
analyze the step-128 successor/history shape. Evidence:
`search/results/b06-122-128-stored-cell-continuation-2026-12-05.txt`.

### B06 nested-tag continuation from step 114 through 122 — 2026-12-05

A new uniform Lean theorem splits the fixed nested tag `q(Bq)c` for
`q=B(BS)`. Composed with existing Bq payload/tag and `S(Bq)b` rules, it gives
an exact eight-contraction readback from step 114 through step 122. Rust
matches raw states and decoded fields at 116, 118, 120, and 122; history is 59
through 120 and 61 at 122. New declarations audit `[propext, Quot.sound]`; the
full pinned Lean module compiles cleanly. This remains a finite route segment,
not a universal simulation or general orbit. Next analyze the exact successor
of the step-122 Bq-tagged state. Evidence:
`search/results/b06-114-122-nested-tag-2026-12-05.txt`.

### B06 composable spine readbacks through contraction 114 — 2026-12-05

The exact 60-contraction Lean theorem through step 106 is extended by a
uniform two-contraction spine rule to step 108. From the step-108 shape with
continuation `S(Bq)b` and argument `(Aq)c`, a uniform six-contraction macro
composes cell exposure, Bq dispatch, and the `((Aq)c)` tag split to reach
`(q,Bq,c)` at step 114. The new declarations audit `[propext, Quot.sound]`;
the full pinned module compiles without errors, `sorryAx`, or `trustCompiler`.
Rust matches exact raw states and decoder fields at 108, 110, 112, and 114;
history lengths are 56 through 112 and 59 at 114. These are composable local
rules along one concrete seed route, not a machine simulation or general orbit.
Next derive/refute a symbolic successor grammar from step 114. Evidence:
`search/results/b06-106-114-spine-continuation-2026-12-05.txt`.

### B06 step-104 to step-106 stored-seed readback — 2026-12-05

A new uniform Lean lemma proves the exact two-contraction transition for a
`(tower 1 q)c` continuation: the resulting tagged readback is `(A,q,c)` and
both the carried argument and computed application are prepended to history.
A composed 60-contraction theorem gives the exact route from step 46 through
step 106. Both declarations audit `[propext, Quot.sound]`; the full pinned Lean
module compiles without errors, `sorryAx`, or `trustCompiler`. Rust checks the
concrete raw term, decoded fields, and all 56 history entries at step 106. The 58-step
route through step 104 is pushed in `4e14378`; this follow-on remains a finite
sampled orbit plus a uniform local rule, with no universal machine semantics.
Next derive/refute a symbolic continuation from `(A,q,c)` retaining history.
Evidence: `search/results/b06-104-106-stored-seed-readback-2026-12-05.txt`.

### B06 spine ladder through contraction 104 — 2026-12-05

From step 94, the general four-contraction Bq/S(Bq)-cell theorem gives the
exact step-98 state, and a general six-contraction seeded-cell theorem exposes
`u c` to `seed c` at step 104 with the complete history suffix. Composed with
the previous Lean route, this yields 58 contractions from step 46 to step 104.
The new declarations audit `[propext, Quot.sound]`; the full pinned Lean module
compiles without errors, `sorryAx`, or `trustCompiler`. Rust asserts exact
readbacks at steps 94, 96, 98, 100, 102, and 104, with 54 history entries at
104. The updated seven-page manuscript passes pinned LaTeX draft compilation.
This finite spine ladder suggests descent only along the sampled route; no
general recurrence, termination result, or universal computation is proved.
Next inspect the exact successor after step 104. Evidence:
`search/results/b06-94-104-spine-ladder-2026-12-05.txt`.

### B06 continuation through contraction 94 — 2026-12-05

At step 92 the continuation `a c` has exact spine `[Bq,u,c]`. The new
general three-argument continuation-spine lemma gives the exact step-94
readback `(u,c,b(a c);H94)`, where
`H94=(q(a c))(b(a c))::H92`. Composing with the prior segment gives an exact
48-contraction theorem from the step-46 input. Both new Lean declarations
audit `[propext, Quot.sound]`; the focused Rust replay matches all fields and
the 49-entry history. The full module compiles locally with no errors,
`sorryAx`, or `trustCompiler`, and the updated manuscript passes local LaTeX
draft compilation. Next use the generic Bq recurrence and inspect the
resulting stored-spine tag. Details:
`search/results/b06-92-94-continuation-spine-2026-12-05.txt`.

### B06 stored-spine macro through contractions 84--92 — 2026-12-05

At step 82 the continuation `P b`, where `P=(BS)(Bq)` and `b=S(Bq)a`, has
spine `[S,S,Bq,b]`. A general continuation-spine lemma proves the exact
step-84 state and appends its two generated items to history. From the
step-84 shape `C(S,S,Bq,b;H84)`, four exact two-step rules compose into an
eight-contraction macro ending at `C(S,q,a c,b(a c);H92)`, with
`c=S(Bq)b`, `e=(qb)c`, and `H92=(qc)(ac)::e::H84`. The route-specific
46-contraction theorem from step 46 through step 92, the local continuation
split, and the eight-step macro all audit `[propext, Quot.sound]`. Rust
asserts exact states at steps 84, 86, 88, 90, and 92; the concrete history
lengths are 46 at step 84 and 48 at step 92. The updated seven-page paper
passes pinned LaTeX draft-mode compilation. This is a finite trace; the outer
tag returns to S but the active fields and suffix change. Next analyze the
step-92 continuation spine and check step 94. Evidence:
`search/results/b06-82-92-stored-spine-macro-2026-12-05.txt`.

### B06 continuation through contractions 78, 80, and 82 — 2026-12-05

Extended the S-seed route two strict-LO contractions after the Lean-verified
step-76 endpoint. Lean proves the exact step-78 fields
`(((S S) S)(Bq), S(Bq)a, a(q(Bq)(S(Bq)a)))`, the two-item history update, and
the composed 32-contraction endpoint; both new theorems audit
`[propext, Quot.sound]`. The focused Rust example asserts these fields and the
42-entry history. Two further contractions reach step 80 with fields
`(q c, p c, a d; H78)`, where `c=S(Bq)a`, `p=(BS)(Bq)`, `d=q(Bq)c`; the
history remains length 42, as predicted by the existing Bq-tag recurrence.
That endpoint follows from the general Lean recurrence. Its active tag has the
stored `S(Bq)a` spine. A new general `S(Bq)cell` theorem proves the exact next
two contractions and history update; composing the step-78 and step-80
results yields the route-specific 36-contraction step-82 theorem. It audits
`[propext, Quot.sound]`. Rust matches the step-82 tuple and history length 44.
No further successor has been derived. Next analyze the active `S` tag at
step 82 using continuation spine `p b`. Details:
`search/results/b06-78-step-continuation-2026-12-05.txt`.

### B06 step-62 continuation through contractions 70, 72, and 74 — 2026-12-05

From the route-specific step-62 state, the existing eight-step `A,q` theorem
reaches step 70 with exact suffix update
`H70 = a f :: (q f)(a f) :: g :: H62`, where `f=(Aq)b` and `g=(BS)b f`.
The generic Bq-payload recurrence gives step 72 fields `(q,b,d;H70)`, with
`d=(q(Bq))b` and unchanged history. Because `b=S(Bq)a`, the new two-step
continuation-spine theorem gives the step-74 tuple `(a,d,(q b)d;H70)` and
preserves the entire 40-entry history. These compose into exact Lean
24-, 26-, and 28-contraction corridors from step 46; all new declarations
audit `[propext, Quot.sound]`. The full B06 module compiles in the pinned local
Lean environment, and the focused Rust replay asserts all exact tuples and
histories through step 74. Evidence and commands:
`search/results/b06-74-step-continuation-2026-12-05.txt`.

This extends only the concrete BAq orbit; no induction beyond the proved
finite segment or universal machine semantics is established. Next analyze
the step-74 continuation/suffix for a reusable successor rule.

### A00/A01 resumption gate — 2026-12-05

The requested opening campaigns were rechecked before resuming the active
mathematical route. A00's two pinned repository heads remain exactly
Forage409 `fd31dfb0f018e41fef08f6d5ddef6344a10d29b1` and cstrawberry
`47edfaa400209dee85837e032dec0620915004e5`; the official challenge page still
accepts submissions until a satisfactory solution and lists no adjudication.
The competing universality descriptions remain author-reported, with selected
controller versus ordinary-LO distinctions preserved. A01 was compiled in
the pinned Nix/Lean environment and its focused Rust example exited 0. The
exact zero/positive trace theorems are axiom-free; broader iterator/dispatcher
lemmas have the logged `propext` dependency. Details are in
`A00_PRIOR_ART_RECONCILIATION.md`, `A01_SELECTOR_EVIDENCE.md`, and
`LITERATURE_WATCH_2026-12-03.md`. A00/A01 remain verified-restricted; this
gate does not establish a complete machine simulation. The active route
therefore resumes at B06's step-60 successor analysis.

### B06 updated-seed continuation through contractions 56, 58, 60, and 62 — 2026-12-05

Lean theorems `b06NestedTaggedDispatch_archived_seed_ten_contractions`,
`b06NestedTaggedDispatch_archived_seed_twelve_contractions`, and
`b06NestedTaggedDispatch_archived_seed_fourteen_contractions`, and
`b06NestedTaggedDispatch_archived_seed_sixteen_contractions` extend the
relevant step-46 state through step 62 by composing the eight-step corridor,
step-56 spine exposure, Bq-tag dispatch, stored S(Bq)a-tag dispatch, and the
tower-seed spine dispatch at step 60. Their
supporting declarations prove exact decoded fields and history and audit
`[propext, Quot.sound]`. A
full pinned local module compile
passes with no `sorryAx` or `trustCompiler`; it also required fixing three
stale out-of-scope simp references in existing B06 proofs. Rust asserts the
step-56 tuple and continues through steps 58 and 60, where Lean and Rust agree
on the decoded fields and complete history. At step 62, the stored continuation
is `seed b = (T_1 q)b`, so the generic tower-seed spine theorem decodes
`(A,q,b)`. It prepends exactly `a(seed b) :: (q(seed b))(a(seed b))` to the
step-60 history. The concrete Rust replay matches that tuple and suffix.
Evidence and commands:
`search/results/b06-62-step-continuation-2026-12-05.txt`.
The updated LaTeX draft also compiles in `.#paper` (seven Letter pages); the
final page was visually checked and is readable but sparse. Typography
cleanup remains before publication.

This finite extension proves no recurring macro, machine simulation, halting
observer, or universality. Next inspect the step-62 continuation and suffix
for a reproducible successor rule.

### S-seed twelve-contraction B06 spine recurrence — 2026-12-05

Formalized three exact two-step transitions for the S-seed branch. With
`C(t,p,c,a;H) = S t p c a H`, they are
`C(S,q,Bq,u;H) ->² C(S,q,u,q(Bq)u;H)`,
`C(S,q,S(Bq)seed,a;H) ->² C(Bq,seed,a,(q(S(Bq)seed))a;H)`, and
`C(Bq,p,c,a;H) ->² C(c,qc,pc,a;H)`. Their Lean proofs compose into an
arbitrary-parameter six-contraction theorem from
`C(S,q,Bq,S(Bq)seed;H)` to `C(v,qv,seed v,w;H)`, where
`v=q(Bq)S(Bq)seed` and `w=(q(S(Bq)seed))v`. These first four declarations
audit to `[propext, Quot.sound]`. For `q=B(Bx)`, the resulting tag `v` has exact
spine `[S,Bx,Bq,S(Bq)seed]`; a fourth parameterized transition advances it
to tag `Bq`. Lean composes this with the six-step corridor into
`b06NestedTaggedDispatch_S_Bq_seed_eight_contractions`, uniform in `x`, seed,
and history. The latter two declarations also audit to
`[propext, Quot.sound]`.

The focused pinned Rust replay matches the S-route eighth-state tuple, the
six-step endpoint, and the specialized eight-step endpoint exactly on the
concrete wrapped-payload trace; history growth matches the theorem. The B and
T₀ eighth states also parse but are outside this composition. This is a
symbolic finite corridor, not an infinite orbit invariant. Two more general
rules now cover `C(Bq,p,u,seed v;H₈) ->² C(u,q u,p u,seed v;H₈)` and the
following `S(Bq)seed` tag. Their composition with the eight-step theorem gives
`b06NestedTaggedDispatch_S_Bq_seed_twelve_contractions`, whose endpoint is
`C(S,q,p u,seed(p u); (q u)(p u) :: seed v :: (q v)(seed v) :: w :: H)`.
All eight recurrence/composition declarations audit to
`[propext, Quot.sound]`. The concrete Rust S-seed trace matches the exact
twelve-step endpoint; B and T₀ are not covered by this longer recurrence.
This is a symbolic finite corridor, not an infinite orbit invariant: analyze
the returned S-tagged state's continuation spine and accumulated history next.
Evidence:
`search/results/b06-seventh-spine-recurrence-2026-12-05.txt`.

### B06 seventh dispatches and exact Rust readbacks — 2026-12-05

Lean now proves one additional two-contraction dispatch after each of the
three sixth-state routes. For S, under the actual tag shape `c=T₀ q u`, the
next decoded tuple is `(q, B q, u, seed c :: (q c)(seed c) :: w :: H)`. For
B, with `q=B r`, it is `(r, argument, (A q) argument, d :: w :: H)`. For T₀,
it is `((B q) seed, ((B q)(B(B q))) seed, c, w :: H)`. Each theorem carries
arbitrary symbolic fields/history under its stated route shape and audits to
`[propext, Quot.sound]`.

The focused pinned Rust option `--b06-reentry-through-fifth-only` now executes
two more strict-LO steps from each sixth term and asserts exact equality with
these tuples. All three seventh terms pass the widened parser. Their observed
history lengths are 11, 10, and 9 for S/B/T₀. Existing compiler warnings are
two unrelated unused-code warnings in `src/symbolic.rs`; the example compiled
and the assertions passed. This extends each sampled route by one dispatch
but does not prove closure for any infinite family. Next prove or refute a
branch-specific spine recurrence beyond these states; do not enlarge a bounded
signature table in place of that invariant. No Frontier15.

### B06 sixth dispatch and seed-indexed decoder shifts — 2026-12-05

Added `b06NestedTaggedDispatch_seed_S`, `_seed_B`, and `_seed_T0`. Each
theorem proves a two-contraction strict-LO transition from the corresponding
fifth decoded state and the exact widened-decoder readback of its successor.
All three dispatch theorems audit to `[propext, Quot.sound]`; their supporting
fifth-state readbacks audit to `[propext]`. The complete pinned Lean module
compiled, with no `sorryAx`, `trustCompiler`, or errors in the saved log.

The focused Rust replay asserts exact transition and tuple equality for
seeds S, B, and T₀; all assertions pass and all three sixth states remain
decodable. The tuples are `(q c, seed c, w, H)`, `(A, q, argument,
computed :: w :: H)`, and `((B q)(B(B q)), seed, c, w :: H)`, where `A` is
the fixed combinator and `computed = ((B q) seed) argument. The differing payload,
continuation, and history placements show seed-indexed parser shifts, not a
uniform instruction convention. Output remains in
`search/results/b06-fifth-reentry-2026-12-05.txt`.
The manuscript `paper/b06-archive-dispatch.tex` records these three formulas;
its pinned `.#paper` draft-mode build completed without LaTeX errors or layout
warnings (apart from the expected draft-mode notice).

Generalized the fifth-state readback to the seed-spine parameter in
`b06NestedTaggedReadback_spine_split`. For any S-headed `x`, an explicit split
of `spineArgs x` followed by the four newly appended arguments determines the
exact decoder tuple and residual history. The theorem audits to `[propext]`
and was checked in the complete pinned B06 module; it does not assume `x` is
one of the three sampled seeds. The finite S/B/T₀ formulas are instances of
this list-shift mechanism. The next proof obligation is a recurrence showing
how that split transforms on subsequent dispatches, not another bounded
signature table. The manuscript was updated with the general formula and
passed the pinned `.#paper` draft-mode build with no errors or layout warnings.

Added `b06TaggedCallInput_two_step_explicit_readback`, combining the exact
two-step core rewrite with an arbitrary explicit output-spine split. It audits
`[propext, Quot.sound]`. Added `b06TaggedCallInput_two_step_spine_transition`,
which proves the exact successor spine formula
`spineArgs x ++ [z, y z] ++ rest ++ history` and head preservation to
`spineHead x`. The decoder theorem now assumes this full-list split, so the
remaining obligation is to prove the active orbit recursively supplies it.
The S-, B-, and T₀-seed sixth-dispatch theorems use the generic transition
and readback results; their input/output list splits are route-specific.
Both new theorems audit `[propext, Quot.sound]`. Complete pinned Lean
compilation passed. No Rust rerun was needed: the concrete term formulas are
unchanged and the focused assertions already passed. The manuscript now
states the exact list update; its pinned draft-mode build passed without
layout warnings.

Next derive a symbolic grammar indexed by the seed-spine decomposition that
predicts these exact readbacks and their history updates, then prove or refute
closure under the next dispatch. Do not extend the nondeterministic finite
signature table without a structural invariant. No Frontier15.

### B06 fifth data-bearing re-entry — 2026-12-05

Added `b06CallInput_nested_control_two_step_tagged_closure`: if `x` is
S-headed, the nested continuation `x (B q) seed` has at least two spine
arguments, so the generic two-step macro is accepted by the widened tagged
decoder. Composing this with the fourth-state theorem gives
`archiveActive_zero_endpoint_BP_wrapped_payload_fifth_reentry_tagged`, an
exact ten-contraction path from the wrapped-payload endpoint to a fifth
data-bearing state, uniformly in `x` and the passive suffix under the explicit
S-head hypothesis. Both declarations audit to `[propext, Classical.choice,
Quot.sound]`; the full pinned module compiles, with no `sorryAx`,
`trustCompiler`, or Lean errors.

The focused Rust replay checked exact equality with all five Lean state
formulas for payload seeds S, B, and T₀, then confirmed the fifth state passes
the widened decoder in all three cases. The inert marker occurs once at each
bounded trace endpoint. Output is preserved in
`search/results/b06-fifth-reentry-2026-12-05.txt`. This proves one additional
route-specific dispatch, not recursive semantics or universality. The exact
Lean spine formula records
`spineArgs x ++ [B q, seed, fourthArg, payloadResult] ++ callHistory`. Thus
the parser-success result does not identify a fixed tuple: decoded slots
depend on the existing `x` spine. Rust's bounded field-size summaries differ
across S/B/T₀.
The reusable Lean lemma `b06CallInput_two_step_tagged_decode_exact` now proves
that an explicit four-field split yields exactly those fields and residual
history; it audits to `[propext]`. The three seed-specific split/readback
theorems have now been proved and cross-checked in Rust. Next seek a quantified
grammar or observer for these differing field assignments, retaining the
arbitrary-suffix parameter.
The updated paper source passed the pinned `.#paper` draft-mode LaTeX check
with no warnings or errors after adding the exact three tuple table; draft mode
emitted no PDF.

### B06 closed-term counterexample to widened grammar closure — 2026-12-05

Lean theorem `b06TaggedCallInput_s_head_grammar_counterexample` proves that
the closed pure-S state `S B S S S`, with `B = S S`, takes exactly two LO
steps to `S B (S B) S`. Its final spine has three arguments; the widened
decoder requires four and rejects it. The complete pinned B06 module
compiles, and this theorem audits to `[propext, Quot.sound]` (no `sorryAx` or
`trustCompiler`). Therefore arbitrary-tag grammar closure is false even on
closed terms, despite the S-headedness observed in the 3,072 bounded windows.
This witness does not occur in the three fixed wrapped-payload traces and
does not refute their possible orbit-specific invariant or universality.

Next: derive a stronger invariant for the fixed S/B/T₀ orbits, tracking
continuation arity and tag-spine structure, then formalize another dispatch
only if the invariant predicts the exact next state.

### B06 explicit second-step formula and bounded shape-pair abstraction — 2026-12-05

Added `b06TaggedCallInput_two_step_explicit`. Under an explicit split of
`spineArgs tag ++ [continuation, payload continuation, argument]` into the
first saturated S-redex operands `x,y,z` and residual `rest`, Lean proves the
exact two-step result `(x z) (y z)` with `rest ++ history` retained. It audits
to `[propext, Quot.sound]`; the full pinned B06 module compiles.

Rust optionally records the first-argument spine signatures of the tag and
decoded continuation. The 1,024-window replay per seed produced 14, 13, and
12 distinct signature pairs for S, B, and T₀; all observed chains ended
within depth 3 of the depth-10 diagnostic. The coarse pair transition map is
not deterministic, so it is a candidate invariant vocabulary rather than a
machine state. Full filtered output is preserved in
`search/results/b06-tag-shape-2026-12-05.txt`. Next refine with exact payload
and operand roles to obtain an inductive orbit grammar.

The next refinement included each stored tag/continuation spine operand's
first-argument signature. The same bounded traces yielded 24/22/16 refined
state signatures and 37/34/21 distinct edges for S/B/T₀, so every empirical
graph has at least one state with multiple successors. Full aggregate output
is in `search/results/b06-tag-operands-2026-12-05.txt`. This rules out using
that finite descriptor as a deterministic controller on the observed data;
it is not a theorem about all possible decoders. Next add payload-role
signatures once, and if the abstraction remains nondeterministic, move to a
symbolic orbit invariant instead of expanding the shape table indefinitely.
The updated manuscript source compiled under `nix develop .#paper` to a
temporary 5-page PDF (227,028 bytes); the tracked PDF was left at its prior
checkpoint.

### B06 fourth data-bearing re-entry — 2026-12-05

`archiveActive_zero_endpoint_BP_wrapped_payload_fourth_reentry` extends the
wrapped-payload route from six to eight exact LO contractions for arbitrary
`x` and caller suffix. After the third decoded state, its continuation is
`q = B (B x)`; the generic B-continuation theorem exposes a fourth decoded
state with payload `B x`, continuation `secondArg`, and argument
`T₀ q secondArg`. All earlier history is preserved. The theorem audits to
`[propext, Quot.sound]`, and pinned full-module Lean compilation passes.
The focused Rust option `--b06-fourth-reentry-only` checked all four exact
states for seeds S/B/T₀; output is preserved in
`search/results/b06-fourth-reentry-2026-12-05.txt`. This does not supply
recursive instruction semantics or a halting observer.

The bounded payload-aware signature refinement produced 52/44/27 states and
56/58/29 edges and remains nondeterministic. Its limitations and reopening
criterion are in `dead-ends/B06-bounded-spine-signature-state.md`. Next
derive a symbolic invariant for the fourth state's continuation before
testing another dispatch.
The updated manuscript compiled in the pinned paper shell to a temporary
5-page PDF (237,541 bytes); the tracked PDF remains at the prior checkpoint.

Focused public search on 2026-12-05 found no newer independent result than
the Nov. 26/28 Forage409 v2 and cstrawberry exchange already summarized in
`LITERATURE_WATCH_2026-12-03.md`; see today's watch entry for claim scope.

### B06 S-headed second-step lemma and widened probe diagnostics — 2026-12-04

Lean now proves `b06TaggedCallInput_second_step_s_head`: when an arbitrary
decoded tag is S-headed, the second LO contraction selects the first
saturated S redex on the extended tag/call spine and preserves the remaining
stored arguments plus caller history in the suffix. The full pinned module
compile succeeded and the module's axiom output includes the theorem. This
does not cover non-S-headed tags or prove the widened grammar invariant.

The Rust probe replayed 1,024 windows from each S, B, and T₀ seed. Every
decoded tag was S-headed; both selected redex addresses were at the predicted
prefixes in all 3,072 windows. Spine-arity buckets (0,1,2,3+) were
S [402,0,578,44], B [493,10,68,443], T₀ [494,10,260,260]. Maximum leaf
counts were 358,890, 216,880, and 94,474. This is bounded evidence only.
Next: prove or refute the tag-shape invariant outside these traces before
attempting machine semantics.

### B06 widened grammar and 1,024 LO windows — 2026-12-04

Added `b06TaggedCallInput_first_step_lo`: for arbitrary tag, payload,
continuation, argument, and retained history, the widened
`S tag payload continuation argument ++ history` frame takes one exact LO
step to `(tag continuation (payload continuation)) argument ++ history`.
The pinned Lean module compile succeeded; the new theorem audits to
`[propext, Quot.sound]`. It does not characterize the second contraction for
an application-shaped tag. The existing strict B-call two-step theorem and
S-headed continuation closure are the only general two-step results.

The focused Rust probe followed 1,024 two-step windows from each of `S`, `B`,
and `T₀`, with no widened-decoder failure. Across all three runs the
continuation shape condition held 1,024/1,024 times, the first selected
redex was at the expected prefix 1,024/1,024 times, and both selected
addresses were left-only in 1,024/1,024 windows. Tag transition matrices
(rows and columns ordered `S`, application, variable) were `[[112,290,0],
[289,333,0],[0,0,0]]` for `S`, `[[493,10,0],[9,512,0],[0,0,0]]` for `B`, and
`[[484,10,0],[10,520,0],[0,0,0]]` for `T₀`. Maximum leaf counts were 358,890,
216,880, and 94,474; each final term had one marker. These are bounded
selected-LO/parser observations, not an unbounded grammar invariant or
universality result. In particular, after a tag becomes an application the
second step is not thereby a Lean instance of the strict B-call macro.

Next: formalize the second LO step under explicit tag-shape hypotheses and
test whether a closed transition grammar exists. No Frontier15.

### B06 decoded call grammar and three-state re-entry — 2026-12-04

Added the fixed-prefix grammar `b06CallInput := B payload continuation
argument ++ history` and `decodeB06CallInput`. Lean proves full round-trip
recovery for arbitrary fields/suffixes. For every `x`, the retained-history
endpoint with payload `B x` returns to a decoded call state; two generic
continuation lemmas then give three successive decoded states in six exact LO
contractions. New declaration audits are `[propext]` or
`[propext, Quot.sound]`, with no `sorryAx` or `trustCompiler`; the complete
B06 module compiled under pinned Lean 4.33.1.

The focused Rust mode `--archive-wrapped-payload-reentry-only` asserts the
first three exact states against those Lean formulas for seeds `S`, `B`, and
`T₀`. Continuing selected two-contraction transitions reaches 5, 8, and 5
decoded states, respectively (maximum leaf counts 405, 619, 621); the marker
survives once. This does not establish an unbounded grammar invariant. For
the `B` seed the eighth output fails the current decoder. Next prove the
general tagged-continuation closure conditions and the exact bounded failure
for this encoding, then test a distinct continuation grammar. No Frontier15.

Focused public search on 2026-12-04 found no new independent result beyond the
Forage409/cstrawberry work already recorded in
`LITERATURE_WATCH_2026-12-03.md`; its selected-controller claims remain
author-reported and were not independently replayed or accepted here.

### B06 retained-history call interface — sixth and eighth residuals — 2026-12-04

Lean theorem `archiveActive_zero_endpoint_BP_sixth_step_lo` contracts the
saturated `S q (T₀ q) payloadCall` redex and preserves the older
`q seed payloadCall` call plus every history argument. The new exact theorem
`archiveActive_zero_endpoint_BP_payload_call_exact` then applies the existing
two-step arbitrary-base B-iterator result: `B payload payloadCall payloadArg`
reduces to `payloadCall payloadArg (payload payloadCall payloadArg)`, with the
right call, middle, copied middle, event, and arbitrary suffix retained. Both
new declarations audit to `[propext, Quot.sound]`; pinned Lean module compile
exits 0.

The Rust replay now checks the exact symbolic fourth-, fifth-, and eighth-step
residuals for concrete payloads `S` and `B`; all exact-tree assertions pass.
This is a parameterized payload-call interface, but it gives no source-machine
instruction semantics, control decoder, or invariant for re-entry. Next define
a history-expanded call/return grammar and try decoding control and payload
from its returned term. No Frontier15.

### B06 fifth successor — retained zero history — 2026-12-04

Added `archiveActive_zero_endpoint_BP_fifth_step_lo`, the exact LO step that
contracts the embedded seed `T₁ q = S S T₀ q` to `S q (T₀ q)` inside the left
call of `fourthTail`. It is uniform in payload and caller suffix. The pinned
Lean 4.33.1 compile exits 0; the axiom audit is `[propext, Quot.sound]`.

Extended the Rust exact-tree assertions to compare the fourth and fifth
successors against the Lean formulas for `S` and `B`; both payload cases pass
and continue through the same 32-step bounded traces. This exposes a tower
layer being consumed inside the retained history, but no repeatable machine
configuration or decoder has been identified. Next derive the sixth
successor and test whether this exposed relation generalizes over the
history state. No Frontier15.

### B06 formal fourth successor and concrete trace agreement — 2026-12-04

Added Lean theorem `archiveActive_zero_endpoint_BP_fourth_step_lo`, extending
the arbitrary-payload, arbitrary-suffix selected path through the saturated
redex `S seed (q seed) payloadCall`. Full pinned Lean 4.33.1 compilation
exits 0; its axiom audit is `[propext, Quot.sound]`.

The Rust probe now checks the exact residual after four LO contractions
against the symbolic formula for payloads `S` and `B`; both exact tree-equality
assertions pass. The same examples continue for 32 steps without normalizing;
the inert caller marker remains once and every selected redex stays below the
left branch. This cross-check supports the local trace only; it does not show
that these later terms encode a machine configuration. Next formalize the
fifth successor and seek a decoder-bearing history grammar. No Frontier15.

### B06 formal first three successors — retained zero history — 2026-12-04

Lean theorems `archiveActive_zero_endpoint_BP_first_step_lo`,
`archiveActive_zero_endpoint_BP_second_step_lo`, and
`archiveActive_zero_endpoint_BP_third_step_lo` give the first three exact
`LOStep` contractions from the endpoint of
`archiveActive_zero_endpoint_BP_four_lo`, uniformly for arbitrary payload and
finite caller suffix. They contract `S S payload (B q)`, then
`S (B q) (payload (B q)) seed`, then `(B q) seed`, while carrying all remaining
history fields, event and suffix. The pinned Lean 4.33.1 module compile exits
0; all three `#print axioms` reports are `[propext, Quot.sound]`. The Rust
32-step trace remains bounded evidence, not a recurrence theorem. The initial
compile attempt used the wrong Lean root; proof drafting also exposed a
duplicate helper and malformed application. The final module-root compile
succeeded.

Next formalize the fourth LO successor, then define and test an explicit
history-expanded configuration grammar and decoder. No Frontier15.

### B06 zero-history endpoint — next strict-LO segment — 2026-12-04

Added and ran `--archive-zero-history-follow-on-only` in the pinned local
Rust shell. Starting at the exact four-step endpoint from
`archiveActive_zero_endpoint_BP_four_lo`, with caller suffix `[Var 77]`, both
payloads `S` and `B` remain reducible through 32 further strict-LO steps. All
selected redex addresses begin with `L`; the marker remains once. The outer
spine arity grows from 8 to 18 (maximum 19); leaf counts finish at 711 and 692
from starts 121 and 141. This suggests continued activity in the retained
history, not a decoded next configuration or a proof of unbounded growth.
The experiment makes the closure gap concrete: these outputs need a grammar
and decoder before they can count as repeated machine dispatch. Reproduce:

```sh
nix develop .#search -c cargo run --locked --manifest-path problems/wolfram-s-combinator/search/Cargo.toml --example b06_archive_dispatch -- --archive-zero-history-follow-on-only
```

The first attempt inside the sandbox failed before Cargo because it could not
reach the active Lix socket; the same command succeeded outside the sandbox.
Next formalize the exact first successor and search for a decoder-bearing
configuration grammar. No Frontier15.

### B06 payload preservation — second active tower-pair dispatch — 2026-12-04

Formalized named zero and positive endpoints for `archiveActive` and proved
each endpoint map injective in its arbitrary payload. Also proved that
`applyLOArguments` is injective in its left argument for every common finite
suffix. The five declarations
`applyLOArguments_suffix_left_injective`,
`archiveActivePositiveIteratorNext_injective`,
`archiveActiveZeroIteratorNext_injective`, and both `*_suffix_injective`
variants compile under pinned Lean 4.33.1 and audit with no axioms. Existing
`archiveActive_positive_iterator_suffix_lo` and
`archiveActive_zero_iterator_suffix_lo` give the corresponding arbitrary
payload/suffix selected paths. Thus this macro cannot identify different
payload terms at its endpoint; a decoder into a next machine configuration
has not been established.

The targeted Rust replay checked `S` versus `B` for zero and positive controls
1–3 with three finite suffixes; all 12 paired cases matched the stated
endpoints and retained the marker terms. Existing theorems already route the
relay-generated `T_(level+2) F0` payload through a second dispatch and two
further endpoint shifts with arbitrary suffixes. Next define a
history-expanded configuration grammar containing these endpoints and test
closure plus control/payload decoding under the following dispatch. No
Frontier15.

### B06 observer subroute — suffix counterexample and bounded refinement — 2026-12-04

The first stable table `[2,0,1,1,0,1,0,0,0]` fails the arbitrary-suffix
obligation: appending closed `A = S B B` makes the zero and positive boundary
observer values equal for every level. Lean theorem
`b06StableObserver_A_suffix_collision` proves this all-level collision and
audits to `[propext, Classical.choice, Quot.sound]`; the pinned local Lean
compile exits 0 without `sorryAx` or `trustCompiler`.

Rust CEGIS over all 59,049 three-state tables found 90 stable, separating
tables for levels `0..4`, 32 LO contractions, and six suffix contexts. Its
first table `[1,0,0,1,2,2,0,0,0]` separated all levels `0..128` on those six
contexts but failed stably on `[S,S]` at every tested level. Adding `[S,S]`
still left 60 tables. A separate all-table scan imposed the sufficient
condition that every realizable right-context action be injective over the
state closure generated by the S-state and arbitrary hole state 0. Exactly
9,981/59,049 tables met that condition; 7,653 also had constant observer
states along all six bare traces, but none separated zero from every positive
level `0..4`. These are bounded Rust classifications only. They refute the
first readout's uniformity and fail to find a three-state observer in the
specified suffix-injective stable class for this trace sample; they do not
disprove universality or cover larger observers.

Status: observer-synthesis subroute parked at a precise finite boundary;
B06 remains active. Next: follow two distinct relayed payloads through a
second active tower-pair dispatch under arbitrary caller suffixes, then test
whether control and payload return to a representable configuration. No
Frontier15.

### B06 follow-on — finite observer synthesis and branch readout — 2026-12-04

Lean defines two fixed two-state bottom-up tree automata: odd leaf count
(application combines child states by XOR) and odd root-spine depth (each
application toggles the left-child state). The axiom-free theorem
`b06Probe_closed_regular_observer_values` evaluates them on the closed
baseline and both 16-step outputs: baseline is rejected by both, both outputs
are accepted by leaf parity and rejected by spine parity. Therefore these
small observers do not separate the fork outputs.

Rust exhaustively tested all 32 two-state bottom-up observers on the closed
signature `{S, app}`; none separates the outputs. Lean theorem
`b06Probe_no_two_state_observer_separates_fork_outputs` formalizes this finite
classification (axioms `[propext]`). Rust enumerated all 59,049 three-state
observers; 1,590 separate the endpoints. It ranked them by early acceptance
over the fork and first resumed step for all 109 baseline redex alternatives.
A minimizing table starts `S` in state 0 and uses row-major application table
`[1,0,2,2,1,1,2,0,2]`; Lean proves the exact left and right output states are
1 and 2 in `b06Probe_three_state_observer_separates_fork_outputs` (axioms
`[propext]`).

On the full Rust cone, all 109 alternatives completed 32 LO steps with no
normal forms or leaf-cap hits (cap 250,000; maximum 4,149 leaves). State 1
occurs on only one trace, the `LLLLLLLLRL` fork at time zero; the other 108
traces never enter it within the horizon. The two-state impossibility is
exact for this endpoint pair; the three-state result is a bounded branch
identity detector for this single closed baseline cone, not a general event
or halting detector. No universality conclusion follows. Next test whether
this readout can transfer to a data-bearing B06 dispatcher transition with
an explicit event semantics. No Frontier15.

### B06 follow-on — closed retained-history fork divergence — 2026-12-04

Replaced the final passive hole in the level-zero retained-history probe with
the closed normal-form term `S S S`. From the resulting 1,878-leaf closed
baseline, two legal contextual contractions at `LLLLLLLLRL` and
`LLLLLLLLRRR` yield closed fork states. Lean proves each fork has a 16-step
strict-LO continuation; the closed outputs remain syntactically distinct and
each has 2,603 leaves. `b06Probe_closed_baseline_closed`, both fork-step
theorems, both 16-step path theorems, closedness preservation, and output
distinctness were kernel checked locally. The path/closedness audits use only
`[propext, Quot.sound]`; the distinctness and initial contextual steps are
axiom-free; no `sorryAx` occurs. A focused pinned Rust replay independently
reports both 16-step traces closed and distinct with the same leaf counts.
The closed-state version of the broader suffix scan also completed all 75
history-redex alternatives through 32 LO steps, with no early stop or first
redex change; maximum sampled size was 3,635 leaves. It reproduced the two
component-6 changes from 44 to 56 leaves. Targeted `rustfmt --check` passed,
and the updated three-page LaTeX note compiled and was visually reviewed.
This is a finite closed-term fork-and-continue witness, not an event detector,
universal machine, or disproof of universality. Literature refresh and scope
comparison: `LITERATURE_WATCH_2026-12-03.md`. Next fix a candidate regular
observer and determine whether these reachable outputs alter its value.
No Frontier15.

### B06 follow-on — resumed LO contracts re-entered frame — 2026-12-04

Extended the two item-0 retained-history fork traces through resumed step 12.
The generic theorem `b06Probe_twelfth_resumed_lo` contracts the `T₀ n` prefix
after step 11 has reactivated the archived frame call, yielding
`(B n)(B n)(T₁ n)` while preserving the two fork histories and remaining
caller suffix. Both fork-specific step-12 wrappers are proved. The pinned
Lean compile exited 0; the three new step declarations audit to
`[propext, Quot.sound]`, with no `sorryAx`. New theorem
`b06Probe_history0_twelfth_outputs_distinct` proves the fork outputs remain
different after step 12 and is axiom-free. The trace remains a finite selected path on a term with
a passive marker; no closed observer, machine, or universality result follows.
The periodic literature check found unchanged source pins and no public
challenge adjudication; see `LITERATURE_WATCH_2026-12-03.md`. Next continue the
exact trace past this contraction and formulate a detector on closed terms.
No Frontier15.

### B06 follow-on — resumed fork traces through step 14 — 2026-12-04

Extended both exact history-item-0 fork paths through steps 13 and 14.
`b06Probe_thirteenth_resumed_lo` contracts the `S S n (B n)` prefix exposed
after step 12; `b06Probe_fourteenth_resumed_lo` contracts the resulting
three-argument S prefix. Both generic theorems preserve arbitrary history and
caller suffix, with wrappers for the two measured forks. The pinned Lean
module compile exited 0. Step audits are `[propext, Quot.sound]`, and
`b06Probe_history0_fourteenth_outputs_distinct` is axiom-free. This remains a
finite selected trace in a passive-marker term, not a closed machine or
universality construction. Next extend the trace and analyze regular
observations after removing the marker. No Frontier15.

### B06 follow-on — resumed fork traces through step 16 — 2026-12-04

Extended both item-0 history-fork traces by two more LO contractions.
`b06Probe_fifteenth_resumed_lo` and `b06Probe_sixteenth_resumed_lo` continue
the active tower prefix while preserving an arbitrary history term and caller
suffix. Both fork-specific wrappers are proved. The pinned Lean module
compile exited 0; step audits are `[propext, Quot.sound]`, and
`b06Probe_history0_sixteenth_outputs_distinct` is axiom-free. The passive
marker and finite selected-path limitations remain. Next continue the trace
and separate candidate regular observations from marker-dependent ones. No
Frontier15.

### B06 follow-on — resumed LO trace reactivates stored frame — 2026-12-04

Extended the two Lean-selected LO traces from six to eleven contractions
after each of the measured retained-history forks. Generic lemmas
`b06Probe_seventh_resumed_lo` through `b06Probe_eleventh_resumed_lo` preserve
an arbitrary history item and remaining caller suffix; fork-specific wrappers
instantiate the two item-0 alternatives. Step 9 activates the relayed payload,
step 10 exposes the call to `archiveFrame 0`, and step 11 contracts the stored
frame. The fork outputs remain distinct after step 11. The pinned local module
compile exited 0; step audits use `[propext, Quot.sound]`, and the distinctness
result is axiom-free (no `sorryAx`). This is a finite selected-path result in
the passive-marker term, not a closed machine, observer event, or universality
claim. No Frontier15. Next continue the exact trace after frame re-entry and
define/test an observer on closed terms.

### B06 follow-on — retained-history alternate reductions — 2026-12-04

Added `retained_zero_history_alternate_probe_only` to
`search/examples/b06_archive_dispatch.rs`. From the exact level-zero state
after the 24-step zero-endpoint composition, it enumerates every redex inside
the explicit eight-item retained-history suffix, excluding the active spine
and final passive marker, contracts each once, then resumes LO for 32 steps.
In the pinned `.#search` release build, all 75 alternatives completed all 32
resumed steps under the 250,000-leaf cap. All keep the same first resumed LO
redex `L^13`. Two contractions in zero-based history item 0, addresses
`LLLLLLLLRL` and `LLLLLLLLRRR`, changed zero-based component 6 of the
pre-history root-spine prefix at resumed step 1: that component has 44 leaves
on the baseline and 56 after either alternate contraction. The passive marker `Var 1` is
never the root head in the baseline or any scanned continuation. Exact
assertions pin the two divergences and full scan counts.

This refutes non-interference of that retained history for this particular
state; it is not a false-marker event, closed-term result, or general
obstruction. Completed the selected-path glue: Lean theorem
`b06Probe_endpoint_selected_path` composes both ten-step endpoint shifts and
the four-step zero-boundary expansion to this exact probe endpoint. Its audit
is `[propext, Quot.sound]`; the pinned module compile exits 0. A fresh public
search and `git ls-remote` check on 2026-12-04 found Forage409 and cstrawberry
still at their recorded pins and no new independent intrinsic fixed-reduction
claim or sponsor adjudication; the author's suites were not replayed.
Lean now proves both first resumed LO contractions, their distinct output
terms, and the exact root-spine component-6 sizes (44 baseline, 56 for each
fork); targeted audits use only standard axioms, with the size proof using
`propext` alone. The module compiles locally. Lean now proves six resumed LO
steps for each fork; outputs after steps two, four, and six remain distinct.
The added step audits use `[propext, Quot.sound]`, and sixth-output
distinctness is axiom-free. Rust's all-75, 32-step result remains broader than
the two exact Lean traces. Next extend the Lean traces toward that horizon or
test an explicitly specified regular observer on closed instances. No
Frontier15.

Sources: [Forage409 v2 announcement](https://community.wolfram.com/t/pure-s-combinator-challenge-constructive-lean-4-proofs-package-open-questions-5-7-10-31-and-catalan-phase-transitions/28682), [cstrawberry fixed-controller article](https://cinematicstrawberry.com/00110000/articles/scombinator.html).

### B06 follow-on — arbitrary contextual rewrite leaves canonical family — 2026-12-04

`B06ArchiveDispatch.lean` proves `archiveQueue_canonical_config_alternate_step`:
from any canonical queue dispatcher, the active cell has a legal contextual
redex at address `RL`. Contracting its internal `B q` changes the cell spine
arity from four to three while leaving the dispatcher prefix fixed. The Lean
audit is `[propext, Quot.sound]`, with no `sorryAx`. This proves that the
proposed canonical-cell grammar is not closed under unrestricted contextual
S reduction. It says nothing against the selected LO orbit, a larger
configuration grammar, or U1/U2 encodings in general. The pinned Rust probe
passes 24 cases (six controls, suffix lengths 0--3), checking the exact
contractum, preserved control/suffix, and spine arity 4-to-3. It confirms the
address law `L^r RL` when the caller suffix has length `r`; the Lean theorem
is general in both control and suffix.

A00's source-pin check still returns Forage409
`fd31dfb0f018e41fef08f6d5ddef6344a10d29b1` and cstrawberry
`47edfaa400209dee85837e032dec0620915004e5`. A01 was recompiled locally from
the existing pinned Mathlib checkout (exit 0); the four core iterator and
dispatcher path audits are `[propext]`. Missing `lemora prepare` metadata in
this linked worktree prevented the CLI wrapper from running, so the existing
checkout was invoked directly without fetching or reinstalling dependencies.

Next: formalize the exact selected-LO cycle-length recurrence. Then test the
relayed payload under another dispatch and study how alternate reductions of
retained zero history affect event observations. No Frontier15.

### B06 checkpoint — 2026-12-04 — iterated tower-pair queue cycle

Composed the generic arbitrary-base cell countdown with the all-index
terminal return. `archiveQueue_tower_pair_cycle_lo` proves one cycle from
canonical dispatcher control `B^m(S T_i T_1)` to `B^(m+1)(S T_i T_1)` for
all `i,m` and caller suffixes, retaining all countdown records, terminal
history, dispatcher records, and suffix in exact order.
`archiveQueue_tower_pair_iterated_cycle_lo` composes any finite number of
cycles, and the control-size theorem proves a gain of exactly two S leaves
per cycle. The four audits are `[propext, Quot.sound]`; pinned Lean compile
exited 0, with no `sorryAx` or `Classical.choice` in these declarations.

Rust's focused second-dispatch probe scans 512 LO steps after the terminal
return for `i=0..8`. Across 46 observed re-entries it asserts the exact
`q -> Bq` and full canonical-cell reset. The observed return times fit
`4n^2+(38+8i)n` within this finite window; the exact timing formula remains
empirical, while the all-finite-cycle existence is formal. Maximum sampled
state is 48,549 leaves. This is a growing deterministic queue orbit, not a
conditional branch or universal machine. The updated three-page LaTeX note
compiled twice without TeX warnings and all rendered pages were reviewed.
Next prove the step-count formula, then resume the relay-payload dispatch and
arbitrary-reduction/spurious-observation screens. No Frontier15.

### B06 checkpoint — 2026-12-04 — all-index terminal return route

`B06ArchiveDispatch.lean` now proves the exact return path for every tower
index `i`: seven dispatcher/exposure contractions, eight contractions per
positive layer, then three zero-cell re-arm contractions. Each positive layer
prepends its three history terms; the zero-cell theorem retains them along
with prior dispatch records and any caller suffix. The new audits are
`[propext, Quot.sound]`, with no `sorryAx` or `Classical.choice`, and the
module compiled locally in the pinned Lean 4.33.1 environment. Rust independently
asserts the complete endpoint and observed delay `8i+10` for 51 cases
(`i=0..32`, outer B-depth 2; depths 3--4 for `i<=8`), maximum sampled state
43,257 leaves. The exact induction replaces the earlier bounded-only
terminal recurrence claim. Scope remains a deterministic queue path: no
branch, machine, or universality result. The then-next action, to compose it
with the generic B-cell countdown, is completed in the iterated-cycle
checkpoint above. No Frontier15.

### B06 checkpoint — 2026-12-04 — exact return grammar and second-tower screen

Local Rust exact-tree assertions verify the first-return formula for
`q_i=S T_i T_1`: `q'=B(B q_i)` and cell `X'A'Y'` with
`X'=Bq'`, `A'=BX'`, `Y'=T_1X'`. Checks cover `i=0..8` and selected
`i=16,32,40,48,56,64`. First-return delay `8i+3` was observed through all
`i=0..32`, plus 40, 48, 56, 64. Follow-up assertions verify every observed
q change is `q -> Bq` and rebuilds the exact cell, on sampled `i=0,1,8,16,32`.
The q-change positions 4, 9, 15, 22 and per-change time `8i+10` are bounded
observations, not yet asserted or proved. At `i=32`, the 250,000-leaf cap
stops the trace after 23 parsed returns. A 512-step, 15-input `j=2..4`,
`i=0..4` screen found no parser-matched queue return after the 32-step prefix;
it does not exclude later returns or other decoders. Next explain the cell
stages and derive the transition-count recurrence, then formalize the
first-return family. Universality remains open; no Frontier15.

The Rust experiment's common start has also been formalized as
`archiveQueue_zero_cell_two_argument_control_endpoint_32_lo`: for arbitrary
stored arguments and suffix, Lean composes the 15-step handoff, exact next
step, and 16-step arity endpoint into 32 exact strict-LO contractions. The
local audit is `[propext, Quot.sound]`; this validates the chosen search
starting state only, not the subsequent re-entry path.

Formalized the q-preserving stage for arbitrary bases: a generic B-iterator
cell decrements one B layer in eight LO steps and can be iterated to its base
with exact history/suffix retention. The tower-pair specialization drains
`B^3 q₀ A Y` to `q₀ A Y` for `q₀=S T_i T_1` at fixed outer control
`B²q₀`; all new audits are `[propext, Quot.sound]`. The separate terminal
Rust probe then tests 27 combinations `i=0..8`, outer depth 2--4: each
returns for the first time at `8i+10` steps with q increment `q -> Bq` and
the exact rebuilt cell. This terminal formula is empirical over the listed
cases; no general proof or conditional instruction follows. Next formalize
that macro inductively and compose it with the 32-step endpoint.

### B06 checkpoint — 2026-12-04 — arity specializations and re-entry family

Added exact 16-step endpoint specializations for S-headed controls with zero,
one, and two stored spine arguments. The pinned Lean compile and axiom audit
passed; each theorem depends only on `[propext, Quot.sound]`, with no
`Classical.choice` or `sorryAx`. The pinned cached Rust release example also
passed. Its bounded `S T_i T_j` scan (`0 <= i,j <= 8`) found initial
queue-dispatch grammar returns only for `j=1`, at times `8i+3` over this
finite range. Earlier focused extension covered `i=9..32`; the final probe
samples `i=0,1,8,16,32` and follows up to 24 returns per sample under a
250,000-leaf cap. This is selected-LO evidence tied to the current structural
parser, not a recurrence theorem, complete configuration grammar, Minsky
machine, or universality result. Next verify exact term identities for the
candidate return control/cell and attempt a Lean first-return lemma. No
Frontier15 enumeration. No external submission is indicated by this result.

Authoritative portfolio: RESEARCH_PORTFOLIO.md. Baseline: 3a84ef5e55dccbe9afa980042cb5196c04db71d8. Owner authorized the replacement universality goal after Frontier14. Execution status: ACTIVE — B06, following the restricted B05 Rule 110 route and six bounded A02-adapter re-entry probes. B04 remains a candidate-breakthrough with an unresolved scope question about its data-aware selected-path controller; continue independent intrinsic research, but make no external solution claim or submission pending scope review. A00–A02 are verified-restricted at the evidence levels stated below; A03's exact tower-counter re-entry route, the fixed-body `A A` B02 dispatcher, and the bounded B03 direct-appender adapter are parked after scoped obstructions. Alternate encodings remain available. The earlier Frontier14 pause is superseded. At substantive milestones, run focused public literature checks and record source, claim scope, overlap, and next action in the literature watch. One active mathematical campaign at a time; P14 is independent. There are 21 mathematical packages (5 A, 11 B, 5 C), plus four P14 stages. Update this table rather than reporting progress only in chat.

| ID | State | Evidence / dependency | Next concrete action / reopen trigger |
|---|---|---|---|
| A00 | verified-restricted | `A00_PRIOR_ART_RECONCILIATION.md`; rechecked 2026-12-05: Forage409 HEAD `fd31dfb0f018e41fef08f6d5ddef6344a10d29b1` and cstrawberry HEAD `47edfaa400209dee85837e032dec0620915004e5` still match exact pins; official challenge page remains open; competing proofs not independently replayed | Reopen only for a changed source or a theorem-level overlap question |
| A01 | verified-restricted | `A01Selector.lean`; locally recompiled 2026-12-05, four principal tower trace audits `[propext]`, no forbidden axioms/errors; zero (6 head steps) and every positive tower (3 head steps), substitution-preserving paths, continuation counts, and selected inert head; Rust trace for n=0..8 | Reopen only for a new selector or decoder question; A02 resolved the initial continuation/interface limitation |
| A02 | verified-restricted | Existing adapter has strict-LO branches and an injective payload decoder. New tower dispatcher: with `s_x=S x`, `p_k=T_k s_x y`, and `q=s_x(Bs_x)y`, Lean proves `T_(k+1)s_x y ->LO^3 x p_k (y p_k)` and `T_0s_x y ->LO^5 y q (s_x y q)`. Both continuations have two arguments and distinct heads; marker multiplicities are positive `(3,3)`, zero `(5,4)`. Both traces preserve a passive normal register frame. Lean reports only `propext` for selector results; no `sorryAx`. For `step=seed=S`, an all-level Lean induction proves the output is a no-redex term; Rust checks levels 0–8 and exact `2n+5` counts. Rust also passes 16/80 iterator cases and 80 positive-dispatch control cases. LaTeX source: `paper/b02-tower-iterator.tex`. | Closed at the restricted macro/calling-convention criterion; reopen if A03 reveals a concrete decoding or storage gap. |
| A03 | parked (exact tower-counter re-entry route obstructed) | Earlier common-continuation and branch-specific searches remain bounded-inconclusive as separately recorded. Activation probe: 256 control tuples × positive levels 1–3 and zero = 1,024 traces, strict LO capped at 128 steps / 2,000,000 leaves; 256 reached the horizon without selecting the trailing branch, 768 selected it earlier, no leaf caps. All 16 tuples surviving all four tests have `a=c=SSS`, with `b,d` arbitrary in the four-control grammar. Lean proves the six-step positive decrement, all-level descent, zero boundary, and 12-step re-arm under arbitrary suffixes. Generic `sss_control_peel_s_payload_suffix_lo` proves `SSS (S c d) y z ->LO^3 c y (d y) (S (S c d) y) z`; for `lift = S SSS`, Lean proves the second and third exact peels as `sss_zero_double_cycle_lo` and `sss_zero_triple_cycle_lo`. Rust matches four exact cases from re-arm through three peels (nine steps, suffix lengths 0–3). Lean proves the resulting payload `zero p2` has three spine arguments and cannot equal any exact `S c d`; this blocks only the same two-argument peel schema, not the LO orbit. A single-instance post-third-peel trace now follows 256 strict-LO steps under a 2,000,000-leaf cap: horizon reached, 13,444 leaves and 247 redexes. All 256 selected addresses are left-only; path depths begin 11,10,12,13,12,13,14,13,14,15,14,16 and end 128,129,130,129,131,132,131,132,133,132,134,135. No exact period 1–64 occurs in the sampled `(spine_args(x), spine_args(y), spine_args(z))` signatures of selected redexes. This is bounded evidence about one orbit/signature, not an unboundedness or nonperiodicity theorem. The new Lean declarations audit to `propext, Quot.sound`; no `sorryAx`/`trustCompiler`. Pinned Rust passes 1,280 decrement, 1,280 full descent, 256 zero boundary, 64 re-arm, 64 zero-cycle, four double-cycle, four third-peel, and 1,024 generic peel checks. Bounded re-entry remains 512 transitions with zero exact-state hits, normal forms, or leaf caps; this excludes only the listed family/horizon. Lean theorem `sss_zero_cycle_state_ne_positive_active` (audit `propext`) shows that the first zero-cycle output cannot re-enter any exact positive tower-counter active state: the final branch has 2 versus 3 S-spine arguments. This excludes only that state family, not other decoders or later orbit returns. No counter semantics, Minsky instruction, second-register invariant, halting observation, or universality result is proved. Evidence: `A01Selector.lean`, `A03_INSTRUCTION_SYNTHESIS.md`, `search/examples/a03_garbage_activation.rs`, `paper/b02-tower-iterator.tex`. | Keep this exact re-entry route parked; reopen only with a distinct decoder or adapter. Main campaign proceeds to B02 archive-aware zero-endpoint analysis. |
| A04 | queued | A03 | Uniform Minsky simulation, no false halts; owner checkpoint for credible full solution |
| B01 | parked (bounded grammars) | `dead-ends/B01-small-marker-adapters.md`; 527 multi-marker continuations / 277,729 ordered pairs through 5 leaves; narrower one-marker grammar through 6 leaves. Local Rust reports no common decoded frame under the listed predicates. | Reopen with a new decoder/state representation or CEGIS refinement; do not enlarge the same grammar blindly. |
| B02 | parked (fixed-body `A A` route obstructed by QQQ) | `B02_COUNTER_ENCODINGS.md`; exact 14-step active core is Lean-proved syntactically QQQ; Waldmann's QQQ theorem gives infinite head reduction, so this body never consumes the saved suffix. Rust confirms all 53 active cores at steps 12–64 for levels 0–8 are QQQ and syntactically identical across levels. This blocks the fixed-body `A A` dispatcher only; alternate B02 encodings remain available. | Reopen only with a distinct active body or a new queue/counter decoder outside the QQQ route; do not extend the same 64-step trace. |
| B03 | parked (bounded direct appender adapter screened) | `B03_TAG_SYSTEMS.md`, `B03_STEP_SYNTHESIS.json`, and `dead-ends/B03-small-step-appender.md`; all 2,056 pure-S step trees through 9 leaves screened for `T0/T1` under `Cell(tag,tail)=S tag tail`. Of 11,221 emitted suffix contexts probed, 9,370 replayed the old tag, 101 reached the new tail, 1,750 were inconclusive; no candidate had every context in both branches reach the new tail. The previous exact A02 relative contexts also replay the old head by Lean theorem `b03_relative_queue_context_replays_old_head`. | Reopen only for a different decoder, tag pair, queue representation, or materially new step grammar. Do not rerun the identical bounded scan. |
| B04 | candidate-breakthrough (scope unresolved; independent work continues) | `FORAGE409_V2_LOCAL_REPLAY.md`; at pinned Forage409 commit `fd31dfb`, locally compiled the full CTS Lean module and imports under Lean 4.33.1. `program_free_cts_halting_iff` audits `[propext, Quot.sound]`; it proves universal CTS halting equivalence along a fixed term-aware selected path of valid S contractions. This is a credible solution candidate under the sponsor's weaker selected-path interpretation. B04's own fixed-LO queue theorem and bounded handler screens remain separate and do not test that controller. | Preserve as a scope candidate; obtain owner review before any public solution claim or submission. The intrinsic portfolio continues under B06 while the scope question is unresolved. |
| B05 | verified-restricted (published polynomial and exact adapter re-entry routes) | `B05_RULE110_GATE.md`, `B05SpineObstruction.lean`, `search/examples/b05_rule110_gate_probe.rs`, and `search/examples/b05_adapter_reentry.rs`. Rust replay checks all eight Boolean neighborhoods: outputs match `D_NAND` states d1/d2 and Rule 110, but every output has zero LO contractions. Lean proves spine-at-least-two preservation, impossibility of reducing `G x y z` to the polynomial's `S w` output, and absence of a spine-at-least-two d2 representative in this algebra. Six A02 adapter traces (old bit 0/1/2 × next bit 0/1) remain active for 96 LO steps with 2,074–2,485 leaves and no exact tower-selector re-entry. These are two scoped route results, not general obstructions. | Reopen only with a different state encoding or a structure-based multi-component decoder at spine arity at least two. Any finite-algebra evaluation is an invariant, not a changing runtime state. |
| B06 | active (Lean-proved depth-raising strict-LO orbit schema; universality open) | `B06ArchiveDispatch.lean` proves `F_n(H) ->LO^(12*n+94) F_(n+2)(H')`, exact per-pass history growth `6*n+41`, and iteration from fixed closed `F_0([])` with prefix length `12*k^2+82*k` and history growth `6*k^2+35*k`. Exact suffix witnesses show the original history is retained behind generated prefixes (`3*n+25`, `6*n+41`, and `6*k^2+35*k`). Both recursive ladder recorders prove their history prefix canonically equals the run from empty history, and their returned argument is history-independent at fixed input/depth; prefix lemmas audit `[propext]`, argument lemmas are axiom-free. This local result does not cover the surrounding finite macro routes or a data-dependent branch. Full module compiles locally without `sorryAx` or `trustCompiler`. Rust matches three passes at depths 2/4/6, with lengths 94/118/142, histories 41/94/159, and max 29,362 leaves. This establishes a depth-growing nonterminating LO family, not a machine instruction or universality. | Compose the canonical ladder maps through the finite routes, then test for a returning data-dependent branch; if a route term depends on history, identify the exact read and its control effect. No Frontier15. |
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

### B06 arbitrary-tag call grammar — 2026-12-04

Added `b06TaggedCallInput` and `decodeB06TaggedCallInput` for
`S tag payload continuation argument ++ history`. Lean proves round-trip
decoding; `b06CallInput_two_step_tagged_closure` proves the general two-step
call result is accepted whenever the continuation is S-headed with at least
two stored spine arguments. Both audits are `[propext]`. This does not prove
that the condition persists on the orbit.

The strict parser's B-seed output at its first failure is experimentally
rooted at S with spine arity 16 and an application as its first spine
argument. `decodeB06CallInput_rejects_application_prefix` proves that general
rejection class; the exact 8-step reachability remains Rust evidence. With the
arbitrary-tag parser, the pinned Rust probe completes 256 two-contraction
transitions for seeds S, B, and T₀ without parser failure; maxima are 40,344,
27,509, and 17,290 leaves, and each trace retains its inert marker once. This
is a bounded grammar candidate, not machine semantics or a universality
result. Next prove or refute the active-field continuation-shape invariant.
The LaTeX source was updated and passed pinned pdflatex draft-mode compilation
without new box warnings. The existing PDF was not regenerated or visually
checked because the required PDF operation-marker helper is unavailable in
this environment; the PDF remains at the preceding milestone.

### B06 arbitrary-continuation call macro — 2026-12-04

Added `b06CallInput_two_step`, which proves for arbitrary payload,
continuation, argument, and retained history that the exact two-step LO macro
maps `B payload continuation argument ++ history` to
`continuation argument (payload continuation argument) ++ history`. It
preserves the full history suffix. The existing one-layer-B and T₁ decoded
re-entry results now follow from this common formula. Full pinned Lean 4.33.1
compilation passed; the new theorem audits to `[propext, Quot.sound]`, with no
`sorryAx` or `trustCompiler` in the captured audit. The targeted pinned Rust
replay passed with 5/8/5 decoded transitions for seeds S/B/T₀; seed B reached
619 leaves and retained its marker once. This is a general call-macro formula,
not closure of the decoder for arbitrary continuation shapes. Next prove the
exact parser failure boundary after the eighth B-seed transition, then refine
the grammar. No Frontier15.

### B06 follow-on — exact S-spine application transition — 2026-12-04

Added `archiveQueue_s_spine_lo_step_explicit` and
`archiveQueue_s_control_application_exact_lo`. With an explicit split of an
S-headed term's stored spine arguments plus its incoming arguments into the
first three operands and the residual suffix, Lean proves the exact next
strict-LO contraction. Both audits are `[propext, Quot.sound]`, without
`Classical.choice` or `sorryAx`; pinned Nix Lean compilation passed. This
replaces existential redex selection with a caller-supplied decomposition,
but remains a one-step transition schema and proves no B06 recurrence or
decoder. Next instantiate it at the 15-step endpoint for control arities
0/1/2, then compare higher arities and test for a repeatable transition.

The schema has exact specializations for zero, one, and two stored arguments
(`archiveQueue_s_control_arity_{zero,one,two}_lo`), all with the same axiom
audit and no `Classical.choice`/`sorryAx`. These locate how the first three
redex operands draw from stored versus incoming arguments. They remain local
application facts. The new composition
`archiveQueue_control_post_handoff_fifteen_exact_next_lo` combines the
arbitrary-control 15-step prefix with that exact rule, under an explicit split
of `spineArgs q ++ tailArgs`; it proves the exact 16-step residual and audits
to `[propext, Quot.sound]` without `Classical.choice` or `sorryAx`. Next
instantiate it for zero, one, and two stored control arguments and test the
resulting shapes for recurrence.

The cached Rust replay now reconstructs the exact 15-step endpoint spine and
asserts the selected redex and contractum for all 781 controls with leading
`S` arity 0--4 and arguments from `{S,B,T0,T1,v}`. The maximum term was 2,352
leaves under the 250,000 cap; targeted `rustfmt --check` and the pinned release
example passed. Within each arity class the next 16 addresses agree; the
first split from `q=S` is at step 16 for positive arities, at address depth
`13 + arity`. This is bounded trace evidence only. Next instantiate the Lean
endpoint theorem for arities 0/1/2, then test whether the exact residuals
return to any usable dispatcher shape.

### B06 follow-on — quantified 15-step control prefix — 2026-12-04

Extended the arbitrary-control Lean path to 15 strict-LO contractions for all
`q : Tpl` and caller suffixes. The checkpoints at 5, 6, 7, 10, and 15 steps
are `archiveQueue_control_post_handoff_{five,six,seven,ten,fifteen}_lo`; the
explicit axiom audits are `[propext, Quot.sound]` and contain no `sorryAx`.
At the endpoint the term is headed by `q (B A) Y`, followed by `v2` and
`(q (B A) Y) v2`; all computed history and the caller suffix remain applied.
Specializing `q=B` exposes the previously formalized `B (B A) Y` split. This
is now a quantified selected-path result, but it proves no machine transition,
fixed readout, or universality. Local pinned Lean compilation passed. Next
classify the LO step from the q-headed endpoint by `spineArgs q` and test for a
repeatable transition under explicit structural hypotheses.

### B06 follow-on — arbitrary-control prefix and first dependency — 2026-12-04

Lean now proves the first five post-handoff strict-LO contractions for every
control `q` and every retained suffix
(`archiveQueue_control_post_handoff_five_lo`). The sixth contraction is also
proved for every `q` and suffix
(`archiveQueue_control_post_handoff_six_lo`), ending in the explicit
q-dependent residual `S u (q u) v1 ...`. Both audit to
`[propext, Quot.sound]`, with no `sorryAx`. This identifies where the
fixed-`B` continuation stops being a uniform syntactic formula; it does not
prove that the subsequent LO address varies or that a dispatcher is encoded.
The fixed-`B` 15-step endpoint is preserved separately. Local pinned Lean
compilation passed. Next characterize the q-sensitive continuation and state
the useful common macro under exact hypotheses on `q`.

### B06 current checkpoint — nested control-tree challenge — 2026-12-04

The active probe tests all 3,405 ordered application trees with one to four
grammar atoms from `{S,B,T_0,T_1,v}` as `q`; `v` is an inert open-term marker,
so the closed pure-S subfamily is included. Every case shares at least the
first 15 additional strict-LO addresses with `q=S`; first split is `q=B`,
additional step 16, `L^13` versus `L^14`. Largest sampled reduct: 2,299
expanded syntax leaves (cap 250,000). Local Lean compilation proves the
root-contraction contrast at the control call: `B E R` contracts with no
axioms; `S E R` has spine arity two and is not a root redex (the latter two
theorems audit `[propext]`). General Lean theorems
`archiveQueue_s_spine_lo_step` and
`archiveQueue_control_call_s_spine_step` prove that an S-headed control with
one or more stored spine arguments has an LO redex inside its isolated call;
both audit `[propext, Classical.choice, Quot.sound]` with no `sorryAx` or
`trustCompiler`. This does not prove the enclosing residual selects that call.
At the `q=B` split, the selected redex at `L^14` has argument leaf counts
`(1,8,11)` and is not the original `B E R` call, so this local criterion does
not yet explain the observed global address.
Pinned Nix Rust, rustfmt, and Lean checks passed; see the B06 dossier and state
for exact commands/status. Next connect the local S-spine criterion to the
full residual by proving the common post-handoff 15-step theorem with
arbitrary `q` and suffix. Literature claims and scope are refreshed in
`LITERATURE_WATCH_2026-12-03.md`.

### B06 follow-on — shared post-handoff redex prefix — 2026-12-03

After `archiveQueue_zero_cell_control_handoff_next_lo` (checkpoint
`51aac34007dcf0cc5f14fcef156d3d986a50cd57`), a new bounded Rust trace follows
16 additional strict-LO contractions from the 16-step handoff for 13
controls: `S`, `B`, `B T_0`, `B T_1`, a variable, `S S S S`, `T_0`, `T_2`,
`T_3`, `S S B S`, `S B S B`, `S B B T_1`, and `B (B T_2)`. All 13 runs share
the first 15 selected redex addresses and diverge at the 16th; each reaches the
16-step horizon and stays below the 250,000-leaf cap (largest sampled term:
1,292 leaves). This is address agreement on 13 instances only, not proof of
equal residuals or uniform behavior for arbitrary controls. The release example passes in pinned `.#search` using the existing
`.workspace/b06-rust-target` cache. Next, use hypothesis-directed counterexample
controls to challenge a generic 15-step prefix, then attempt its exact Lean
statement and characterize the first control-sensitive residual. No
universality claim follows.

### B06 follow-on — redex depth tracks tested root-spine arity — 2026-12-03

Expanded the bounded probe to 781 controls `q=S x_1 ... x_k`, with
`k=0..4` and each argument from `{S,B,T_0,T_1,v}` (1, 5, 25, 125, and 625
controls by arity). After the already proved 16-step zero-cell prefix, the
next 16 selected redex addresses are identical within each arity class.
Relative to `q=S`, all classes share the first 15 addresses; at the 16th, the
address depth is `13+k` (13 through 17). The largest sampled term has 2,352
leaves under the 250,000 cap. The separate
mixed 18-control suite still agrees for 15 addresses and then separates.
Pinned `.#search` release execution succeeded using the existing
`.workspace/b06-rust-target` cache; targeted `rustfmt` completed before the
run. This is strategy-position evidence only: the redex address is not a
term-level output, and neither arbitrary arguments nor a configuration
decoder have been proved. The focused public-source search surfaced no new
intrinsic-S result beyond the controlled universality candidates already
tracked; the scope boundary remains open.

Next: challenge the arity pattern with non-`S`-rooted and deeper active
controls, then formalize the common post-handoff macro and a redex-address
relation in Lean. Do not treat the address fingerprint as computation until a
term-carried, sound/reflection observation is established.

### B02 checkpoint update — 2026-12-03

The zero wait state's first macro is now exact: `zZero_wait_boundary_lo`
proves the terminal residual transition under strict LO, and
`zA_frame_reactivation_lo` proves the underlying general frame macro. Both
were kernel-checked in the local pinned Nix Lean source-prefix. The Rust
cross-check matched the five-step path for two archive codes and separately
followed each initial `W_0` for 512 total steps, including that prefix, with
zero violations of the observed `LR` then left-only path pattern. See
`B02_COUNTER_ENCODINGS.md` and the current
`STATE.md` for exact sizes, axiom audits, and limitations. The old table's
“characterize `W_0`” action is superseded: the next action is to decode the
post-zero residual and account for duplicated body copies, with no inference
of infinite behavior from the finite trace.

### B02 follow-on — twelve-step fixed-body phase (2026-12-03)

For the fixed body `A A`, `A=S(SS)(SS)`, Lean now composes five strict-LO
steps after the verified seven-step endpoint. The exact 12-step residual
retains the full argument suffix, and its fixed endpoint spine decoder is
`n+3` for every starting level. The path theorem audits to
`propext, Quot.sound`; the index theorem additionally uses `Classical.choice`.
No `sorryAx` or `trustCompiler` appears. The direct Rust checker constructs
code `A A`, argument `B`, and an empty original suffix, then matches the
transcribed endpoint for levels 0--8. This remains a finite fixed-body phase,
not a recurrence or a machine step. Next prove a later phase recurrence or
show exactly where the candidate family fails to close.

### B02 follow-on — thirteenth strict-LO step (2026-12-03)

Lean proves the next LO contraction after the twelve-step endpoint: it reduces
`A (B A)` inside `u=(A(B A))B`, retains the complete suffix, and leaves the
spine index at `n+3`. Audits are `propext, Quot.sound` for the path and add
`Classical.choice` for the index theorem; no `sorryAx` or `trustCompiler`.
Direct Rust starts from the exact `A A` zero residual with argument `B` and
matches both the 12- and 13-step endpoints for levels 0--8. This gives one
transition, not a repeatable phase theorem.

### B02 follow-on — 64-step normalized spine scan (2026-12-03)

Pinned Rust constructed the exact Lean residual `zZeroActiveResidual (A A) B
n []` for levels 0--8 and traced 64 strict-LO steps. It matches the
transcribed Lean endpoints at steps 12 and 13 for every tested level. For levels 2--8,
the normalized active-subterm spine index (`decoded index - starting level`)
agrees at all 65 observations. Levels 0 and 1 have early checked-subtraction
underflows, then remain decoded from step 7 onward. The common offset reaches
16 at step 63 and falls to 15 at step 64; the full sampled tail is recorded in
`B02_COUNTER_ENCODINGS.md`. This is a finite, strategy-specific trace, not a
proof of unbounded growth or translation invariance for arbitrary levels or
times. It motivates a Lean phase-state recurrence attempt and a separate
search for zero-test data beyond the spine scalar. The archive-macro trace
uses code `(A A)B` and remains separate.

### B02 follow-on — positive outer archive at the zero boundary (2026-12-03)

`zPositive_frame_application_with_suffix_lo` proves the three-step positive
frame application for arbitrary iterator level, body, argument, and extra
suffix. Composed with `zZero_wait_boundary_lo`,
`zZero_wait_positive_archive_unfold_lo` proves the eight-step strict-LO path
when the stored code starts with `S T_(n+1) body`. The residual retains the
complete code in its right continuation while exposing the applied body copy
and decremented iterator in the active left branch, under both generated
suffixes. Focused pinned-Nix Lean verification completed; audits are
`propext` and `propext, Classical.choice, Quot.sound`, with no `sorryAx`.
Rust matched the full residual for outer labels 1 and 2 and bodies
`zConfigCode [] 0 0` and `zConfigCode [0] 0 0`;
both address traces were `[LRL, LRL, LR, LRL, LR, LRLL, LRLLL, LRLL]`.
This is not a frame pop, counter decoder, or machine transition. Next derive a
recurrence/decoder for the nested active term and track the applied body copy
against the retained code; the zero-labelled outer-frame case remains open.

### B02 follow-on — active iterator push (2026-12-03)

`zPositive_wait_active_push_lo` proves the next two strict-LO contractions
from the positive-archive residual for arbitrary terms and continuations.
Composed with the eight-step path,
`zZero_wait_positive_archive_push_lo` gives the ten-step endpoint
`S (((v d) ((qBody v) d)) r) (q h)`, with `v=(T_n SS)qBody`. Focused pinned
Nix Lean verification completed through the existing positive-wait recurrence;
both new audits are `propext, Classical.choice, Quot.sound`, with no
`sorryAx`. Rust matched the exact residual for outer labels 1 and 2 and bodies
`zConfigCode [] 0 0` and `zConfigCode [0] 0 0`; both address sequences were
`[LRL, LRL, LR, LRL, LR, LRLL, LRLLL, LRLL, LRLL, LRL]`. Next characterize
`v d` for all `n`, including zero, while tracking all retained arguments.
No counter semantics or archive traversal invariant follows yet. Evidence is
in pushed commit `eb3f6765456640e2135b71388214e4b684ad7262` on
`research/frontier14-proof-resume`.

### B02 follow-on — uniform active descent through zero (2026-12-03)

Added `zApplyArgs` and a reusable strict-LO lifting lemma for a finite list of
right arguments when the active source spine has length at least three.
`zPositive_active_iterator_drain_args_lo` proves the exact four-step positive
layer recurrence with a new generated argument prepended to the saved list.
The induction `zPositive_active_iterator_descends_to_zero_lo` tracks the
resulting list as `[g_0, ..., g_(n-1)] ++ G`, where
`g_j = (q_b v_j) d`, and reaches the zero iterator for arbitrary initial index.
`zZero_active_iterator_drain_args_lo` then proves the five-step zero macro
under the full list; `zPositive_active_iterator_to_zero_activation_lo`
composes both parts. All four iterator theorem audits are
`propext, Classical.choice, Quot.sound`; none includes `sorryAx` or
`trustCompiler`.

The focused pinned-Nix Lean source-prefix check completed through all four
iterator declarations. The list-context helper separately audits to
`propext, Quot.sound`. The Rust `b02_zero_wait_base` example matched the exact residual
after each positive layer and the zero activation for initial indices 0, 1, 2,
and 3; each also matched the ten-step archive prefix. The traces preserve the
right continuation `q h` and every generated argument. This proves a finite
strict-LO macro family only; it does not prove history traversal, a decoded
counter, or computation. `paper/b02-tower-iterator.tex` records the result and
its boundaries. Next investigate an injective history decoder under later
strict-LO evolution, especially the zero-labelled outer archive case.
The source, dossier, state, and paper checkpoint was pushed as
`51fd4fd0360300a0aa824d841b4f3ca5c397f2cd`; `git ls-remote` confirmed the
branch ref matches that SHA.

### B02 follow-on — finite endpoint spine decoder (2026-12-03)

`zApplyArgs_spine` and `zPositiveActiveHistory_length` give spine accounting
for the retained arguments. `zZeroActiveResidual_spine` provides an exact
formula for the zero endpoint; `zZeroActiveResidualIndex_correct` recovers the
iterator level and `zZeroActiveResidual_injective` distinguishes levels when
the initial code, argument, and suffix are fixed. The all-index LO descent is
linked to that named residual. Rust continued four instances for 16 steps;
paths remained left-only after an initial `LR`. This sample does not prove
the decoder survives later steps or that the history is traversable. New Lean
audits contain no `sorryAx`/`trustCompiler`. See the B02 dossier and state
checkpoint for proof and trace details.

### B02 follow-on — exact post-endpoint head phase (2026-12-03)

For the fixed code body `A A` with `A=S(SS)(SS)`, Lean proves two strict-LO
steps from the finite residual that lower its spine index by one for positive
levels, a third step that restores the index, and a seven-step path that ends
at index `n+1`. The suffix remains explicitly applied at every stage. The new
path and index theorems audit to `propext`, `Quot.sound`, and for the final
index arithmetic `Classical.choice`; no `sorryAx`/`trustCompiler` occurs.
Rust matches the exact macro and 16-step continuation for levels 0, 1, 2, and
3, including the asserted endpoint, post-two, post-three, and post-seven
spine values. These exact paths do not close under the original residual
family as currently stated; the fixed-body phase is only a local candidate
counter primitive. The adjacent frame body `[0]` shows different bounded
spine behavior. Next derive the seven-step output's continuation invariant or
identify the precise failure of family closure.

## B06 terminal-stage schema update — 2026-12-04

The finite `i=2..8` canonical spine schema is now represented in Lean by
`terminalSnapshotRecord`, `terminalSnapshotHistory`, and
`terminalParameterSnapshot`, with
kernel-proved history-growth and `spineArgs` lemmas. Audits use
`[propext, Quot.sound]`, without `sorryAx` or `Classical.choice`. Rust exact
checks match this schema against the sampled parameter-indexed snapshots.
These snapshots use different initial tower levels, so their three-term
parameter delta is not a runtime update. In a fixed-seed grid (seeds 1--5,
elapsed stages 0--8), seed 2 has spine arities `[5,10,13,15,18,21,24,27,32]`;
neighboring seeds have different profiles. The inert-marker family does not
make the adjacent-parameter eight-step transition either. The next
requirement is a raw two-parameter runtime schema and a proved LO recurrence
within a fixed-seed run. No terminal increment or universality claim is
proved by this update.

### B06 follow-on — positive terminal macro address law — 2026-12-04

The fixed-seed runtime family now has exact eight-step target assertions for
positive remaining levels 1–3 in sampled seeds 3–5. Synthetic checks cover 40
cases at levels 1–5, two payloads with `a=B x`, and four suffix lists. In
addition to endpoint equality, Rust now asserts the selected LO addresses:
empty suffix gives `[L, LLLL, LLL, LLLL, LLL, LLLLL, LLLL, LLLLL]`, and a
suffix of length `m` prefixes every address by `m` left turns. This resolves
the apparent address-trace variation from the first probe as a suffix-depth
effect. Pinned local Rust and formatting checks passed; no Lean theorem has
yet been added at this point in the experimental sequence. The inner four
contractions were then formalized as `terminalRuntimeCell_positive_expand_lo`,
which audits to `[propext, Quot.sound]` without `sorryAx` or
`Classical.choice`.

The complete positive decrement is now kernel-proved by
`terminalPositiveMacro_step_lo`. For every `k≥0`, `x`, and suffix it maps
the level-`k+1` four-argument core to the level-`k` core, prepending the exact
three-term record, in eight strict-LO steps. The proof composes the outer S
step, the cell subpath, a two-step tower iterator, and one S step on `B x`.
Its audit is `[propext, Quot.sound]`; no `sorryAx` or `Classical.choice`.
Rust still checks all 40 bounded/synthetic cases and the suffix address law,
plus an exact five-step intermediate state; the pinned run passes. The updated
B06 paper built twice in the pinned `.#paper` shell, has two pages, no
overfull/underfull/undefined-reference warnings, and the theorem page was
visually inspected. This proves a positive counter-like macro, not a zero
test or conditional branch. Next formalize the zero-boundary transition and
test whether the accumulated history supports a repeatable branch cycle.

## Starting instructions for Codex

Owner clarification 2026-12-01: replace the previous paused goal with the full universality portfolio. Local Nix/Rust/Lean verification is the primary iteration gate; use existing content-keyed local caches and memory-bounded compilation. Commit durable local test and axiom evidence, push checkpoints, and verify SHA. GitHub Actions is optional supplementary verification, not a routine waiting/polling gate. See AGENTS.md for the scoped policy. Initial Frontier14 PDF delivery is complete and independent review is nonblocking.

Read AGENTS.md, STATE.md, research/RESEARCH_POLICY.md, RESEARCH_PORTFOLIO.md, this ledger and the existing dossier. Follow the current Rust branch, use pinned Nix and Lean, do not overwrite concurrent work. The next session may autonomously execute the approved work packages, resuming A02 calling-convention work, and independently completing P14 review as appropriate. When a package is refuted, obstructed, resource-blocked or genuinely exhausted, write a concise dead-ends/<ID>-<topic>.md note following the portfolio's evidence format, update this ledger and select the highest-value actionable package. Keep exact bounds and distinguish inconclusive search from proof. Continue within the Wolfram-S scope until a credible full solution, owner decision, genuine exhaustion or explicit stop. No new leaf frontier, no external submission, no paid compute. Commit/push and verify remote SHA at each verified milestone. Escalate conceptual problems with a precise question, not a request to approve routine package transitions.

## Owner-review checkpoint — recent complete-solution claims (2026-12-03)

A00's periodic online search found two credible claims of pure-S universality
under a fixed root-restarted finite controller. Forage409 reports Turing
machine compilation, a program-free cyclic-tag simulation, an 82-page
monograph and 202 Lean modules; cstrawberry reports a related September 14,
2026 challenge submission and a 1,239-module verification package. The
official challenge page remains open and does not announce acceptance. Neither
claim has been independently rebuilt or fully audited by Lemora. These are
candidate complete solutions, not verified or accepted results. Per the
breakthrough review rule, the campaign is paused for owner review before any
public solution submission. See STATE.md and A00 for source links, exact scope
and uncertainties.

## B03 relative-context replay result — 2026-12-03

Added `b03_relative_queue_context_replays_old_head` to `A01Selector.lean`.
For `Y = Cell(oldTag, oldTail) step`, any relative context `Y` with a finite
left-associated argument prefix, used as the tag of `Cell(context,newTail)`
and applied to `step`, takes two strict-LO queue-cell contractions to expose
`oldTag step (oldTail step)` before the new-tail arguments. The complete A01
module compiled through pinned Lean 4.33.1; the new theorem audits to
`[propext, Quot.sound]`, with no `sorryAx` or `trustCompiler` in its output.
The Rust example passed exact syntax assertions for all three contexts and
both old tags T0/T1. Focused pinned `rustfmt --check` passed. A crate-wide
format check still encounters existing formatting differences in unrelated
examples. A two-page LaTeX note, `paper/b03-relative-context-replay.tex`, built
in the pinned paper shell without layout warnings.

Conclusion is limited to the direct context-as-next-tag adapter: it replays
the consumed queue head and therefore does not supply an independent CTS
appendant. A structural decoder, another queue representation, other
selector/tag terms, and universality remain open. This adapter is parked; next
run selector/queue synthesis constrained by the actual cell contract. No CI or
Frontier15 was run.

## B04 active-cursor finite-word result — 2026-12-03

Advanced from the bounded B03 direct-appender screen to B04. Lean defines a
nested queue word over `T0/T1` and proves `b03_queue_word_advance_suffix_lo`:
for every finite word, terminal tail and arbitrary carried suffix, strict LO
reaches the terminal tail applied to the fixed step, while preserving the
generated argument list. A zero cell adds two terms; a positive cell adds
five. Later cell outputs precede earlier archive terms. The one-cell and
finite-word theorem audits are both `[propext, Classical.choice, Quot.sound]`
with no `sorryAx`/`trustCompiler`; the full A01 module compiles in pinned Lean.
Rust matches all length-two words: 00/01/10/11 take 12/21/21/30 contractions
and retain 4/7/7/10 suffix terms (final sizes 152/474/594/958 leaves).

This establishes finite deletion by active-cursor advancement, not append,
phase rotation, or CTS production. Next construct one native append action and
prove an append/advance recurrence. See `B04_ACTIVE_CURSOR.md` and
`paper/b04-active-cursor.tex`; the bounded B03 search and its reopen limits are
in `B03_STEP_SYNTHESIS.json` and `dead-ends/B03-small-step-appender.md`.
The B04 note compiled to two pages in the pinned paper shell without layout
warnings.

The immediate append attempt screened all 2,056 pure-S handlers `E` through
nine leaves for terminal tails `E r`. After adding the exact T0/T1 generated
suffix and q, no branch reached the active target cell `S T_i (E r) q` within
64 LO steps or 50,000 leaves. Of 4,112 branch traces, 3,184 stopped at a
head-normal form and 928 reached the step cap; none hit the leaf cap. This
parks only the no-data terminal-handler family. Exact counts and source are in
`B04_END_HANDLER_SCREEN.json` and
`search/examples/b04_end_append_synthesis.rs`. Next add a carried program/tag
argument to the end handler and repeat the one-append test; do not infer a
general append obstruction from this bounded screen.

## Existing method-obstruction references (not new results)

- regular-separators.tex documents a protected recurrence outside the earlier unbounded predecessor-language candidate: incompleteness of that recognizer, not of permanent-protection decision procedures generally.
- FRONTIER14.md documents 24 rejected fixed-macro grammars subsequently repaired by generic pure prefixes, and six construction-cap skips. Keep these as a caution against conflating failed abstractions with negative mathematical results.
- The paper and proof dossier document historical CI runner interruptions and Lean elaboration limits; these are resource/engineering blockers, not counterexamples.
- Waldmann's decidable normalization and non-erasure of variable subtrees restrict ordinary halting and SK-definability routes; not a general disproof of ongoing computational universality.

### B06 follow-on — terminal zero-boundary recurrence probe — 2026-12-04

Committed Lean theorem `terminalZeroMacro_boundary_lo` proves the exact
six-step zero boundary with arbitrary passive suffix; its axiom audit is
`[propext, Quot.sound]`. Companion arity lemmas give `suffix.length+8` for
the zero residual and `suffix.length+4` for the active macro core. These are
syntactic signatures, not a decoder. The targeted pinned Rust probe asserts
exact endpoint equality and follows 128 additional strict-LO steps for one
payload/history instance. It reports stable spine arity 14 after the first
eight steps, 267 to 1,062 leaves, zero exact whole-state repeats, and no
exact positive-macro prefix among levels 0--32 at that payload. This does not
establish divergence or global non-reentry. Next compare distinct payloads
and suffixes, then extract a recurrence from the nested right-argument path
for a possible Lean step theorem. No universality or conditional dispatch
claim follows.

### B06 follow-on — zero-boundary iterator continuation — 2026-12-04

Added `terminalZeroMacro_boundary_positive_iterator_lo` and its composition
`terminalZeroMacro_eight_step_lo`: a kernel-checked two-step LO continuation
of the zero-boundary residual to
`(a tail) ((T_0 a) tail)` with the other active argument and arbitrary suffix
retained. Audit `[propext, Quot.sound]`; pinned local Lean compile passed.
The isolated Rust probe asserts the six-step boundary plus these two steps,
then traces 128 further LO contractions in four payload/suffix cases. For
inert-variable payloads, suffix lengths 0, 1, and 3 give identical leaf-delta
vectors and exact redex-address paths shifted left by the suffix length. A
synthetic `S`-headed payload breaks that profile, so no universal recurrence
is inferred. No case normalized, repeated an exact state, or matched the
tested active-macro prefix levels 0--32 in 128 steps. Next derive the inert
orbit's exact state recurrence and formalize its transition; use the distinct
payload trace as a counterexample to overgeneralization.

### B06 follow-on — finite dispatch observer transfer — 2026-12-04

Formalized a synthesized three-state bottom-up observer with table
`[2,1,1,1,0,0,0,0,0]`. Lean finite case splitting verifies exact zero and
positive states for continuations `S`, `B`, and `F₀..F₈`, positive payload
levels `0..32`, and bare, `F₀`, or `F₁` suffixes. The audit is
`[propext, Classical.choice, Quot.sound]`; no `sorryAx`/`trustCompiler`.
Rust then extended the range to frames `0..64` and payloads `0..128`; all 195
continuation/suffix pairs had zero-positive separation on that sample.
However, on the `F₀` continuation/suffix actual resumed LO traces, the observer
changes state after one contraction (zero `1→2`, positive level 0 `2→1`).
This is not a stable dispatch bit or machine transition. Exact source is in
`B06ArchiveDispatch.lean` and `search/examples/b06_archive_dispatch.rs`;
pinned local Lean and Rust release runs passed. Lean theorems
`b06Dispatch_zero_resume_first_lo` and
`b06Dispatch_positive_resume_first_lo` prove the first selected LO step on
each branch;
`b06Dispatch_resumed_observer_changes` proves the observer flips on both.
All three audit to `[propext]`. Next search for a context-stable readout over
a full macro transition while quantifying arbitrary carried suffixes. No
Frontier15.

### B06 follow-on — stable finite zero-positive readout — 2026-12-04

Exhaustive Rust synthesis over 59,049 three-state observers found 906 tables
whose state is constant and distinct on the zero and positive-level `0..4`
32-step LO traces at fixed continuation/suffix `F0/F0`. The first table is
`[2,0,1,1,0,1,0,0,0]`, S-state 0. It then passed 645 traces: positive levels
`0..128`, five suffix lists (`[]`, `[F0]`, `[F1]`, `[S]`, `[F0,F1]`), both
branches, and 32 LO steps, all at continuation `F0`. Branch states are
constant and different within each suffix, but their labels depend on the
suffix, so no one accepting-state set works uniformly across these callers.
For continuations `S`, `B`, and `F0..F8`, those suffixes, and positive levels
`0..4`, only 25/275 traces remain stably separated, all at `F0`.

Lean formalizes the observer and exact boundary states through level 128 for
the five suffix lists (`[propext, Classical.choice, Quot.sound]`). It proves
the first LO step of both branches for arbitrary finite caller suffixes (core
step audits `[propext]`, lifted audits `[propext, Quot.sound]`) and exact
post-step observer values for the same five suffixes through level 128
(`[propext, Classical.choice, Quot.sound]`). Full 32-step stability is
Rust-only evidence. The B06 paper was updated,
built twice with pinned `.#paper`, and its changed page was rendered and
visually reviewed. Next derive a full-macro invariant quantified over payload
and suffix, then test re-entry into a next dispatcher state. No Frontier15.

### B06 follow-on — concrete 32-contraction seed return — 2026-12-05

Continued the S-seed path beyond the prior 22-step readback. For
`q=B(BS)`, the concrete seed `BAq` exposes an `A,q` continuation spine in
two more contractions. Four two-step recurrence rules then give a total
32-contraction return to the same `C(S,q,Bq,_)` decoder shape, advancing
the active argument from `u=S(Bq)(BAq)` to `nextSeed=S(Bq)u`. The exact
passive suffix history is retained and recorded in
`search/results/b06-32-step-seed-return-2026-12-05.txt`.

Pinned Lean 4.33.1 compilation of the full B06 module succeeded; every new
declaration audits to `[propext, Quot.sound]`, with no `sorryAx` or
`trustCompiler`. The focused pinned Rust run asserted and matched the 24-step
intermediate `A,q` readback and the 32-step final tuple plus full history.
The run's only warnings are existing unused `n` and `frontier_side` in
`search/src/symbolic.rs`. Evidence was local only; no GitHub Actions run was
used or awaited. The updated B06 LaTeX note compiled in the pinned `.#paper`
shell with `-halt-on-error` and no LaTeX errors. Checkpoint
`8f50f0fdc123584780851b69441e9b6af35bd872` is pushed to
`origin/research/frontier14-proof-resume` and confirmed by `git ls-remote`.

### B06 arbitrary initial stack orbit and reset composition — 2026-12-07

The counter-restoring stack orbit was generalized to every positive initial
stack-level list of length `r`: `k` rounds at count `c` cost
`2k^2+(12c+4r+24)k`. The theorem preserves all generated histories and an
arbitrary caller suffix and audits to `[propext, Quot.sound]`.

The archived-level reset `c -> d` now composes with that orbit while retaining
`d`: total cost `6c+6d+4r+26 + 2k^2+(12d+4r+28)k`. Its Lean audit is
`[propext, Quot.sound]`; the fresh pinned B06 check has no errors or forbidden
axioms. Focused Rust endpoint samples `(0,3,2)`, `(2,0,1)`, `(3,2,3)` check
the cost, count, stack depth, and both markers; they are bounded corroboration.
The next target is a transition that changes the archived level itself.
Arbitrary writes, program-label control, recursive-call semantics, and
halting reflection remain open.

### B06 explicit two-phase counter/stack state machine — 2026-12-07 UTC

Generalized the B-phase zero boundary to arbitrary archived level `d`:
`archiveActive_archivedCounter_towerStack_B_zero_boundary_lo_exact` returns
from the zero-tail seed to active count `d`, pushes one tower-three layer,
and costs `2r+15`. Together with the A zero boundary, this exposes the reset
cycle as two state modes with local positive decrements of six contractions,
A-zero transition of `2r+11`, and B-zero transition of `2r+15`.

`ArchiveCounterStackState` and
`archiveCounterStackState_step_lo_exact` encode those four cases. The theorem
`archiveCounterStackState_finite_run_lo_exact` composes any finite number of
mode transitions with exact total cost, complete generated history, and an
arbitrary caller suffix. The step audit is `[propext, Quot.sound]`; finite
runs audit `[propext, Classical.choice, Quot.sound]`. Fresh pinned B06 check
passed with no errors or forbidden axioms.

Focused Rust replay passed 48 decrement cases, eight A-zero boundaries, eight
B-zero boundaries, and 32 full-cycle endpoints for `d=0..3`, `c=0..3`, and
stack shapes `[3]` and `[1,2]`, retaining both markers. This is bounded
corroboration of the parameterized Lean results. The grammar keeps `d` fixed;
changing the archived level, arbitrary program-label control, general
instruction composition, and halting reflection remain open. Next seek a
transition that changes `d` or permits distinct branch destinations in one
state grammar.

### B06 constructive lane — zero-seed indexed orbit and invocation bridge — 2026-12-07

The exact zero-counter A→B and B→next-A macros now compose into an indexed
two-phase orbit. For stack length `r`, their costs are `2r+11` and `2r+15`;
each cycle costs `4r+26`, and `k` cycles from the first A state cost
`2k^2+28k`. Generated history order and arbitrary suffixes are preserved.
`archiveInvoke_zero_seed_residual_normalize_lo_exact` adds the exact eight-step
bridge from the zero invocation seed-call residual to that first A state;
`archiveInvoke_zero_seed_two_phase_orbit_lo` composes it with any indexed run.
Fresh pinned B06 compilation passed; audits are `[propext, Quot.sound]` for the
normalizer and `[propext, Classical.choice, Quot.sound]` for the invocation
composition, with no forbidden axioms or errors.

The focused Rust `--archive-conditional-update-only` replay now independently
asserts full-term equality for the eight-step bridge, including all 15 spine
arguments (generated records, both callback records, and two caller markers).
It passed, as did the 600-step bounded zero A/B endpoint scan (65,134 maximum
leaves, under the 250,000 guard). The scan is corroboration, not the induction
proof. This closes the invocation bridge for the proved zero-seed orbit; it
still does not provide arbitrary program composition, recursive-call
semantics, a program-label/backward-jump mechanism, or halting/output
preservation and reflection. Next pursue a two-register read/write macro or
an explicit finite program-control construction, keeping every claimed
transition suffix-uniform and formalized.

### B06 constructive lane — counter-restoring stack update family — 2026-12-07

Generalized the previous positive (`c=2`) and zero (`c=0`) seed cycles to an
arbitrary restored payload counter `c`. `archiveActive_positive_payload_countdown_lo_exact`
records every decrement with exact history. The A and B phases now cost
`6c+2r+11` and `6c+2r+15`, where `r` is the positive tower-stack length; one
cycle costs `12c+4r+26` and restores counter `c` while adding one tower-three
stack layer. Induction proves the indexed orbit from a one-layer stack at
total cost `2k^2+(12c+28)k`, with all histories and arbitrary suffixes
preserved. Fresh pinned B06 compilation passed. Countdown, phase, and cycle
audits are `[propext, Quot.sound]`; the indexed orbit audits
`[propext, Classical.choice, Quot.sound]`; no errors or forbidden axioms.

Rust's `--archive-conditional-update-only` probe replayed one full cycle for
`c=0,1,2,3`: costs 30, 42, 54, 66, exact active-payload endpoints, and both
caller markers preserved. This is independent bounded endpoint corroboration
for the Lean all-parameter proof. The stack base is still coupled to `c`, so
the result is a paired encoding with a fixed schema rather than two freely
writable registers. Next attempt to decouple that base and compose a
data-dependent backward transition; arbitrary instructions, program labels,
and halting/output preservation and reflection remain open.

### B06 constructive lane — counter reset from archived level — 2026-12-07

Separated initial payload count `c` from the archived level `d` stored in the
seed. The exact A phase counts `c` down and dispatches through a stack rooted
at `archiveSeed d`; the B phase returns payload count `d` while adding a
tower-three stack layer. The composed reset/update theorem costs
`6c+6d+4r+26` for stack length `r`, preserving exact histories and suffixes.
Fresh pinned B06 Lean check passed; both new theorems audit
`[propext, Quot.sound]`, with no errors or forbidden axioms.

Focused Rust replay covered all 16 pairs `(c,d)` in `{0,1,2,3}²` with one
stack layer. The resulting payload count was `d`, the stack had the predicted
new wrapper, costs ranged 30..66, and both caller markers remained once. This
is a limited copy/reset from the archived level, not arbitrary register
writing: the seed base remains tied to `d`. Next compose reset with the
arbitrary-stack orbit and explore a transition that changes the archived
level itself; general instruction composition, program labels, backward
jumps, and halting/output reflection remain open.

### Zero-index payload counter reset lead — 2026-12-06

Fresh pinned Lean and focused Rust verification passed for the constructive
lane changes. Added syntactic disjointness lemmas separating positive
stack-growth mode from payload-counter mode, and both mixed modes from the
zero-index B-power family; their audits are `[propext, Quot.sound]`. The
bounded `--archive-zero-counter-reset-only` probe confirms the proved 11-step
zero-index payload decrement and observes active `frame0` at +22, then active
`B frame0` at +38, retaining its marker. The scan stayed below its leaf cap.
This suggests a route from count one into the indexed B-power increment
family, but the exact 22-step reset has not been proved and the route is not
yet formal. Details and exact command are in
`search/results/b06-zero-counter-reset-2026-12-06.txt`.

### B06 constructive lane — indexed active transition and payload zero handoff — 2026-12-06

In worktree `/home/sguzman/Code/Math/wolfram-s/stellix-constructive`, branch
`agent/constructive`, proved the full indexed strict-LO transition
`archiveActive_zero_BPower_indexed_transition_lo_exact`: every depth `n>=1`
advances `B^n(frame0)` to `B^(n+1)(frame0)` in exactly `8n+10` steps, prepends
the exact `3n+4`-term history block, and preserves arbitrary caller suffix.
The proof uses a three-step active-to-queue bridge, the `8n` countdown, and a
seven-step terminal-seed return. Fresh pinned Lean audit passed with
`[propext, Classical.choice, Quot.sound]`; no `sorryAx`, `Lean.ofReduceBool`,
`trustCompiler`, or errors. Focused Rust replay passed at depths 1..4 under
two suffix variants, matching queue-source offset 3 and active offsets 15,
23, 31, 39 from that source. Evidence:
`search/results/b06-indexed-active-transition-2026-12-06.txt`.

The B-power orbit remains a fixed increment path. As control follow-up,
`archiveActive_positive_payload_decrement_to_zero_handoff_lo` composes the
separate payload counter's decrement from one to zero with its zero-iterator
unfold. `archiveActive_positive_payload_one_zero_branch_reentry_lo` composes
the same decrement with the stored two-frame zero branch and re-enters an
active state at target level `nextLevel+1`, retaining the generated record,
cycle history, decrement history, and caller suffix. Both audit to
`[propext, Classical.choice, Quot.sound]` in the fresh Lean check. This is a
conditional decrement-and-branch macro in the archivePayload convention;
its destination uses the two-frame re-entry encoding rather than another
archivePayload counter. A shared repeatable increment/decrement grammar,
two-register architecture, and universality remain open. Do not infer a
computation model from the macro alone.

### B06 constructive lane — closed mixed-mode finite-run grammar — 2026-12-06

Added `ArchiveMixedControlState` with payload-counter and target-labelled
positive-stack modes. `archiveMixedControlState_next` proves one retained
strict-LO macro successor for every legal state; counters above one decrement,
count one takes the stored zero branch into the stack mode, and each stack
macro adds a positive tower wrapper. `archiveMixedControlState_finite_run`
composes any finite number of macros with exact history order and caller
suffix preservation. Fresh pinned Lean audit passed for both at
`[propext, Classical.choice, Quot.sound]`, no forbidden axioms/errors.

Focused Rust `--archive-mixed-control-only` passed 27 exact six-contraction
positive-decrement cases, three branch re-entries at 21 contractions, and
three subsequent stack-growth steps at 5 contractions, preserving two caller
markers. The mixed grammar has a one-way transition from countdown to stack
growth. No return to payload-counter mode, B-power increment integration,
second writable register, program composition, or halting reflection is
established. Whole-file `rustfmt --check` continues to report historical
format differences; the new probe code itself has no formatting diff.
Evidence is in
`search/results/b06-indexed-active-transition-2026-12-06.txt`.

Scope and novelty boundary: this is a single finite return for the fixed
initial seed `BAq`. The updated seed is `u`; no proof shows that the same
32-step macro applies again, and no unbounded orbit, machine simulation, or
zero/nonzero reader follows. The next step is to analyze the updated-seed
state's spine and history and derive a successor rule or a counterexample to
closure. Frontier14 remains closed; no Frontier15 enumeration.

Literature refresh on 2026-12-05 found no new external work identity beyond
the already recorded Forage409/cstrawberry work. The cstrawberry article now
publicly presents a full all-program selected-path construction under a
fixed root-restarted controller and reports a large Lean verification set.
These are author claims, not an independent replay or challenge acceptance.
The model permits selected contextual contractions and remains distinct from
our B06 strict-leftmost-outermost question; the B04 scope/owner-review status
is unchanged.

### B06 follow-on — updated-seed continuation through step 54 — 2026-12-05

From the 32-step return, the general twelve-step corridor and the exact
`((B S)(B q))a` continuation spine give a decoded state at contraction 46.
Four more generic two-step recurrences give the local eight-step rule
`C(S,S,Bq,a;H) ->LO^8 C(S,q,u b,a(u b); (q b)(u b) :: e :: H)` with
`b=S(Bq)a` and `e=(q a)b`. Their composition reaches step 54 on the concrete
route. Exact suffix formulas and commands are in
`search/results/b06-54-step-continuation-2026-12-05.txt`.

The full pinned Lean B06 module compiles; the archive-spine, 46-step, and
generic eight-step declarations audit `[propext, Quot.sound]`, with no
`sorryAx` or `trustCompiler`. The focused local Rust replay asserts complete
decoded tuples and histories at 44, 46, and 54; `s_seed_forty_six_step=true`
and `s_seed_fifty_four_step=true`. No remote CI was used. This extends a
finite path but proves no repeated macro from step 54 and no machine or
halting observer. Next analyze the step-54 continuation spine and preserve
the full history while deriving a successor rule or counterexample. The
updated B06 paper compiled in the pinned `.#paper` shell with
`-halt-on-error` and no LaTeX errors. Checkpoint
`c2abe64f196f33f8b4c4032547bc1ce57ccb7a19` is pushed to
`origin/research/frontier14-proof-resume` and confirmed by `git ls-remote`.

### B06 follow-on — selector-qualified counter increment — 2026-12-07

Generalized the invocation entry bridge: zero enters A `(0,0,[3])` in 25
contractions and every positive selector `c+1` enters A `(c,c+1,[])` in
five. The common finite-run theorem retains exact generated histories and
caller suffixes. A reset cycle from A `(c,d,L)` returns to A `(d,d,3::L)`
after `c+d+2` macro transitions, so the positive selector branch proves one
controller-qualified `c -> c+1` cycle. The LO cost is left in the exact
recursive run-cost form; no closed cost polynomial is claimed.

Fresh pinned B06 Lean verification passed, with the new declaration audits
recorded in `coordination/lanes/constructive.md`. The focused Rust invocation
entry replay passed at zero and positive selectors 1–4, with two caller
markers retained. This does not make the saved level writable or prove
arbitrary repeated increments, general instruction composition, recursive
calls, or halting reflection. Next seek a reusable selector/controller
bridge or formalize a stronger obstruction.

### B06 follow-on — closed selector increment cost — 2026-12-07

Proved additive state-run costs, countdown cost `6c`, and exact reset-cycle
cost `6c+6d+4r+26` for stack length `r`. The positive selector theorem now
has a closed exact path corollary: selector `c+1` reaches A
`(c+1,c+1,[3])` in `12c+37` contractions, retaining the complete generated
history, callback, and arbitrary caller suffix. Fresh pinned Lean verification
passed; new cost declarations audit `[propext, Quot.sound]`, and the closed
selector path audits `[propext, Classical.choice, Quot.sound]`.

The focused Rust replay ran the full invocation plus cycle for selectors
1–4. Costs 37, 49, 61, and 73 matched their predicted endpoints, with both
caller markers retained. The zero invocation entry remains 25. The result is
one controller-qualified update; the saved level remains fixed, so later
cycles keep the count unchanged while growing the stack. Next test for a
controller that initializes a new reset level from the prior endpoint, or
develop a distinct encoding.

A bounded follow-up started at the selector-1 endpoint A `(1,1,[3])` and
searched 600 further contractions for the next-selector encoding A
`(1,2,[])`. No match; the trace reached 65,196 leaves below the 250,000
guard and retained its marker. This is bounded negative evidence only, not a
no-return result. Next seek an intermediate controller representation or a
syntax-level obstruction.

Formalized joint seed decoding: a concrete tower stack over an archived seed
uniquely determines both its stack list and reset level. The active
counter/stack term inherits that joint injectivity for fixed phase and working
counter, and every explicit finite machine endpoint retains this unique
parse. In particular, A `(1,1,[3])` is not syntactically the next selector's
entry A `(1,2,[])`. Fresh B06 Lean verification passed; the new theorems audit
`[propext, Classical.choice, Quot.sound]`. This sharpens the obstruction
inside the macro grammar but says nothing global about other intermediate LO
representations. Continue searching for a controller outside this grammar or
prove a stronger invocation-bridge obstruction.

Strengthened the state parser to decode the full tuple: phase, working count,
stack, and saved reset level. The A/B seed constructors are distinct by
odd/even leaf count. A finite-run endpoint cannot be reinterpreted as another
state, and its reset remains the initialized one. The bounded post-increment
scan was expanded to 120 state candidates across reset levels 0,2,3,4, counts
0–4, both phases, and stack shapes `[]`, `[3]`, `[1,2]`; none matched within
600 steps (65,196 leaves, marker retained). This is still bounded evidence
outside macro endpoints, not a global no-return proof. Continue searching for
a controller outside the current state grammar.

### B06 follow-on — target-1 stack-preserving branch — 2026-12-07

The targeted seed-stack Rust screen was formalized for its matching-frame
case. `archiveTowerStack_frame_activate_suffix_lo_exact` exposes any positive
stack over its archived frame and activates it in `2r+1` contractions.
`archiveActive_towerZeroIteratorTail_reentry_lo_exact` closes the generated
level-two tail in four. Composed with count-one decrement and zero unfold,
`archiveActive_counter_one_towerStack_reentry_lo_exact` takes a count-one
payload with seed `archiveTowerStack levels (archiveFrame 2)` back to the same
active stack in exactly `18+2r` steps, preserving all generated history and
the caller suffix. Fresh B06 Lean verification passed; each new path theorem
audits `[propext, Quot.sound]`.

The focused offline Rust replay passed its 32 target/tail cases, with the new
exact endpoint and cost assertions for all eight target-1 tails. Maximum term
size was 1,952 leaves; neither cap was reached and the marker remained.
Targets 0, 2, and 3 still have only bounded observed endpoints. This extends
the one-way mixed-control phase selector to a branch that preserves an
existing stack; it supplies no route back from stack growth to counters or a
programmable instruction set. Next search for an intermediate controller
that can return while preserving separately writable state.

### B06 follow-on — zero-layer branch screen — 2026-12-07

Expanded the focused Rust screen to 56 cases and 156 stack candidates over
levels 0..4 (length at most three), with 800 contractions and 250,000 leaves
as caps. For target 1, all six added zero-containing tails reached the
unchanged stack; the observed first-hit delay was `20+2j`, where `j` is the
first zero position. The eight positive target-1 cases continued to match
`18+2*length`. This first-zero rule is not yet Lean-proved.

The other three targets had no parsed active stack endpoint for their 18
selected zero-containing tails by step 800. Every case remained reducible,
retained the marker, and stayed under the cap (maximum 85,293 leaves). This is
bounded negative evidence only. Next prove or refute the target-1 first-zero
formula for an arbitrary suffix, then look for later re-entry in the other
target traces.

### B06 follow-on — formal first-zero stack branch — 2026-12-07

Proved `archiveActive_zeroTowerStack_tail_reentry_lo_exact` for an arbitrary
caller suffix, then composed it with positive-prefix peeling, the count-one
decrement, and zero-payload unfold. The resulting theorem
`archiveActive_counter_one_towerStack_firstZero_reentry_lo_exact` handles any
positive prefix before the first zero and any arbitrary remainder after it.
It returns to the identical target-1 active stack in exactly
`20+2*positivePrefix.length` contractions while preserving complete history
and caller suffix. Fresh pinned B06 verification passed; both new theorems
audit `[propext, Quot.sound]`, with no forbidden axioms or errors.

Added `--archive-counter-stack-first-zero-only` and replayed all 156 tower
stacks over levels 0..4 with length at most three. Every exact endpoint and
cost assertion passed, including positive-only costs `18+2*length` and
zero-containing costs `20+2*firstZeroIndex`; the two caller arguments remained
in place. Maximum endpoint size was 1,947 leaves. The other targets' zero-layer
cases remain bounded misses from the earlier 800-step screen. Next inspect
those target-specific residuals for another active controller representation.

### B06 follow-on — delayed other-target zero-layer screen — 2026-12-07

The extended Rust screen checked five zero-containing tails at targets 0, 2,
and 3 against active stack candidates over levels 0..4 and length at most
three. It found no parsed active stack endpoint in 15 cases through 2,000
contractions. Fourteen reached the step cap; target 3 with tail `[0,3]` hit
the 250,000-leaf guard at step 1,958 (250,008 leaves). All branches retained
the marker. This is bounded negative evidence, not a no-return result. Next
seek a principled alternative intermediate-state grammar or controller path.

### B06 follow-on — positive-count first-zero re-entry — 2026-12-07

Generalized the target-1 first-zero stack branch from payload count one to
every positive count. `archiveActive_counter_towerStack_firstZero_reentry_lo_exact`
proves exact cost `6*k + 20 + 2*j` for payload count `k+1` and first zero at
stack index `j`, returning to the identical active stack while retaining all
generated history and any caller suffix. A fresh pinned B06 module check
passed; the declaration audits `[propext, Quot.sound]`, with no forbidden
axioms or errors.

The focused Rust replay covered every zero-containing stack over levels 0..4
of length at most three at counts 1..5: 355 cases passed exact endpoint,
cost, and caller-marker checks, with maximum endpoint size 3,421 leaves. This
is bounded corroboration. The counter is consumed before stack re-entry, so
the result is not a reusable update or a return-to-counter bridge. Continue
the search for a controller that preserves separately writable state.

### B06 follow-on — positive foreign-frame stack branch — 2026-12-08

Generalized the four-step zero-tail relay to any archived seed and active
label, then proved positive dispatch through a tower stack over a foreign
frame. `archiveActive_counter_one_foreignTowerStack_branch_lo_exact` composes
these with the count-one decrement and zero unfold: for every target and
positive stack, it reaches active target `target+1` with a level-three
wrapper prepended in exactly `21+4*r` contractions, preserving generated
history and caller suffix. Fresh B06 verification passed; each new declaration
audits `[propext, Quot.sound]` with no forbidden axioms.

The pinned Rust probe checked 32 exact cases over targets 0..3 and eight
positive tails, including target 1's later growth endpoint after its earlier
same-stack return. Costs, endpoints, and markers matched; maximum endpoint
size was 1,952 leaves. This proves cross-target entry to the positive
stack-growth mode, still without a return to counter mode or an independent
writable register.

### B06 follow-on — arbitrary-count foreign-frame branch — 2026-12-08

Composed the exact six-step payload decrement with the cross-target positive
stack branch. `archiveActive_foreignTowerStack_countdown_branch_lo_exact`
proves that any positive payload count `k+1` drains and then enters the
level-three stack-growth state at any target, with exact cost
`6*k+21+4*r`. Generated history and caller suffix are retained. Fresh B06
Lean verification passed; the theorem audits `[propext, Quot.sound]` with no
forbidden axioms.

The pinned Rust probe passed 160 cases (counts 1..5, targets 0..3, eight
positive tails), including exact costs and endpoints, with maximum size 3,584
leaves and the marker retained. This remains a one-way transition; no
separate writable register, return to counter mode, or backward control edge
has been established.

### B06 follow-on — cross-target stack-to-counter bridge screen — 2026-12-08

The focused Rust probe searched from the proved target-labelled stack-growth
endpoints for active payload-counter states at the same target label. Across
16 traces (targets 0..3 and tails `[]`, `[1]`, `[2]`, `[1,2]`), it tested 96
candidate states per trace: counts/resets 0..3, stack shapes `[]`, `[3]`,
`[1,2]`, and both A/B phase seeds, for 600 LO contractions. No hit occurred;
all markers remained, no leaf cap was reached, and maximum size was 122,432
leaves. This only records bounded absence in that candidate grammar. Next
derive a broader intermediate-state grammar from residual structure rather
than simply increasing the horizon.

A follow-up expanded each bridge scan to include fixed active-index-2 A/B
counter states as well as target-matched states. It tested 192 candidates per
trace for targets 0, 2, and 3, and 96 for target 1 (same label). The 16 traces
again found no hit through 600 contractions, stayed below the 250,000-leaf
guard (maximum 122,432), and retained their marker. This remains bounded
negative evidence. Continue from residual syntax or controller invariants,
not from a larger horizon alone.

### B06 follow-on — source-level-parametric foreign-frame branch — 2026-12-08

Proved `archiveActive_counter_one_foreignTowerStack_branch_atLevel_lo_exact`
for a unit payload at any source active level and any independently selected
target. The source level determines the pushed tower layer; the target
determines the destination active label. The exact branch cost is `21+4*r`
for stack length `r`, with complete history and arbitrary caller suffix
preserved. Induction over positive payload counts gives
`archiveActive_foreignTowerStack_branch_atLevel_lo_exact` with cost
`6*k+21+4*r` from count `k+1`. Both declarations audit to
`[propext, Quot.sound]` in the fresh pinned B06 check.

The focused pinned offline Rust replay passed 640 cases over counts 1..5,
source levels 0..3, targets 0..3, and eight positive tails, checking exact
endpoints, costs, and suffix retention; maximum endpoint size was 3,976
leaves. This strengthens the selected branch/update macro but consumes the
count and does not establish counter re-entry, repeatable calls, or program
composition. Next derive a structurally motivated residual-state grammar for
the branch family rather than expanding search bounds without an invariant.

### B06 follow-on — arbitrary-frame zero-sentinel re-entry — 2026-12-08

Generalized the zero-tower tail re-entry to any source frame level and proved
count-one and arbitrary-positive-count first-zero stack re-entry for any
target frame stored in the stack. If the first zero layer is at index `j`, a
count `k+1` returns to the source active index with the identical stack in
`6*k+20+2*j` contractions. The fresh B06 check reports
`[propext, Quot.sound]` for all new theorems, with no errors or forbidden
axioms.

The focused offline Rust replay passed 5,680 cases across source levels 0..3,
target parameters 0..3 (frame labels 1..4), counts 1..5, and all
zero-containing stacks of length at most three over levels 0..4. Exact
endpoints, costs, and suffix retention passed;
maximum endpoint size was 4,157 leaves. Paired with the positive-stack branch,
this gives a one-way conditional stack operation: positive stacks push a
source-derived layer and route to the stored target; a zero layer preserves
the stack and re-enters the source. The count is consumed on both routes.
Next package the cases under one explicit selector theorem and seek a return
that preserves separately writable program state; this does not yet establish
repeatable calls or program composition.

### B06 follow-on — exhaustive stack-shape selector — 2026-12-08

Defined `archiveTowerStackBranchCases` and proved its completeness for every
finite list. The single theorem `archiveActive_counter_towerStack_branch_selector_lo_exact`
packages the all-positive growth branch and first-zero re-entry branch as the
two outcomes. Costs are `6*k+21+4*r` and `6*k+20+2*j`; both preserve generated
history and caller suffix. The new declarations audit to
`[propext, Quot.sound]` in the fresh pinned B06 check, with no errors or
forbidden axioms.

The explicit stack selector is now closed, but both branches consume the
counter and neither establishes a return to the counter grammar. Continue by
deriving a return that preserves the archived target, then test repeated
instruction composition and control-flow closure.

The unified pinned offline Rust mode `--archive-counter-stack-selector-only`
mirrored the classifier and passed 12,480 cases (6,800 positive-stack growth,
5,680 first-zero re-entry) over counts 1..5, source levels 0..3, target
parameters 0..3, and every level-list of length at most three over 0..4.
Exact costs, endpoints, and caller-marker retention passed; maximum endpoint
size was 5,139 leaves. This finite replay corroborates the exhaustive Lean
schema but does not add an unbounded computational claim.

The bounded follow-on probe began at 112 exact first-zero endpoints and found
the first target-active state at offset `15+4*j+2*|rest|` in every trace.
Scanning up to 512 additional strict-LO steps found no same-stack or 256-per-
target A/B counter-candidate hits; all 112 reached the horizon, none hit the
leaf cap, and the caller marker remained (maximum size 51,487 leaves). The
bounded misses are not a no-return result.

The refined replay identified the first target-active payload as
`B (archiveTowerStack rest frame)`, where `rest` follows the first zero and
`frame` stores the target. This exact payload assertion passed all 112 cases.
Across depths through 8 it recorded 868 target-active B-iterate states and
verified 756 consecutive increments with gap
`8*(depth+index)+10+2*rest.length`, where `index=target+1`. The 756
increments each prepended a history block of length
`3*(depth+index)+4+rest.length`, and the prior history remained an exact
suffix. Tested remainders were `[]`, `[1]`, and `[2]`; each trace had a
512-step cap, 250,000-leaf guard, and retained marker. This is a promising
target-labelled counter-shaped lead, not a Lean proof or an unbounded result.
Next prove the transition and exact history list, then test whether its zero
boundary preserves enough state for a second update.

### B06 follow-on — target-indexed stack increment refinement — 2026-12-08

Re-ran the updated pinned offline replay after expanding the zero-containing
tail family to 14 tails. Across source levels 0..3, targets 0..3, and those
tails (224 traces), every first target-active state matched
`B (archiveTowerStack active_rest (archiveFrame (target+1)))`, where
`active_rest` is the suffix after the last zero of the remainder following
the first zero of the original stack. The entry delay was
`15+4*j+sum(rest weights)`, with weight 7 for each zero and 2 for each
positive level. This separates the discarded zero-delimited segments in
these traces.

Within the 512-step post-entry scan, the target-active B-stack grammar had
1,736 hits and 1,512 consecutive increments through depth 8. For target
index `i=target+1`, prior depth `d`, and `L=active_rest.length`, each observed
increment cost `8*(d+i)+10+2*L`, increased retained-history length by
`3*d+3*i+4+L`, and kept the complete prior history as a suffix. All 224
traces hit the horizon; no leaf guard fired; maximum state size was 51,620
leaves and each marker remained unique. Command:
`nix develop --offline .#search -c cargo run --release --locked --manifest-path
problems/wolfram-s-combinator/search/Cargo.toml --example b06_archive_dispatch
-- --archive-counter-stack-selector-follow-on-only` (exit 0).

The fresh pinned `bash scripts/check-lean.sh A01Selector B06ArchiveDispatch`
also exited 0. The inherited `archiveActive_zero_BPower_indexed_transition_lo_exact`
audits `[propext, Classical.choice, Quot.sound]`; no forbidden axioms or
errors were found. No Lean declaration was added for this target-indexed
family. The local queue bridge is specialized to `archiveFrame 0`, and the
bounded replay has not yielded the generalized history terms. See
`search/results/b06-target-indexed-stack-increment-2026-12-08.txt`; next prove
the target-index-one, empty-stack transition and its exact history. This is
finite evidence, not a reusable update or an unbounded transition theorem.

A focused attempt to generalize the exact history terms for the case `i=1`,
depth `d=1`, and empty positive suffix matched entries 0 through 6, then
failed at entry 7. The candidate used seed `T_(i+1) current`, generated terms
with `T_i current`, and extended the index-zero relay range by `i`. The exact
LO trace has entry 7 `T_1 x (T_0 x seed)`; the candidate has
`T_1 x ((B x) (B x) seed)`. The Rust replay records this bounded mismatch
without failing the broader probe. The target-indexed history therefore needs
a distinct terminal-record schema; a simple relay-range extension is false.

A second bounded structural screen compared every contiguous triple in the
10-entry example block against `terminalRuntimeRecord` for indices 1..4, with
each parameter drawn from the target frame, current/next B state, indexed
seed, and `B current`. It found no match. This only rejects those direct
substitutions; the run still passed all 224 transition assertions, with the
same 1,512 consecutive transitions and resource bounds. Next derive the
three extra records from the exact local LO residual and identify their
actual arguments before invoking or extending the existing terminal macro.

B06 mixed callback to growth composition (2026-12-10)
-----------------------------------------------------

`archiveMixedStack_callback_lo_exact` proves the recursive suffix-preserving
callback for arbitrary finite zero/positive level lists, with cost seven per
zero, two per positive level, and one terminal activation. Its output is `B`
applied to the trailing positive suffix after the last zero (or the original
list when there is no zero). The new
`archiveActive_counter_one_mixedStack_to_BPower_two_lo_exact` composes count-
one entry, first-zero handoff, and indexed B-growth for an external zero
sentinel followed by any finite mixed tail. It reaches B-depth two over that
suffix at cost `60 + 8*target + callback_cost + 2*base_levels.length`,
preserving entry, callback, queue, growth histories and caller suffix.

Fresh pinned B06 Lean check passed; callback/handoff audits are
`[propext, Quot.sound]`, composite audit is
`[propext, Classical.choice, Quot.sound]`; no errors or forbidden axioms.
The focused Rust mode passed all 86 mixed lists of lengths 1–4 over
`{0,1,2}`, with 688 B-stack hits, 602 indexed transitions, no leaf caps, and
55,749 maximum leaves. These Rust results are bounded corroboration. The
composition still ends in B-growth; no return to payload-counter mode or
reusable controllable update is proved. Cross-lane review of negative commit
`0dbffdc` and request C-Q001 are in
`coordination/exchange/constructive.md`.

Composed the count-one mixed-stack entry through the full finite indexed
B-growth orbit in `archiveActive_counter_one_mixedStack_BPower_run_lo_exact`.
For any additional `rounds`, the endpoint is B-depth `rounds+2` over the
positive suffix after the last zero; the exact cost is the depth-two mixed
entry cost plus `4*rounds^2 + (8 + 8*(target+1) + 14 + 2*base_levels.length)*rounds`.
The pinned B06 Lean check passed, with audit
`[propext, Classical.choice, Quot.sound]` and no errors or forbidden axioms.
This is a parameterized finite orbit, not a counter return or controllable
update.

Finite stack-tail orbit and boundary audit (2026-12-09): added
`archiveActive_positive_BPower_stack_orbit_lo_exact`, composing any finite
number of exact increments at cost
`4*r^2 + (8*m+8*i+14+2*levels.length)*r`, with all history and suffixes
retained. Added `archiveActive_positive_BPower_stack_ne_archivePayload`, a
spine-arity proof that the B-power endpoint (arity 2) cannot be a payload-
counter endpoint (arity 4); this excludes direct composition at orbit
boundaries only. Fresh pinned bootstrap passed (114 Rust tests, 12 ignored),
and focused B06 Lean compilation/audit passed without forbidden axioms or
errors. The offline 224-case selector replay checked 1,512 transitions and
found no counter bridge within the 512-step horizon. Continue by deriving a
conversion path or a genuinely shared update encoding; bounded misses are
not a global obstruction.

First-zero selector-to-growth handoff trace (2026-12-09): extended the
focused Rust diagnostic to print offsets 1..41 and a full state snapshot at
offset 15. The offline indexed-history mode exited 0 with 25/25 cases. In
the smallest case, the exact first-zero re-entry state
`archiveActive 1 (archiveTowerStack [0] (archiveFrame 1))` reaches the
depth-one target-active B-power state in 15 strict-LO steps, all on the left
spine, then reaches depth two by offset 41. This gives a concrete candidate
handoff into the proved increment orbit, but its 15-step history-preserving
Lean theorem is open. The hybrid history matches the subsequent depth-one-to-two
increment; the standalone indexed block still has an eighth-entry mismatch. Next formalize the smallest
handoff and then generalize over target and the post-zero stack tail. This is
not yet a counter return/update proof.

Positive stack-tail increment refinement (2026-12-08):
`archiveActive_positive_BPower_stack_transition_lo_exact` generalizes the
positive-index B-depth increment across a preserved tower-stack tail and
caller suffix. Its exact cost is `8*n + 8*i + 10 + 2*levels.length`, with
history length `3*n + 3*i + 4 + levels.length`. The fresh focused B06 Lean
check passed; the theorem audits to `[propext, Classical.choice, Quot.sound]`
with no forbidden axioms or errors. The active stack is preserved; a
decrement or return to counter mode remains unproved. The 224-trace replay
exited 0 with 1,512 stack transitions and 224 target hits, but no counter
bridge hits. Its observed cost gap was
`8*(depth+target+1)+10+2*active_rest.length`; the history delta was
`3*depth+3*target+7+active_rest.length`.

Resumed B06 verification and local residual refinement (2026-12-08): fresh
pinned `bash scripts/check-lean.sh A01Selector B06ArchiveDispatch` exited 0;
the new terminal-layer/countdown declarations audit to
`[propext, Classical.choice, Quot.sound]`, with no forbidden axioms or errors.
The offline indexed-history replay again passed all 25 `(i,d)=1..5` cases.
Enriched labels show the exact level-one terminal triple already assembled
in the history suffix at offset 23 and retained at offsets 31 and 39 of the
smallest transition. This narrows the open task to a contextual prelude and
the ordinary residual; it does not yet establish the positive-index LO
transition. See the constructive lane checkpoint and B06 dossier for details.

### B06 follow-on — positive-index B-power transition — 2026-12-08

The open residual was factored into an eight-step indexed terminal prelude,
the existing `8*i` terminal countdown, an indexed-seed queue dispatcher, an
arbitrary-base indexed cell countdown, and a seven-step indexed terminal
re-entry. The Lean theorem
`archiveActive_positive_BPower_indexed_transition_lo_exact` proves, for every
positive index `i` and depth `n>=1`, the transition from
`archiveActive i (B^n (archiveFrame i))` to the next depth with exact cost
`8*(n+i)+10`, the full candidate history block of length `3*n+3*i+4`, and an
arbitrary caller suffix preserved. Fresh pinned B06 verification exited 0;
the theorem audits to `[propext, Classical.choice, Quot.sound]` without
forbidden axioms. The Rust indexed-history replay passed all 25 cases for
indices and depths 1..5. This closes the indexed increment recurrence, not a
controllable update: decrement or return to counter mode remains unproved.

### B06 follow-on — indexed seed mismatch with queue dispatcher — 2026-12-08

The exact positive-iterator exposure is now a reusable Lean lemma with an
arbitrary caller suffix. A direct attempt to generalize the six-step
`archiveQueue_cell_dispatch_prefix_lo_exact` to an arbitrary iterator seed
does not follow: its second continuation must start at `tower 1 x cell`, which
requires the seed to be exactly `tower 1 x`. The positive indexed transition
uses `tower (i+1) payload`; Lean theorem
`archiveActive_positive_indexed_seed_ne_tower_one_seed` proves this differs
for every positive `i` by the existing tower leaf-count invariant. This is a
formal exclusion of direct parameter substitution, not an obstruction to a
different composed macro. Fresh targeted Lean check passed; the new theorem
audits `[propext, Quot.sound]` with no forbidden axioms or errors.

The bounded Rust history screen again passed 25 cases for indices/depths
1..5. At `i=d=1`, the trace still splits into two iterator-exposure
contractions, three eight-step relay-shaped portions, and two final frame
activation contractions. No general active transition or controllable update
is proved. Next derive an indexed-seed prelude matching the actual terminal
records, then seek induction over index and depth.

### B06 follow-on — terminal macro state screen — 2026-12-08

Extended the indexed-history Rust probe to compare each of the 25 local states
in the `i=d=1` transition corridor against `terminal_positive_macro_state`.
The finite screen tried remaining terminal layers 0..4 and both macro
parameters independently selected from the frame, current/next B-depth,
indexed seed, and `B current`; it checked 3,125 exact state instantiations
and found zero matches. The same run exited 0 and retained all 25/25
indexed-history endpoint, block, suffix, and cost matches. This is a bounded
negative result for direct substitutions only; it does not rule out a
reparameterized terminal macro or a composed prelude. Next derive the state
and exact three-record production from the concrete residual rather than
extending this parameter screen.

Added `archiveTerminalSeedCell_positive_expand_lo_exact`, which generalizes
the inner four-contraction terminal-cell expansion to an arbitrary seed `s`:
`tower (k+1) (B x) s` reaches
`s (tower k (B x) s) (x s (tower k (B x) s))` with any caller suffix intact.
Fresh targeted Lean verification exited 0; the theorem audits
`[propext, Quot.sound]`, with no forbidden axioms or errors. This supplies a
seed-parametric subpath for deriving the indexed terminal records, but does
not yet connect it to the active-state transition.

Composed the generic expansion into
`archiveIndexedBPowerTerminalEntry_layer_lo_exact`: one positive terminal
level emits exactly `archiveIndexedBPowerTerminalEntry` in eight LO steps.
`archiveIndexedBPowerTerminalCountdown_lo_exact` proves the complete
terminal-entry suffix for levels `i..1`, in exact LO order and cost `8*i`.
Fresh targeted Lean verification passed; both declarations audit to
`[propext, Classical.choice, Quot.sound]` with no forbidden axioms or errors.

Expanded the Rust diagnostic to search all subterms in the 25 local states
for the expected terminal-cell source. It checked 1,200 exact combinations
of levels 1..4, candidate current values (frame/current/next), and seeds
(indexed seed/current/next/`tower 2 a`). The only match was at offset 41,
where it is the next active endpoint itself. Thus the Lean countdown is a
proved macro matching the candidate history schema, but it does not compose
directly as a subterm in the tested transition corridor. Next derive the
contextual prelude that produces those records in the actual LO path.

The selected index-one transition was traced from its depth-one active state
at offset 15 through the depth-two active state at offset 41. All 26 strict-LO
redex addresses lie on the left spine; their lengths are
`18,17,18,17,19,18,19,18,21,21,20,21,20,22,21,22,21,24,23,24,23,25,24,25,24,27`.
The first two contractions are the existing positive-active-iterator
exposure; the last applies stored frame 1 to `B x` and yields the next active
depth. The updated Rust mode logs each address and redex and still passes the
224-trace replay. No exact Lean path has yet been constructed. Next factor
the middle 23 contractions through reusable exact suffix macros.

A second bounded structural screen compared every contiguous triple in the
10-entry example block against `terminalRuntimeRecord` for indices 1..4, with
each parameter drawn from the target frame, current/next B state, indexed
seed, and `B current`. It found no match. This only rejects those direct
substitutions; the run still passed all 224 transition assertions, with the
same 1,512 consecutive transitions and resource bounds. Next derive the
three extra records from the exact local LO residual and identify their
actual arguments before invoking or extending the existing terminal macro.
