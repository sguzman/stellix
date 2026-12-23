# Constructive lane

# Constructive lane — C-B06-01

## Session verification refresh — 2026-12-07

- Resumed at pushed baseline `43942a3bac7e1ad4665a7cb1430a578b910ff94b` on
  `agent/constructive`, using the existing worktree. Cached `origin/main` is
  `41df0a90b789d6eb1b849192a47f3ebc37f9c6ce`; no fetch or worktree creation.
- `bash scripts/agent-bootstrap.sh constructive` passed. Mathlib smoke audit:
  `[propext]`; Rust library smoke: 114 passed, 0 failed, 12 ignored. Receipt:
  `.stellix/bootstrap/constructive.receipt` (ignored/local). This is not a
  replay of all inherited proofs.
- Fresh `bash scripts/check-lean.sh A01Selector B06ArchiveDispatch` passed
  before the current phase-state additions; the subsequent targeted B06 check
  also passed and its new theorem audits are recorded below.

## Initial baseline — 2026-12-06

- Worktree: `/home/sguzman/Code/Math/wolfram-s/stellix-constructive`
- Branch: `agent/constructive`; starting commit and cached `origin/main`:
  `8afe2b73e8777bc67ab1fc1080b0139d8b639944`.
- Origin: `https://github.com/sguzman/stellix` (fetch/push). No network
  refresh was attempted; the checkout is at its cached `origin/main`.
- Migration receipt is present and records source commit
  `c2c1347a4e48f2b2ec927b996bb862bfc9762360` and verified research tree
  `b7b99384fb1f586b6c623eb526b2bbd6134540d1` (318 files).
- Pinned environment strings: Lean `leanprover/lean4:v4.33.1`; flake
  nixpkgs revision `0dc498bfe49baeb18b0f9891e800b53bb2603193`.
- Reused cache link: `/home/sguzman/Code/Math/lemora/.workspace`, containing
  `formal-conjectures` and `elan`. `scripts/start-agent.sh constructive`
  linked it successfully without network use.
- Bootstrap attempted: `bash scripts/agent-bootstrap.sh constructive`.
  **Blocked before Lean smoke:** `flock: cannot open lock file
  /home/sguzman/Code/Math/lemora/.workspace/.stellix-lean.lock: Read-only file
  system`. The shared cache is outside the writable workspace, so its required
  serialization lock cannot be created here.
- Rust smoke attempted offline:
  `nix develop --offline .#search -c cargo test --locked --release --lib
  --manifest-path problems/wolfram-s-combinator/search/Cargo.toml`.
  **Blocked:** Nix could not connect to `/nix/var/nix/daemon-socket/socket`.
- Required module audit attempted:
  `bash scripts/check-lean.sh A01Selector B06ArchiveDispatch`.
  **Blocked at the same shared-cache lock**, before compilation or axiom output.
- Gate status: pinned local smoke checks and fresh Lean axiom audit are
  unverified. No mathematical work started pending those checks.
- Assigned scope remains C-B06-01: prove the indexed strict-LO transition
  `archiveActive 0 (B^n (archiveFrame 0))` to the next depth for `n >= 2`,
  with exact `8n+10` contraction count and `3n+4` history increment, or find
  an exact counterexample. Then test controllable state update, not just
  stack growth. The inherited formulas are candidates, not a new result.

## Resumed verification and research — 2026-12-06

- Resumed the existing worktree; no new worktree created. Bootstrap retried
  with approved host execution because the shared cache lock is outside the
  writable sandbox. `bash scripts/agent-bootstrap.sh constructive` passed:
  Mathlib smoke succeeded and Rust library tests reported 114 passed, 0
  failed, 12 ignored. The smoke theorem reports `[propext]` only; Rust retains
  the existing `unused n` warning.
- Fresh `bash scripts/check-lean.sh A01Selector B06ArchiveDispatch` completed
  with exit 0 under the pinned Lean 4.33.1 shell. The targeted prior module
  proofs compiled; inspected B06 declarations use the documented
  `[propext, Quot.sound]` dependencies, with no `sorryAx`,
  `Lean.ofReduceBool`, or `trustCompiler` reported. Full output is in the
  ignored worktree log `.stellix/lean/B06ArchiveDispatch.log`.
- Fetched `origin/main` and fast-forwarded this lane from `8afe2b7` to
  `41df0a9`; the remote update only added the local-first verification policy.
- Extended `b06_archive_dispatch.rs`'s focused zero-frame probe from 600 to
  700 contractions and raised its exact checkpoint scan from depth 11 to 12.
  Pinned command:
  `nix develop .#search -c cargo run --release --locked --manifest-path problems/wolfram-s-combinator/search/Cargo.toml --example b06_archive_dispatch -- --archive-zero-frame-self-only`
- Exact assertions passed at depth 12: `B^12(frame0)` was recognized at
  step 654 with 249 trailing history entries. The transitions 2→12 all
  retained the complete prior suffix and emitted the candidate block
  `archiveBPowerHistoryBlock n` of length `3n+4`; step counts match
  `4n^2+6n+6` through this point. The run continued to step 700 with 42,940
  leaves, no leaf guard, all redex addresses on the left spine, and the
  marker retained once. This is bounded corroboration only; the indexed Lean
  transition remains unproved.
- New evidence dossier: `problems/wolfram-s-combinator/search/results/b06-nested-bpower-depth12-2026-12-06.txt`.
- Next: prove the strict-LO indexed transition and exact `P_n` history update
  for arbitrary `n>=2` (or find a counterexample); then test whether any
  decoded state in the family admits a controllable update. Do not promote
  the bounded formulas to an infinite-orbit or computation claim.

## Queue-cycle transfer lead — 2026-12-06

- Proved in `B06ArchiveDispatch.lean` that
  `archiveBPowerHistoryBlock (m+1) = archiveQueueTowerPairCycleBlock 0 m`.
  A second corollary specializes the existing queue-cycle proof to the same
  exact cost `8m+18 = 8(m+1)+10` and emits that candidate block with arbitrary
  caller history.
- Fresh `bash scripts/check-lean.sh A01Selector B06ArchiveDispatch` exited 0.
  The new identity and corollary audit to
  `[propext, Classical.choice, Quot.sound]`; the log has no `sorryAx`,
  `Lean.ofReduceBool`, or `trustCompiler`.
- This is not the requested active transition: the queue theorem begins and
  ends in `S S` queue dispatch configurations. No LO bridge has yet been
  proved from those states to the active archive family. The next step is to
  derive such a bridge from the exact active-state residual or isolate the
  first mismatch with a counterexample.
- Details and explicit term correspondence are in the final section of
  `problems/wolfram-s-combinator/B06_ARCHIVE_DISPATCH.md`.

## Indexed active transition and control follow-up — 2026-12-06

- Resolved the queue-to-active gap using shared sublemmas rather than treating
  the queue cycle's endpoints as active states. Three LO steps enter the
  queue dispatcher; the arbitrary-base countdown takes `8n` steps for depth
  `n=m+1`; the terminal-seed return takes 7. The indexed theorem
  `archiveActive_zero_BPower_indexed_transition_lo_exact` proves
  `archiveActive 0 (B^n frame0) -> archiveActive 0 (B^(n+1) frame0)` for every
  `n>=1`, exact cost `8n+10`, prepending `archiveBPowerHistoryBlock n` of
  length `3n+4` and preserving every caller suffix.
- The specialized queue block identity and queue-cycle theorem are still
  valid; their historical note above is superseded where it says no active
  bridge is proved. The active theorem uses the same countdown/seed lemmas
  but does not assert the queue-cycle destination is the active state.
- Fresh `bash scripts/check-lean.sh A01Selector B06ArchiveDispatch` exited 0
  after the shared cache lock was released. The indexed theorem audits to
  `[propext, Classical.choice, Quot.sound]`; the log contains no `sorryAx`,
  `Lean.ofReduceBool`, `trustCompiler`, or errors. The first sandboxed Nix
  attempt could not connect to the daemon; the focused Rust replay passed
  through approved host execution.
- Focused command
  `nix develop .#search -c cargo run --release --locked --manifest-path
  problems/wolfram-s-combinator/search/Cargo.toml --example
  b06_archive_dispatch -- --archive-bpower-queue-bridge-only` passed. Depths
  1..4 each matched queue source at offset 3 and active endpoints at offsets
  15, 23, 31, 39, with two suffix variants per depth. Existing Rust warnings
  are `unused variable n` and dead `frontier_side` in `symbolic.rs`.
- The fixed B-power family is an increment-only indexed path. A nearby
  `archivePayload` grammar has a proved positive decrement. New theorem
  `archiveActive_positive_payload_decrement_to_zero_handoff_lo` composes a
  decrement from payload count 1 to 0 with the zero iterator unfold, retaining
  all three decrement records, both outer iterator records, and the caller
  suffix. A second theorem `archiveActive_positive_payload_one_zero_branch_reentry_lo`
  composes the decrement with the stored two-frame zero branch and returns to
  an active state at target index `nextLevel+1`, with its branch record,
  cycle history, decrement history, and caller suffix preserved. Both audit
  to `[propext, Classical.choice, Quot.sound]` in the fresh Lean check.
- This is a conditional decrement-and-branch macro for the encoded payload
  convention. The destination is a two-frame re-entry state, not another
  `archivePayload` counter. Next test whether increment and decrement can be
  joined in one repeatable grammar; no two-register architecture or
  universality result follows.
- Evidence dossier:
  `problems/wolfram-s-combinator/search/results/b06-indexed-active-transition-2026-12-06.txt`.

## Closed mixed-mode grammar follow-up — 2026-12-06

- Added `ArchiveMixedControlState`, with a positive payload-counter phase and
  a target-labelled positive tower-stack phase. `archiveMixedControlState_next`
  proves every state has a selected-path macro successor; above count one the
  payload counter decreases, count one branches to its target and initializes
  the stack, and the stack phase prepends one more positive tower wrapper.
- `archiveMixedControlState_finite_run` composes any finite number of these
  macros into one strict-LO path while keeping all generated history before
  the caller suffix. Both new theorems audit to
  `[propext, Classical.choice, Quot.sound]`; fresh pinned Lean check passed
  without forbidden axioms or errors.
- Focused Rust command:
  `nix develop .#search -c cargo run --release --locked --manifest-path
  problems/wolfram-s-combinator/search/Cargo.toml --example
  b06_archive_dispatch -- --archive-mixed-control-only` passed. It matched 27
  six-step decrements, three zero-branch re-entries at 21 steps, and three
  stack-growth steps at 5 contractions, preserving two suffix markers.
- The mixed grammar closes under a one-way switch from countdown to stack
  growth. No return path from stack growth to payload-counter mode is known;
  B-power increment, a second writable register, program composition, and
  halting reflection are still outside this result. Next seek a reset from
  stack growth to a fresh counter state or a precise obstruction. Rustfmt's
  whole-file check still reports pre-existing formatting differences; new
  code has no formatting diff. Evidence dossier updated at the path above.

## Zero-index reset corridor localization — 2026-12-07

- Replayed the reset probe with exact LO redex addresses. The first seven
  contractions after the proved zero-payload decrement split as the known
  five-step zero iterator and two-step positive iterator. The remaining
  15-step corridor reaches the active `frame0` prefix at total offset +22;
  all redexes are on the left spine. Its path-depth sequence is recorded in
  `search/results/b06-zero-counter-reset-2026-12-06.txt`.
- This is diagnostic evidence, not a Lean proof. Next characterize the +7
  residual syntactically and factor its exact 15-step path into reusable
  left-spine lemmas with arbitrary suffixes. The first seven contractions
  are now an exact suffix-preserving theorem,
  `archiveActive_zero_payload_stage7_lo_exact`; its audit is
  `[propext, Quot.sound]`. The B-power state at +38 remains a bounded
  continuation lead.
- Expanded Rust checkpoints for every state +7..+22 show the +20 root spine
  headed by `frame0`, followed by the active `B B frame0 ...` prefix at +22.
  The last two contractions can now be targeted via the frame-activation
  lemmas; the preceding 13-step path remains to be factored.
- Added `archiveFrame_s_continuation_activate_lo`, a generic suffix-preserving
  two-step relay lemma for `S frame value frame` into `archiveActive n frame`,
  retaining `value frame` as history. Fresh B06 module compilation passed;
  its axiom audit is emitted by the updated check script run.
- Added exact eight-step lemmas for each of the two frame re-entries and an
  exact 16-step theorem for their composition. `archiveFrame_s_continuation_to_BPower_one_lo_exact`
  composes these with the exact two-step frame relay: 18 selected contractions
  from the +20 relay source reach active `B frame0`, preserving all records
  and arbitrary suffix. The Rust probe asserts the +20 prefix is
  `S frame0 (B (S frame0)) frame0`. Fresh Lean audit passed with
  `[propext, Classical.choice, Quot.sound]`. The 13-step stage7-to-stage20
  corridor is still open.
- Strengthened the bounded Rust assertion at offset +20: it now checks the
  root head is `S`, not only that the spine arguments match, and verifies
  `frame0`, `B (S frame0)`, `frame0`. The focused reset probe passed again.
- Added root-head diagnostics at each state +7..+22. At +7 the head is `S`
  but the whole term is overapplied, so the actual LO redex is lower on the
  left spine. This resolves the apparent mismatch between the spine prefix
  and the nonempty redex address; do not treat spine arguments as a root
  redex certificate. Next derive the corridor through saturated-prefix
  decompositions.

## Exact zero-payload reset composition — 2026-12-07

- Resumed the same worktree and branch; new session permissions allowed the
  pinned Lean check and focused Rust replay. No new worktree was created.
- Factored the stage7-to-stage20 corridor as five zero-iterator contractions,
  one frame activation, and seven generic active-zero contractions. The exact
  13-step theorem preserves all generated history and the caller suffix.
- Composed the 7-step payload prefix, 13-step corridor, and 18-step relay /
  two-round frame cycle. `archiveActive_zero_payload_to_BPower_one_lo_exact`
  proves the exact 38-step path from the zero payload state to active
  `B frame0`, preserving 14 generated entries and any caller suffix. Fresh
  targeted Lean check exited 0. The new generic stage7, corridor, and reset
  audit to `[propext, Quot.sound]`; no errors, `sorryAx`, `Lean.ofReduceBool`,
  or `trustCompiler` occurred in the B06 check log.
- Replayed
  `nix develop .#search -c cargo run --release --locked --manifest-path
  problems/wolfram-s-combinator/search/Cargo.toml --example
  b06_archive_dispatch -- --archive-zero-counter-reset-only`. It found active
  frame at +22 and active B-power depth 1 at +38 after zero; from count one,
  total offset is 49 including the 11-step decrement. Replay stayed below the
  250,000-leaf guard (2,394 leaves) and retained its marker once. This is
  bounded corroboration.
- Added `archiveActive_zero_payload_decrement_lo_exact`, proving the count-one
  decrement in exactly 11 steps as 5+2+3+1 with the four-entry decrement
  history and arbitrary suffix preserved. Composed it with the reset theorem
  in `archiveActive_positive_payload_to_BPower_one_lo_exact`, an exact
  49-step path to active `B frame0` preserving 18 generated entries and the
  caller suffix. Both audit to `[propext, Quot.sound]` in the fresh Lean run.
- The countdown now feeds a proved B-power increment orbit, but no return to
  payload-counter mode or repeatable conditional update is established. Next
  investigate whether an encoded branch field can select a different macro;
  preserve the current one-way limitation if no such bridge is found.

## Indexed B-power control-state test — 2026-12-07

- Added `bIter_positive_spineArgs_length` and
  `archiveZeroBPower_ne_archivePayload`. Positive B-iterates have spine arity
  2; every `archivePayload` has arity 4. Thus every indexed positive B-power
  state is disjoint from every payload-counter state, uniformly in counter,
  frame label, and seed. Fresh targeted Lean check passed; the disjointness
  theorem audits to `[propext, Quot.sound]`, with no errors or forbidden
  axioms.
- Replayed
  `nix develop .#search -c cargo run --release --locked --manifest-path
  problems/wolfram-s-combinator/search/Cargo.toml --example
  b06_archive_dispatch -- --archive-bpower-queue-bridge-only`. At depths 1–4,
  each exact transition passed with two suffix variants. The next B-power
  payload and generated block were unchanged by choosing one marker or two
  distinct markers, and the suffix remained at the end.
- This rules out using a passive caller suffix as control for this increment
  family or as a return to `archivePayload` at indexed boundaries. It does not
  rule out a tag encoded within active payload data or a different state
  grammar. Next test an internal payload tag against two distinct branch
  targets, with preservation and no-false-branch conditions formalized.

## Target-labelled branch distinction — 2026-12-07

- Added `archiveMixedControl_zero_branch_distinct_targets`. From count-one
  mixed-mode states with distinct target labels and the same arbitrary caller
  suffix, the theorem constructs each selected path into its matching
  target-labelled stack-growth state and proves the destination terms differ.
  Fresh `bash scripts/check-lean.sh A01Selector B06ArchiveDispatch` exited 0;
  the theorem audit is `[propext, Classical.choice, Quot.sound]`. No errors,
  `sorryAx`, `Lean.ofReduceBool`, or `trustCompiler` were present in the fresh
  B06 log.
- The focused Rust mixed-control replay passed sampled target labels 0, 1,
  and 2: each zero branch took 21 contractions, each stack-growth step took
  five, and two caller suffix markers were retained.
- This proves target-labelled destination selection when the target is
  already encoded in the input state. It is not a conditional choice from a
  common runtime state and does not close a loop back to counter mode. Next
  seek a condition-dependent selector between targets under a shared input
  encoding; if unavailable, state the one-way limitation precisely.
- Added `archiveMixedControl_counter_selects_phase`, which states the
  zero/nonzero condition directly for any fixed target and caller suffix:
  count one switches to target-labelled stack growth, and every larger count
  decrements while remaining in counter mode. Fresh targeted Lean check
  exited 0; audit `[propext, Classical.choice, Quot.sound]`, with no errors or
  forbidden axioms. This supplies a formal zero-test-like phase selector,
  but it is one-way and does not select between two targets from one source
  encoding. Next test whether the stack phase can return to counter mode while
  retaining the target and suffix.

## Stack return boundary and zero-sentinel probe — 2026-12-07

- Added `archiveMixedControl_stackGrowth_iterated_no_counter`. For every
  legal positive stack, arbitrary finite macro-round count, and arbitrary
  caller suffix, it gives the explicit iterated-stack endpoint, preserves
  the stored target, and proves the endpoint differs from every
  `payloadCounter` state. The stack adds one `target + 2` level per round.
  Fresh targeted Lean check exited 0; audit `[propext, Quot.sound]`, with no
  errors or forbidden axioms.
- Extended the focused Rust mixed-control probe to six successive stack
  rounds for each of three sampled target/outer-level pairs. Every endpoint
  matched its exact readback/history formula; contraction counts were
  `[5, 7, 9, 11, 13, 15]` in all three samples and both suffix markers stayed
  at the tail.
- Tested zero-valued levels as candidate stack-pop sentinels in 15
  leftmost-outermost traces: active indices 1–3 and level lists `[0]`,
  `[1,0]`, `[0,1]`, `[2,0]`, `[0,2]`. Across 2,048 contractions per trace,
  no prefix matched the sampled `archivePayload` counter grammar (counter,
  frame and seed labels 0–3; active indices 1–4). The suffix marker remained
  present; all 15 traces still had no counter match and remained reducible.
  The maximum observed leaf count was 244,334. This is bounded negative
  evidence, not a no-return proof for these nonstandard zero-level stacks.
- The existing positive-stack macro grammar is now a formally closed
  one-way route, and the simple zero-level insertion did not expose a reset
  in the tested range. Next seek a different active-data encoding with a
  proved transition back to payload-counter mode; preserve this exact
  boundary as evidence against reusing the current stack grammar.

## Same-frame conditional update — 2026-12-07

- Added `archiveInvoke_positive_update_suffix_lo` and
  `archiveInvoke_zero_update_suffix_lo`, plus
  `archiveInvoke_update_branches_distinct`. For the same continuation frame and
  any caller suffix, a positive archived index reaches the next active pair
  with one copied callback argument; index zero takes the callback route and
  reaches that active pair with two retained arguments. Both paths are strict
  LO and preserve all suffix terms. This is a condition-dependent branch and
  state update, not just stack growth; the branch condition is the encoded
  tower index and the two callback outputs remain different.
- Fresh `bash scripts/check-lean.sh B06ArchiveDispatch` passed after adding
  all three declarations to the axiom audit. The two path theorems audit to
  `[propext, Classical.choice, Quot.sound]`; the endpoint-separation theorem
  audits to `[propext, Quot.sound]`. The fresh log has no errors, `sorryAx`,
  `Lean.ofReduceBool`, or `trustCompiler`.
- Focused Rust command:
  `nix develop .#search -c cargo run --offline --release --locked
  --manifest-path problems/wolfram-s-combinator/search/Cargo.toml --example
  b06_archive_dispatch -- --archive-conditional-update-only` passed. At the
  common `frame2` continuation it checked exact endpoints in 5 positive and
  10 zero contractions, preserving two caller markers; the positive endpoint
  retains one callback argument and the zero endpoint retains two.
- This closes a conditional branch/update macro with retained data, but not
  the B06 compiler criterion: no shared repeatable instruction grammar,
  composition of arbitrary calls, recursive call, or halting reflection has
  been proved. The common follow-on test below checks only passive retention.
- The common-consumer test succeeded for a first outer update. Added
  `archiveInvoke_positive_common_followup_suffix_lo` and
  `archiveInvoke_zero_common_followup_suffix_lo`; both compose their branch
  with the same positive active iterator for every outer index `n+1` and
  arbitrary caller suffix. The callback register(s) remain ahead of the
  suffix. Their fresh axiom audits are `[propext, Classical.choice,
  Quot.sound]`.
- Extended `--archive-conditional-update-only` to replay this shared
  follow-on macro on both endpoints. It takes exactly two contractions in
  each case and retains the one positive callback, the two zero callbacks,
  and both caller markers. This macro preserves the callbacks as passive
  data; it does not yet interpret them or provide a return edge. Next seek a
  common macro whose route depends on a retained callback field and maps the
  two branch outputs into a shared instruction grammar.
- Added generic same-frame seed-call composition theorems
  `archiveInvoke_positive_seed_handoff_suffix_lo` and
  `archiveInvoke_zero_seed_handoff_suffix_lo`. At the shared `frame2` sample,
  the positive index-two branch initializes a unit payload counter, decrements
  it, then hands off to its stored seed; the zero branch hands off directly
  to its zero-selected seed. Both retain branch callback data and arbitrary
  caller suffixes. The B06 Lean audit passes; each theorem audits to
  `[propext, Classical.choice, Quot.sound]`.
- The focused Rust replay reaches the exact seed-call endpoint after 18
  contractions from the positive input and 17 from the zero input. Both
  endpoints preserve two caller markers. These are indexed seed handoffs,
  not recursive calls to a fixed program: their selected seeds differ, and no
  return to a shared instruction state has been established.
- Next test whether the seed-call residuals can be normalized into the same
  active state grammar while preserving the selected seed and pending
  callback; if they cannot, retain the exact branch-specific handoff formulas
  as the strongest current control result.

## Seed-handoff active-prefix probe — 2026-12-07

- Resumed the same worktree and branch; no additional worktree was created.
  Fresh `bash scripts/check-lean.sh B06ArchiveDispatch` exited 0. The latest
  branch/update, common-followup, and seed-handoff declarations are present in
  the B06 audit with their recorded axiom dependencies; the check log ends in
  successful compilation and reports no errors or forbidden axioms.
- Extended the focused Rust conditional-update probe to scan up to 64 strict
  LO contractions after each exact seed-handoff endpoint. For the sampled
  positive index-two path at `frame2`, candidate decoding found
  `archivePayload` states `(count, frame) = (2,2), (1,2), (0,2)` at offsets
  `+4, +10, +16`, with the same arbitrary 79-leaf seed each time. This is
  bounded syntactic evidence that the existing positive payload decrement can
  describe the immediate continuation after handoff. The zero route also
  reaches some sampled count-zero/frame-two payload prefixes, but alternates
  with arity-three prefixes and varying seeds; it did not match one uniform
  candidate mode over the scan.
- The two caller markers survived both scans. This is a grammar-search result,
  not yet a formal residual-to-active-prefix theorem or a proof of a common
  recursive instruction state. Existing exact seed handoff theorems remain the
  formal result. Next derive the positive `+4` normalization with generic
  suffixes, compose two proved decrements, then characterize the zero route's
  arity-three intermediate exactly before claiming a shared cycle.

## Positive seed counter cycle — 2026-12-07

- Fresh `bash scripts/check-lean.sh B06ArchiveDispatch` exited 0 on the current
  source. Added suffix-preserving exact LO theorems for archived-seed unroll
  (6 steps), positive payload decrement (6), positive zero-payload unfold (7),
  zero-seed-tail reentry (15), positive seed-call normalization (4), one full
  seed counter round (16), and the next counter cycle (31). Composing the
  already-proved 18-step positive handoff with that 31-step cycle yields
  `archiveInvoke_positive_next_counter_lo_exact`: 49 contractions from the
  positive index-two invocation to the next active count-two counter. Generated
  history stays ahead of an arbitrary caller suffix. The new theorem audits
  show only `[propext, Quot.sound]`; the fresh full log has no compile errors or
  forbidden axioms.
- Extended the focused Rust scan to check up to 64 contractions after the
  positive handoff. It read back count/frame `(2,2)`, `(1,2)`, `(0,2)` at
  `+4`, `+10`, `+16`, with seed 79 leaves, then `(2,2)` with seed 44 at `+31`.
  The next sampled `(2,2)` candidate at `+56` has seed 90 leaves. An attempted
  simple repeated-`tower 3` seed formula did not match and was removed; the
  exact second reset encoding remains unknown. Caller markers survived. This
  supports the first uniform cycle but is not evidence of a recurrent loop.
- Literature check: Vatan, “On Universality of the S Combinator,”
  [arXiv:2210.12893](https://arxiv.org/abs/2210.12893), gives an obstruction
  to ordinary `CL(S)` identity-like/K expressibility. It does not contradict
  this finite, instrumented selected-path macro, and it reinforces that no
  S-only universal compiler claim follows here. B06 still lacks a proved
  repeatable instruction grammar, arbitrary-call composition, recursive-call
  semantics, and halting reflection.
- Next: derive the exact `+56` seed formula or show why the candidate parse is
  misleading, then prove or reject a uniform reset/counter transition for
  successive cycles. Keep the zero-route arity-three intermediate as an
  unresolved, separately bounded readback.

## Two-phase positive seed orbit — 2026-12-07

- Re-ran the lane bootstrap in this worktree: Mathlib smoke passed and the
  Rust library suite reported 114 passed, 0 failed, 12 ignored. The required
  combined `bash scripts/check-lean.sh A01Selector B06ArchiveDispatch` also
  exited 0. This is current local verification, not a replay of every inherited
  result.
- Extended `--archive-conditional-update-only` to 300 contractions after the
  positive seed-call residual. With `base = archiveSeed 2 frame2`,
  `A_k = tower 3` iterated `k+1` times on `base`, and
  `B_k = (step (B step)) A_k`, the readbacks alternate:
  `A_0` at +31, `B_0` at +56, `A_1` at +85, `B_1` at +112, `A_2` at +143,
  `B_2` at +172, `A_3` at +205, `B_3` at +236, and `A_4` at +271.
  Each of these seed trees is asserted for structural equality in Rust; the
  active payload decodes as count two at each endpoint, with count one and zero
  six and twelve steps after each endpoint. The observed phase delays are
  `A_k -> B_k: 25 + 2k` and `B_k -> A_(k+1): 29 + 2k` for `k=0..3`.
- The same bounded trace shows an arity-three intermediate at +77, +133,
  +193, and +257; +81 has no active-prefix parse. Thus the two-phase seed
  grammar is materially better than the earlier guessed single reset, while
  these readbacks still do not establish an unbounded recurrence. Caller
  markers survived the 300-step scan; its maximum observed positive state was
  25,850 leaves, below the 250,000 guard.
- Next formalize each phase as a suffix-preserving exact LO macro with its
  generated-history block, prove the `k=0` base cases, then seek an induction
  for the indexed delays and seed transition. Do not state the Rust formulas as
  an unbounded theorem until this closes in Lean. Even a closed two-phase orbit
  would still need the B06 application/duplication/composition/branch/recursive
  call fragment and halting reflection.


## Verification follow-up — 2026-12-07

- Expanded the positive `--archive-conditional-update-only` Rust assertions to cover every count-two/count-one/count-zero payload at the sampled A/B endpoints through +283. The rerun exited 0, confirmed the expected counts and seed leaf sizes, retained both caller markers, and remained under the leaf guard. This is bounded evidence.
- Added `archiveActive_positive_seed_A0_to_B0_lo_exact`, composing two six-step decrements with the 13-step nested-seed reset. Comparing the failed Lean target with the reset theorem exposed a history mistake: the first entry is `tail` applied to the returned payload, not `tail` alone. Corrected the theorem target accordingly. Its fresh check is queued behind another lane holding the shared Lean lock; compilation and axiom audit are pending.
- Next compile this corrected composition, then derive the distinct B0-to-A1 exact phase and its history block. Only after both base phases compile should the indexed induction be attempted. The B06 compiler-fragment and halting-reflection criterion remains open.


## B06 verification and next phase — 2026-12-07

- The queued fresh `bash scripts/check-lean.sh B06ArchiveDispatch` passed after correcting the A0-to-B0 history block. `archiveActive_positive_seed_A0_to_B0_lo_exact` audits to `[propext, Quot.sound]`; no forbidden axioms were reported.
- Final focused Rust replay passed with assertions for every counter state through +283 and the B0-to-A1 endpoints. B0 is count-zero at +68; +77 is an active-index-two non-mode intermediate; +81 has no active-prefix parse; A1 is the next count-two state at +85. The 17-step return after the 12-step countdown is still only a bounded trace.
- Next formalize B0-to-A1 with arbitrary suffix and exact history, then establish both phase base cases before attempting indexed induction. The compiler-fragment and halting-reflection obligations remain open.


## Two-phase base cycle — 2026-12-07

- Generalized the six-step archived-seed counter unroll to every archived level `k`, retaining arbitrary caller suffixes: `archiveActive_archived_seed_counter_unroll_indexed_lo_exact`. Audit: `[propext, Quot.sound]`.
- Proved the eight-step nested-seed unroll `archiveActive_tower3_archived_seed_counter_unroll_lo_exact`, then the 17-step zero-state B0→A1 return `archiveActive_zero_B0_to_A1_reentry_lo_exact`. The latter factors as seven zero-unfold steps, one S continuation, one frame activation, and the eight-step nested unroll. Both preserve the complete record list before arbitrary suffixes and audit to `[propext, Quot.sound]`.
- Composed two six-step decrements with that return: `archiveActive_positive_seed_B0_to_A1_lo_exact`, exactly 29 steps. Composed this with the proved 25-step A0→B0 phase to obtain `archiveActive_positive_seed_A0_to_A1_lo_exact`, exactly 54 steps. Both audit to `[propext, Quot.sound]`.
- Fresh `bash scripts/check-lean.sh B06ArchiveDispatch` exited 0 after these additions. The existing focused 300-step Rust replay had already asserted the corresponding B0 count-zero state at +68 and A1 at +85, including exact seed equality; the ten intervening LO redex parameter leaf counts were recorded in the B06 result dossier. Rust assertions remain bounded evidence.
- This closes both exact base phases for the observed two-phase seed pattern. It does not prove the observed `25+2k` and `29+2k` indexed delays, seed recurrence, arbitrary program composition, recursive-call semantics, or halting reflection. Next derive a level/index-parameterized phase macro or identify the first structural obstruction to induction.

## Indexed two-phase seed orbit — 2026-12-07

- Generalized positive tower-stack application: for every finite list of positive tower levels, applying that stack to an arbitrary seed takes exactly two LO contractions per level. `archiveTowerStackApplicationHistory` gives the inner-first predecessor records, with an arbitrary caller suffix preserved.
- Lifted the nested archived-seed unroll to every positive tower stack above `archiveSeed 2 (archiveFrame 2)`, with exact cost `2r+6` for stack length `r`. The zero reentry costs `2r+11`; the complete count-two A→B and B→next-A phases cost `2r+23` and `2r+27`, respectively. Each theorem preserves its complete history block and arbitrary suffix.
- Composed the phases into an exact two-phase cycle of `4r+50` steps. Induction over tower-three stack layers now proves `archiveActive_positive_seed_two_phase_orbit_lo_exact`: after any `k` cycles, the seed has `k+1` tower-three wrappers, exact delay `2k^2+52k`, and all phase histories precede an arbitrary suffix. The audit is `[propext, Classical.choice, Quot.sound]`; the fresh pinned B06 check exited 0 with no errors or forbidden axioms.
- Focused Rust replay of `--archive-conditional-update-only` passed again. Its bounded 300-step trace retains both markers and checks the sampled A/B endpoints and counter states through +283; it remains corroboration, not the induction proof.
- The original queue objective (indexed B-power transition and exact `8n+10` / `3n+4` block) remains proved and is stronger than its `n>=2` range. This two-phase orbit is a concrete control/update cycle, but still does not establish an arbitrary program fragment, recursive-call semantics, or halting reflection. Next integrate the indexed orbit with the invocation/update grammar and identify the first unresolved compilation or reflection obligation.
- Integrated the orbit with the positive invocation branch: `archiveInvoke_positive_seed_two_phase_orbit_lo_exact` composes its 49-step exact handoff with any number of indexed cycles, for total cost `2k^2+52k+49`, preserving invocation, update, cycle histories, and an arbitrary suffix. Fresh B06 check passed; audit `[propext, Classical.choice, Quot.sound]` and no forbidden axioms/errors.
- The positive branch now has an exact path from the shared continuation invocation into an unbounded, repeatable (but data-restricted) state update. The zero branch remains a separate zero-callback route; next test whether its encoded seed admits the same stack-state grammar or prove a precise state-boundary result. General program-label control, arbitrary composition, recursive calls, and halting reflection remain open.

## Zero-seed two-phase orbit — 2026-12-07

- Proved exact zero-counter A→B and B→next-A stack phases. For current stack
  length `r`, the phase costs are `2r+11` and `2r+15`, with the complete
  generated histories and arbitrary caller suffix preserved. Their cycle
  costs `4r+26`; induction over tower-three wrappers proves
  `archiveActive_zero_seed_two_phase_orbit_lo_exact` with total cost
  `2k^2+28k` after `k` cycles.
- Proved exact eight-contraction normalization of the zero invocation
  seed-call residual, retaining the handoff history and caller suffix, and
  composed it with the indexed orbit in
  `archiveInvoke_zero_seed_two_phase_orbit_lo`. A fresh pinned
  `bash scripts/check-lean.sh B06ArchiveDispatch` run exited 0; the invocation
  theorem audits to `[propext, Classical.choice, Quot.sound]`, and the exact
  normalizer to `[propext, Quot.sound]`, with no forbidden axioms or errors.
- Added an independent Rust full-term assertion for the zero seed-call
  residual's eight-step normalization. The focused
  `--archive-conditional-update-only` replay passed: the resulting term equals
  the count-zero A0 active state with all 15 history/suffix arguments intact.
  This confirms the invocation-to-indexed-orbit bridge for the base state;
  the sampled 600-step recurrence scan remains bounded corroboration of the
  Lean induction, not a replacement for it.
- The complete compiler fragment, arbitrary program composition,
  recursive-call semantics, and halting reflection remain open.

## Counter-restoring stack update family — 2026-12-07

- Generalized the separate positive and zero stack cycles to arbitrary
  `counter : Nat`. A six-step-history iterator theorem runs
  `archivePayload counter` down to zero, retaining each decrement block and
  suffix. The A and B phases then restore the same `counter` while advancing
  the tower-three seed stack. Exact costs are `6c+2r+11` and `6c+2r+15`;
  one cycle costs `12c+4r+26` at stack length `r`.
- `archiveActive_archivedCounter_towerStack_orbit_lo_exact` proves `k`
  repeated updates from a one-layer stack at cost
  `2k^2+(12c+28)k`. The phase/cycle theorems audit to
  `[propext, Quot.sound]`; the indexed orbit audits to
  `[propext, Classical.choice, Quot.sound]`. A fresh pinned B06 check passed
  with no errors or forbidden axioms.
- Rust replayed one full cycle for `c=0,1,2,3`, at 30, 42, 54, and 66
  contractions. Each endpoint matched the exact active payload count and
  tower-three stack update, and both caller markers remained once. Lean gives
  the complete generated-history proof; Rust endpoint checks are bounded.
- Limitation: the stack is rooted at `archiveSeed c frame`, so its encoding is
  tied to the restored counter level. The result is a parameterized repeatable
  update family, not arbitrary two-register instructions or a program-label
  mechanism. Next try to decouple stack base from counter and compose a
  data-dependent branch/backward transition; keep counterexample evidence if
  the syntax prevents that bridge.

## Counter reset from archived seed — 2026-12-07

- Separated the input payload count `c` from the archived seed level `d`.
  `archiveActive_payloadCounter_towerStack_reset_A_lo_exact` counts `c` down
  and dispatches through a stack rooted at `archiveSeed d frame`, entering
  payload count `d`. Composing the B phase advances one tower-three stack layer
  while retaining `d`, at exact total cost `6c+6d+4r+26` for stack length `r`.
- Fresh pinned Lean check passed; reset A and cycle theorems audit to
  `[propext, Quot.sound]` with no errors or forbidden axioms. Focused Rust
  replay checked all 16 pairs `c,d ∈ {0,1,2,3}` with a one-layer stack. Costs
  ranged from 30 to 66; every endpoint had payload count `d`, the expected new
  stack layer, and both caller markers exactly once.
- This is a restricted counter-copy/reset from the archived level. The seed
  remains based on `d`; it does not demonstrate arbitrary writes to that
  stored level, general instruction composition, or a backward jump. Next
  compose the reset with the arbitrary-depth stack orbit and investigate a
  return path that changes the archived level itself.

## Arbitrary initial stack orbit and reset composition — 2026-12-07

- Generalized the counter-restoring orbit to any positive initial tower stack
  levels list of length `r`. For `k` updates at counter `c`, the exact cost is
  `2k^2 + (12c+4r+24)k`; full histories and the caller suffix are preserved.
  The generalized orbit audit is `[propext, Quot.sound]`.
- Composed the reset `c -> d` with any number of orbit rounds holding `d`.
  Total cost is `6c+6d+4r+26 + 2k^2+(12d+4r+28)k`. The composed theorem
  audits to `[propext, Quot.sound]`. The fresh pinned Lean module check passed
  with no errors or forbidden axioms.
- Rust endpoint checks for `(c,d,k)=(0,3,2),(2,0,1),(3,2,3)` each passed:
  predicted costs 192, 76, and 246; final count `d`; expected stack depth;
  both markers. The full `--archive-conditional-update-only` replay exited 0,
  including the 300-step positive and 600-step zero scans. These are bounded
  checks, separate from the Lean induction.
- Next attempt to move the archived level `d` itself. This remains a
  restricted reset-plus-stack-update family: it does not provide arbitrary
  writes, program-label control, recursive-call semantics, or halting
  reflection.

## Explicit two-phase counter/stack state machine — 2026-12-07

- Split the B-phase macro at its zero boundary for arbitrary archived level
  `d`. `archiveActive_archivedCounter_towerStack_B_zero_boundary_lo_exact`
  starts with a zero payload over the B-tail seed and re-enters count `d` at
  the A seed with one tower-three layer pushed. Its exact cost is `2r+15`.
- Added `ArchiveCounterStackState` with A/B modes, working counter, fixed
  archived level, and positive tower stack. One exact transition decrements
  positive counters by six contractions; A-zero switches to B at `d` with
  cost `2r+11`; B-zero returns to A at `d`, pushes one layer, and costs
  `2r+15`. `archiveCounterStackState_finite_run_lo_exact` composes any finite
  state run while preserving the reverse-chronological generated history and
  caller suffix.
- Fresh pinned Lean B06 check passed. The one-step theorem audits
  `[propext, Quot.sound]`; finite runs audit
  `[propext, Classical.choice, Quot.sound]`; no errors or forbidden axioms.
- Rust replay exited 0: 48 positive-decrement cases, eight A-zero and eight
  B-zero boundaries, and 32 full cycles over `d=0..3`, stack shapes `[3]`
  and `[1,2]`, and initial count `c=0..3`. It checks exact endpoints and two
  retained markers. These bounded cases corroborate the Lean state/run proofs.
- This is a closed two-mode macro with fixed `d`. It is not an arbitrary
  register machine: it cannot update `d`, choose a new instruction label, or
  show general program composition or halting reflection. Next seek a
  transition that changes the archived level or supports distinct branch
  destinations in the same state grammar.

## Zero-branch orbit scan — 2026-12-07

- Generalized the archived-seed counter-unroll and zero-seed reentry lemmas to
  arbitrary counter levels; the positive orbit callers explicitly use level
  two. Fresh `bash scripts/check-lean.sh B06ArchiveDispatch` exited 0 after
  this change. The audited positive two-phase invocation theorem still reports
  `[propext, Classical.choice, Quot.sound]`; the check log has no errors or
  forbidden axioms.
- Extended the focused zero-branch Rust scan from 300 to 600 contractions.
  The focused `--archive-conditional-update-only` replay exited 0, retained
  both caller markers, and ended at 65,134 leaves below the 250,000 guard.
  Count-zero/frame-two candidate readbacks alternate between A-family offsets
  `8,38,72,110,152,198,248,302,360,422,488,558` and B-family offsets
  `21,53,89,129,173,221,273,329,389,453,521,593`. Within each family the
  seed leaf count rises by 11 each round (A: 40..161; B: 86..207).
  Observed offsets fit `A_j = 8+2j^2+28j` and
  `B_j = 21+2j^2+30j` for the twelve sampled pairs.
- This is bounded candidate parsing, not a proof of a zero-branch recurrence;
  no positive-count candidate appeared in this scan. Next formalize the
  zero-counter A-to-B and B-to-next-A phases with exact histories and arbitrary
  suffixes, then integrate the invocation residual if possible. The positive
  invocation orbit remains proved, but the full B06 compiler fragment,
  arbitrary program composition, recursive-call semantics, and halting
  reflection remain open.

## Explicit state-machine cycle closure — 2026-12-07

- Revalidated the existing worktree/branch and reran `bash
  scripts/agent-bootstrap.sh constructive`: pinned Mathlib smoke audited
  `[propext]`; Rust library smoke passed 114 tests, 0 failed, 12 ignored.
  This is not a replay of all inherited proofs.
- Fresh `bash scripts/check-lean.sh A01Selector B06ArchiveDispatch` passed
  before the new declarations; after them, fresh `bash
  scripts/check-lean.sh B06ArchiveDispatch` exited 0. New declarations:
  `archiveCounterStackStateIterate_succ`,
  `archiveCounterStackStateIterate_add`,
  `archiveCounterStackState_countdown`,
  `archiveCounterStackState_cycle_endpoint`, and
  `archiveCounterStackState_cycle_lo_exact`. The cycle endpoint is exactly
  `2d+2` state transitions from A `(counter=d, resetLevel=d)` to A with the
  same counter/reset and stack `3 :: levels`; the strict-LO theorem retains
  the full run history and arbitrary caller suffix. Audits are no axioms for
  countdown, `[propext, Quot.sound]` for endpoint, and
  `[propext, Classical.choice, Quot.sound]` for the LO cycle. No forbidden
  axioms or Lean errors in the fresh log.
- The focused Rust `--archive-two-phase-state-only` replay required host Nix
  daemon access after the sandbox socket failure, then exited 0: 48 positive
  decrements, eight A-zero and eight B-zero boundaries, 32 full cycles, and
  two retained caller markers over the recorded bounded parameter set.
- This proves the explicit state-transition grammar closes its A/B cycle.
  It still fixes `d` and cannot read/pop the stack or select new instruction
  labels; general program composition and halting reflection remain open.
  Next seek an operational archived-level update or a bridge from this cycle
  to a distinct target branch in the same encoding. Details are in
  `problems/wolfram-s-combinator/B06_ARCHIVE_DISPATCH.md`.

## Invocation-to-state grammar bridge — 2026-12-07

- Formalized exact zero callback/update costs in
  `archiveInvoke_zero_callback_suffix_lo_exact` (9 steps) and
  `archiveInvoke_zero_update_suffix_lo_exact` (10 steps). The zero invocation
  now has exact 25-step entry into state A `(counter=0, resetLevel=0,
  levels=[3])`, factored as 10+7+8. The existing positive index-two
  invocation enters A `(counter=2, resetLevel=2, levels=[3])` in 49 steps.
- Added `archiveInvoke_counterStack_entry_lo_exact`, which packages both
  cases under one initial-state grammar, and
  `archiveInvoke_counterStack_finite_run_lo_exact`, which composes either
  branch with any finite state run at the exact sum of entry cost and run
  cost. All branch and run histories remain before an arbitrary caller
  suffix. Fresh B06 Lean check passed; audits are `[propext, Quot.sound]`
  for zero entry and `[propext, Classical.choice, Quot.sound]` for the
  combined entry/run results; no errors or forbidden axioms.
- Added Rust `--archive-counter-stack-entry-only`; focused replay passed:
  zero entry at 25, positive entry at 49, exact active payload readbacks, and
  both caller markers in both cases. This is bounded corroboration for the
  two selected invocation inputs.
- The branch can initialize reset level 0 or 2, but the chosen level remains
  fixed during the common state run. Next seek an operational level update
  or a target-selection edge that reaches this grammar; arbitrary program
  composition and halting reflection remain open.

## Archived-level rigidity — 2026-12-07

- Added `archiveCounterStackStateIterate_resetLevel` and
  `archiveCounterStackStateTerm_resetLevel_injective`. Every finite state run
  preserves its saved reset level, and with phase/counter/stack fixed, the
  concrete active term uniquely identifies that level.
  `archiveCounterStackState_run_no_reset_recode` combines these facts to rule
  out a different reset-level decoding at any finite-run endpoint with the
  same other fields. Fresh B06 Lean check passed; audit
  `[propext, Classical.choice, Quot.sound]`, with no errors or forbidden
  axioms.
- This is a grammar-specific boundary, not an impossibility result for other
  encodings. Next test whether the existing target-labelled stack-growth
  branch can bridge into the counter/stack state grammar. The invocation
  bridge and its exact run composition remain limited to reset levels 0 and 2
  chosen at entry.

## Target stack-growth endpoint separation — 2026-12-07

- `archiveMixedControl_stackGrowth_ne_counterStackState` proves exact
  separation of every target-labelled stack-growth term from every explicit
  counter/stack state term, uniformly over labels, levels, phase, counter,
  reset value, and caller suffix. The payload arities are two or three versus
  four. `archiveCounterStackState_run_not_stackGrowth` extends this to every
  finite machine-run endpoint, with its generated history and suffix intact.
- Fresh pinned B06 Lean check passed. Both new theorems audit
  `[propext, Quot.sound]`; the log has no errors or forbidden axioms.
- The direct endpoint-join route between these existing grammars is closed.
  A separate normalization/state grammar could still bridge them. Next test
  for such a bridge through a proved active representation; do not claim a
  global no-return result from this endpoint separation.
- Focused Rust screen `--archive-stack-counter-bridge-only` scanned 600 LO
  steps from the target-1, `[3]` stack-growth state against 64 candidate
  machine encodings (reset/count 0–3, stack `[3]` or `[1,2]`, A/B). No match;
  the trace reached 91,164 leaves below the 250,000 guard and retained its
  marker. This remains bounded negative evidence, not a no-return proof.

## Selector-qualified counter increment — 2026-12-07

- Added `ArchiveCounterStackInput` and generic exact invocation entry: zero
  initializes A `(0,0,[3])` in 25 contractions; each positive selector `c+1`
  initializes A `(c,c+1,[])` in five. Generic finite-run composition retains
  the generated history and caller suffix.
- `archiveCounterStackState_reset_cycle_endpoint` proves that A
  `(counter=c, resetLevel=d, levels=L)` returns after `c+d+2` macro
  transitions to A `(d,d,3::L)`. Thus the positive selector case provides a
  proved one-cycle `c -> c+1` update. Exact LO cost remains expressed with
  the recursive `archiveCounterStackStateRunCost` function.
- Fresh `bash scripts/check-lean.sh B06ArchiveDispatch` exited 0. New entry
  and cycle endpoint audits are `[propext, Quot.sound]`; composition/exact
  cycle results use `[propext, Classical.choice, Quot.sound]`. No errors or
  forbidden axioms in the fresh log.
- Focused pinned Rust replay
  `nix develop .#search -c cargo run --offline --release --locked
  --manifest-path problems/wolfram-s-combinator/search/Cargo.toml --example
  b06_archive_dispatch -- --archive-counter-stack-entry-only` passed for the
  zero selector and positive selectors 1–4, preserving both caller markers.
- This is selector-qualified initialization and one selected update. The
  archived level remains fixed across later runs; arbitrary repeated
  increments, writable archived levels, program composition, recursive-call
  semantics, and halting reflection remain open. Next investigate a reusable
  selector/controller bridge or a stronger formal obstruction.

## Closed selector increment cost — 2026-12-07

- Proved the additive law for `archiveCounterStackStateRunCost`, the exact
  countdown cost `6c`, and the closed reset-cycle cost
  `6c+6d+4r+26` for stack length `r`. The selector theorem now also has a
  closed exact-cost corollary: positive selector `c+1` reaches A
  `(c+1,c+1,[3])` in `12c+37` contractions, with complete generated history,
  callback, and caller suffix preserved.
- Fresh `bash scripts/check-lean.sh B06ArchiveDispatch` exited 0. Cost
  lemmas audit `[propext, Quot.sound]`; the closed selector theorem audits
  `[propext, Classical.choice, Quot.sound]`. No errors or forbidden axioms.
- Extended Rust invocation replay to complete the reset cycle for selector
  inputs 1–4. Exact total costs 37, 49, 61, and 73 matched; each endpoint had
  the incremented count, stack `[3]`, and both markers. Zero entry remains
  checked at 25. The new flag is `--archive-counter-stack-increment-only`
  (entry-only flag remains a compatibility alias).
- This makes the one-cycle controller result quantitative and exact, but
  does not update the saved reset level. Further machine cycles preserve the
  resulting count and only grow the stack. Next test for a term-level
  controller that initializes another reset level from this endpoint, or
  formalize the boundary and seek a different encoding.
- Focused bounded scan from the exact selector-1 endpoint A `(1,1,[3])`
  searched 600 further strict-LO contractions for the next-entry encoding A
  `(1,2,[])`. No match; 65,196 leaves stayed below the 250,000 guard and the
  caller marker remained. This is one bounded candidate screen, not a
  no-return claim. Continue seeking an intermediate controller representation
  or a syntax-level obstruction.
- Proved joint seed injectivity: equality of a tower stack over an archived
  seed determines both the stack list and reset level. The corresponding
  active-state theorem decodes `(stack, resetLevel)` jointly for fixed phase
  and working count; its finite-run corollary rules out alternate stack/reset
  parses at every explicit machine endpoint. The concrete A `(1,1,[3])`
  endpoint is formally distinct from next-entry A `(1,2,[])`. Fresh B06 Lean
  check passed; these declarations audit
  `[propext, Classical.choice, Quot.sound]` without forbidden axioms.
- This proves decoding rigidity only inside the A/B state grammar, not a
  global no-return along all strict-LO contractions. Next seek a controller
  representation outside the grammar or formulate an obstruction for the
  invocation bridge itself.
- Strengthened the decoder to the full state tuple. The active term now
  uniquely determines phase, working counter, positive stack, and reset
  level; `archiveCounterStackState_run_endpoint_decode` proves every finite
  macro-run endpoint has exactly the reached parse and the initialized reset
  level. The A/B seed modes are syntactically disjoint by odd/even leaf count.
  Fresh pinned B06 verification passes; audits remain within
  `[propext, Classical.choice, Quot.sound]`.
- Broadened the post-increment Rust screen to 120 candidate states (reset
  levels 0,2,3,4; counts 0–4; phases A/B; stacks `[]`, `[3]`, `[1,2]`). No
  candidate appeared over 600 contractions from the exact selector-1 endpoint;
  the run reached 65,196 leaves below the 250,000 guard and retained its
  marker. This remains bounded evidence for the between-macro corridor.

## Fixed-level increment orbit — 2026-12-07

- Proved `archiveCounterStackStateIterate_cycles`: any `k` complete cycles
  from A `(d,d,L)` preserve the working and saved levels and prepend exactly
  `k` tower-three stack entries. Proved the closed strict-LO run cost
  `2k^2 + (12d+4|L|+24)k` with complete generated history.
- Composed this orbit with positive selector `c+1`'s one-step update. The
  exact theorem reaches A `(c+1,c+1,replicate (k+1) 3)` in
  `2k^2 +(12c+40)k +12c+37` contractions, preserving the invocation callback
  and arbitrary caller suffix. Fresh `bash scripts/check-lean.sh
  B06ArchiveDispatch` exited 0; new declarations audit within
  `[propext, Classical.choice, Quot.sound]`, with no errors or forbidden
  axioms in the log.
- Replayed the focused Rust relevel screen from the exact selector-1 endpoint:
  600 contractions, 120 candidate states, no candidate hit, 65,196 leaves,
  leaf cap not hit, marker retained. This remains bounded negative evidence;
  the Lean orbit theorem formalizes only cycles at a fixed saved level.
- Next seek a controller outside this explicit state grammar that changes the
  saved level. Arbitrary writes, general program composition, recursive-call
  semantics, and halting reflection remain open.

## Counter-encoded stack pop — 2026-12-07

- Tested the hypothesis that a positive stack head can be used as an active
  payload countdown with the residual stack as its seed. The generic helper
  `archiveActive_zero_seed_tail_reentry_lo_exact` closes the second zero
  callback in nine contractions. Composed with the exact payload countdown
  and archived-stack re-entry, `archiveActive_counterStack_pop_lo_exact`
  returns to the active residual stack in
  `6*head + 6*resetLevel + 2*tail.length + 20` contractions. All generated
  history and arbitrary caller suffix are preserved. Fresh pinned B06 Lean
  check passed; both new theorems audit to `[propext, Quot.sound]`, with no
  errors or forbidden axioms.
- Focused Rust `--archive-counter-stack-pop-only` replay passed 28 exact
  endpoints (reset 0..3, heads 1..4 for empty tails, plus head 3 with tails
  `[1]`, `[2]`, `[3]`). It checks exact parsed payload equality, the cost
  formula, and retained suffix arguments; largest observed term was 4,697
  leaves. Evidence: `search/results/b06-counter-stack-pop-2026-12-07.txt`.
- This is a stack-head pop macro, but no reusable transition yet loads the
  next head as the active counter without restoring the popped layer. The
  saved reset count is also drained. Next test exact pop-to-next-head
  re-entry; do not treat the macro alone as a stack machine, compiler, or
  universality result.
- Added `archiveCounterStackState_reset_cycle_pop_unroll_lo_exact`, factoring
  every legal A-state cycle through the bare residual stack. The second phase
  costs `2*tail.length+6`, reloads the saved reset, and pushes one `3` layer;
  together the two phases recover the already proved cycle cost
  `6*head+6*reset+4*tail.length+26`. This confirms the pop is an intermediate
  factorization of the existing deterministic reset-and-push path. Fresh
  B06 verification passes, audit `[propext, Quot.sound]`; no errors or
  forbidden axioms. Next seek a different continuation that loads the next
  head without restoring the popped layer.
- Ran `--archive-counter-stack-targeted-branch-only` in the pinned offline Rust
  environment. All 32 cases (targets 0..3; eight selected tails) reached an
  exact target-labelled active stack endpoint in 18..29 contractions, with
  markers retained and no caps hit (maximum 1,952 leaves). Target 1 preserves
  the stored tail with observed cost `18+2*r`; targets 0, 2, and 3 prepend
  `[3]` with observed cost `21+4*r`. A fresh replay confirms these outcomes;
  they remain bounded Rust evidence except for the target-1 family formalized
  below. Details are appended to
  `search/results/b06-counter-stack-pop-2026-12-07.txt`.
- Formalized the matching-frame case: `archiveTowerStack_frame_activate_suffix_lo_exact`
  peels any positive stack and activates its archived frame in `2*r+1` steps;
  `archiveActive_towerZeroIteratorTail_reentry_lo_exact` closes the ensuing
  level-two tail in four. Their composition with count-one decrement and zero
  unfold proves `archiveActive_counter_one_towerStack_reentry_lo_exact` at
  exact cost `18+2*r`, returning to the same active stack and preserving all
  generated history plus caller suffix. Fresh pinned B06 check passed; all
  three declarations audit within `[propext, Quot.sound]`.
- Replayed the 32-case targeted Rust screen with new assertions for target 1:
  the eight selected positive tails remain unchanged and match `18+2*length`.
  All cases passed; marker retained, no step/leaf cap hit, max 1,952 leaves.
  Other targets remain bounded observations only. This is a stack-preserving
  branch into stack-growth mode, still one-way; no return to counter mode,
  general controller, or programmable machine follows. Evidence and exact
  command are recorded in the counter-stack-pop dossier. Next seek an
  intermediate controller that can leave stack growth while retaining a
  separately writable program or data state.
- Expanded the targeted probe to 56 cases, 156 candidate stacks over levels
  0..4, and an 800-step horizon. All six new target-1 zero-containing tails
  preserved their input stack; observed delay was `20+2*firstZeroIndex`, while
  positive tails retained `18+2*length`. These cases are not yet formalized.
  For the 18 zero-containing cases at targets 0, 2, and 3, no active stack
  endpoint or parsed active prefix appeared by step 800; all remained
  reducible, retained the marker, and stayed below the leaf cap (max 85,293
  leaves). This is bounded evidence only. Details are in the dossier. Next
  prove or refute the target-1 first-zero rule with arbitrary suffix, then
  investigate later active re-entry for the other targets.

## Target-1 first-zero re-entry — 2026-12-07

- Proved `archiveActive_zeroTowerStack_tail_reentry_lo_exact`: any zero tower
  layer redirects the generated tail through five iterator contractions, then
  the tail's S continuation activates the original seed in two more. It
  preserves an arbitrary suffix and audits `[propext, Quot.sound]`.
- Proved `archiveActive_counter_one_towerStack_firstZero_reentry_lo_exact`
  for arbitrary `positivePrefix`, arbitrary `rest`, and arbitrary caller
  suffix. For levels `positivePrefix ++ (0 :: rest)`, the target-1 count-one
  branch returns to the identical active stack in exactly
  `20 + 2*positivePrefix.length` contractions. Full generated history and the
  caller suffix are retained. It audits `[propext, Quot.sound]`.
- Fresh `bash scripts/check-lean.sh B06ArchiveDispatch` exited 0; the module
  audit for both declarations contains no `sorryAx`, `Lean.ofReduceBool`,
  `trustCompiler`, or errors.
- Added `--archive-counter-stack-first-zero-only`. Its pinned offline replay
  checked all 156 stack lists over levels 0..4 and length at most three,
  including exact same-stack endpoints, cost, and retained caller arguments.
  All passed; maximum endpoint size was 1,947 leaves. This is bounded
  corroboration of the arbitrary-list Lean theorem.
- The 18 zero-containing cases at targets 0, 2, and 3 remain bounded misses
  through 800 contractions, not no-return results. Next trace those
  target-specific residuals for an alternative active-state representation.

## Delayed other-target zero-layer screen — 2026-12-07

- Added `--archive-counter-stack-zero-target-delayed-only` and ran the pinned
  offline search on five zero-containing tails at targets 0, 2, and 3, with
  candidate stack levels 0..4 and length at most three.
- No active-stack endpoint appeared in 15 cases through 2,000 contractions.
  Fourteen hit the step cap; target 3 with tail `[0,3]` hit the 250,000-leaf
  guard at step 1,958 (250,008 leaves). All branches retained the marker.
- This remains bounded negative evidence. Next seek a principled alternate
  intermediate-state grammar or controller path; do not infer no return.

## Positive-count first-zero re-entry — 2026-12-07

- Generalized the target-1 first-zero theorem to every positive payload count:
  `archiveActive_counter_towerStack_firstZero_reentry_lo_exact` proves exact
  cost `6*k + 20 + 2*j` for payload count `k+1`, where the first zero layer is
  at stack index `j`. The identical stack, full generated history, and
  arbitrary caller suffix are preserved. Fresh `bash
  scripts/check-lean.sh B06ArchiveDispatch` exited 0; the declaration audits
  to `[propext, Quot.sound]`, with no forbidden axioms or errors.
- Added `--archive-counter-stack-first-zero-counts-only` and replayed all
  zero-containing stack lists over levels 0..4 and length at most three for
  counts 1..5. All 355 exact endpoints and costs passed, both caller
  arguments remained, maximum endpoint size was 3,421 leaves, and the marker
  was retained.
- This is a positive-count drain followed by stack re-entry, not a reusable
  counter update: the counter is consumed and no return edge to counter mode
  is proved. Next continue searching for a representation bridge that
  preserves separately writable state; keep other-target zero misses bounded.

## Positive foreign-frame stack branch — 2026-12-08

- Proved `archiveActive_anySeed_towerZeroIteratorTail_reentry_lo_exact`, a
  four-step relay through any archived seed, and
  `archiveActive_positive_foreignTowerStack_step_lo_exact`, which dispatches
  any positive tower stack over a frame at a different active label in
  `3+2*r` steps.
- Composed those lemmas with count-one decrement, zero-payload unfold, and
  stack application to prove
  `archiveActive_counter_one_foreignTowerStack_branch_lo_exact`. For every
  target and every positive stack, it reaches active target `target+1` with
  level `3` prepended in exactly `21+4*r` contractions, retaining all
  generated history and an arbitrary caller suffix. Fresh pinned B06 Lean
  verification passed; all three new declarations audit to
  `[propext, Quot.sound]` with no forbidden axioms or errors.
- Added `--archive-counter-stack-positive-branch-exact-only`. Its pinned
  offline replay checked 32 cases (targets 0..3; eight positive tails),
  including target 1's later stack-growth endpoint after its earlier
  same-stack return. All exact costs, endpoints, and caller arguments passed;
  maximum endpoint size was 1,952 leaves and the marker remained.
- This formalizes entry into the positive stack-growth mode across all target
  labels. The next transition still does not return to counter mode or update
  a separate register; continue probing for a reusable controller bridge.

## Arbitrary-count foreign-frame stack branch — 2026-12-08

- Generalized the exact foreign-frame stack branch to every positive initial
  payload count with `archiveActive_foreignTowerStack_countdown_branch_lo_exact`.
  It first drains the count via six-step decrements, then reaches the same
  target-indexed stack-growth endpoint. Exact total cost is
  `6*k + 21 + 4*r` for input count `k+1` and stack length `r`; generated
  history and an arbitrary caller suffix are retained. Fresh pinned B06
  verification passed; the theorem audits `[propext, Quot.sound]` with no
  forbidden axioms or errors.
- Extended `--archive-counter-stack-positive-branch-exact-only` to counts
  1..5. The pinned Rust replay passed 160 cases across targets 0..3 and eight
  positive tails. Maximum endpoint size was 3,584 leaves and the marker was
  retained.
- This is still a one-way countdown-to-stack transition. No counter remains
  to drive another instruction, and no update of a separate register or
  backward program edge is proved. Continue looking for a representation that
  reconnects the positive stack mode to a writable counter state.

## Cross-target stack-to-counter bridge screen — 2026-12-08

- Added `--archive-counter-stack-cross-target-bridge-only` to test whether
  the new target-labelled stack endpoints enter a same-label payload-counter
  grammar. It checked 16 traces: targets 0..3 crossed with starting tails
  `[]`, `[1]`, `[2]`, `[1,2]` below the proved prepended level three.
- Each trace scanned 600 LO contractions against 96 counter candidates:
  active label matched the target; counter and reset levels ranged 0..3;
  stack shapes were `[]`, `[3]`, `[1,2]`; phases A and B were included. No
  candidate hit. The 250,000-leaf guard was not reached (maximum 122,432), and
  every trace retained its marker.
- This only excludes the finite candidate grammar within the scanned prefix.
  It does not prove no transition back to counter mode. Next formulate a
  representation from the residual shape or search a broader candidate
  grammar with a specific syntactic motivation; do not simply enlarge bounds.

## Fixed-index counter grammar refinement — 2026-12-08

- Expanded the cross-target bridge probe to include the repository's existing
  fixed active-index-2 counter grammar in addition to each target-matched
  grammar. This gives 192 candidates per trace for targets 0, 2, and 3, and
  96 for target 1 where the labels coincide.
- The same 16 traces again had no counter-state hits within 600 contractions.
  No trace reached 250,000 leaves; maximum was 122,432, with every marker
  retained. This refines the bounded miss to include the known fixed-index
  A/B machine encodings, but still does not prove an obstruction.
- Next derive candidate states from the residual syntax or a controller
  invariant; avoid further horizon growth without such a structural lead.

## Source-level-parametric branch update — 2026-12-08

- Generalized the count-one cross-target branch to
  `archiveActive_counter_one_foreignTowerStack_branch_atLevel_lo_exact`.
  For source active level `outerLevel+1`, the pushed tower layer is
  `outerLevel+2`, while the target independently chooses destination label
  `target+1`. Its exact cost remains `21+4*r`, preserving generated history
  and arbitrary caller suffix. Extended this by induction to
  `archiveActive_foreignTowerStack_branch_atLevel_lo_exact` for every positive
  payload count, with total cost `6*k+21+4*r`.
- The fresh pinned B06 check completed. Both declarations audit to
  `[propext, Quot.sound]`; the log contains no errors or `sorryAx`,
  `Lean.ofReduceBool`, or `trustCompiler`. Local bootstrap also passed this
  session: Mathlib smoke `[propext]`; Rust library 114 passed, 0 failed, 12
  ignored (not a replay of inherited proofs).
- Added Rust mode `--archive-counter-stack-branch-at-level-only`. The pinned
  offline replay passed 640 exact cases over counts 1..5, source levels 0..3,
  targets 0..3, and eight positive tails. It checked exact endpoints, formula
  `6*k+21+4*r`, and retained caller suffix; maximum endpoint size was 3,976
  leaves.
- This is a stronger selected branch/update macro, but still drains its input
  count and pushes one source-level-derived stack layer. It does not preserve
  a counter for a following instruction, return to counter mode, or prove a
  reusable program-control architecture. Next derive a residual-state grammar
  for a return path using the new independent source/target parameters; avoid
  widening search bounds without a structural invariant.

## Arbitrary-frame zero-sentinel re-entry — 2026-12-08

- Generalized the zero-layer continuation to any frame level, then proved
  `archiveActive_counter_one_towerStack_firstZero_atLevel_reentry_lo_exact`
  and its arbitrary-count form
  `archiveActive_counter_towerStack_firstZero_atLevel_reentry_lo_exact`.
  The seed stack may be archived under a target frame independent of the
  source active index. If its first zero is at position `j`, the path returns
  to the same source index with the identical stack in exactly
  `6*k+20+2*j` contractions. Full generated history and caller suffix stay
  ahead of the suffix. Fresh B06 Lean check passed; the helper and both
  theorems audit to `[propext, Quot.sound]`, with no errors or forbidden
  axioms.
- Focused pinned offline Rust replay passed 5,680 cases across source levels
  0..3, target parameters 0..3 (frame labels 1..4), counts 1..5, and every
  stack of length at most three over levels 0..4 that contains zero. It
  asserted exact same-stack endpoints, costs, and suffix retention; maximum
  endpoint size was 4,157 leaves.
- Together with the source-level-parametric positive branch, this gives a
  conditional stack macro: a positive stack pushes `outerLevel+2` and can
  route to its stored target; a first-zero stack re-enters the source index
  without changing the stack. Both drain the count. This is selected-path
  stack control, not a preserved counter, repeatable arbitrary instruction,
  or complete program architecture. Next package the cases as a single
  case-split selector theorem, then seek a return that preserves a separately
  writable count or program label.

## Exhaustive stack selector theorem — 2026-12-08

- Defined `archiveTowerStackBranchCases` and proved
  `archiveTowerStackBranchCases_complete`: every finite stack is either
  all-positive or decomposes at its first zero into a positive prefix and
  arbitrary remainder.
- `archiveActive_counter_towerStack_branch_selector_lo_exact` packages the
  two transition schemas. The all-positive case reaches the stored target and
  pushes the source-derived tower layer at cost `6*k+21+4*r`; the first-zero
  case restores the source index and identical stack at cost
  `6*k+20+2*j`. Both preserve all generated history and an arbitrary caller
  suffix. Fresh pinned B06 Lean verification passed. The completeness lemma
  and selector theorem audit to `[propext, Quot.sound]`; no errors or
  forbidden axioms appear in the log.
- Unified pinned offline Rust mode `--archive-counter-stack-selector-only`
  followed the same list classifier and passed 12,480 cases: 6,800 positive
  stack routes and 5,680 first-zero routes across counts 1..5, source levels
  0..3, targets 0..3, and all stack shapes of length at most three over
  levels 0..4. Exact endpoints, costs, and marker suffixes passed; maximum
  endpoint size was 5,139 leaves.
- This closes the explicit stack-case selector on the existing two branch
  families. It still consumes the positive payload count on either route and
  does not restore counter mode or compile a reusable instruction sequence.
- Follow-on probe `--archive-counter-stack-selector-follow-on-only` started
  from the exact zero-sentinel re-entry endpoint for 112 combinations of
  source levels 0..3, targets 0..3, and seven zero-containing tails. In every
  case the first target-active state arrived at offset
  `15+4*j+2*|rest|`, where `j` is the first-zero index and `rest` follows that
  zero. Across the next 512 strict-LO steps, the bounded candidate screen
  found no same-stack return and no match among 256 A/B counter candidates
  per target; all 112 traces reached the horizon, none hit the leaf cap, the
  marker suffix remained, and the largest state had 51,487 leaves. This is a
  bounded miss, not a no-return theorem.
- Refinement of the same probe identified the target-active payload exactly
  as `B (archiveTowerStack rest frame)`, where `rest` follows the first zero
  and `frame` stores the target. The first such state arrived at the asserted
  offset `15+4*j+2*rest.length` in all 112 cases. A further bounded grammar
  check found 868 target-active B-iterate states and verified 756 consecutive
  increments, each with observed gap
  `8*(depth+index)+10+2*rest.length`, where `index=target+1`. Each of those
  increments prepended a history block of length
  `3*(depth+index)+4+rest.length`, and the prior history remained an exact
  suffix. The replay command was `nix develop --offline .#search -c cargo run
  --release --locked --manifest-path
  problems/wolfram-s-combinator/search/Cargo.toml --example
  b06_archive_dispatch -- --archive-counter-stack-selector-follow-on-only`.
  Tested remainders were `[]`, `[1]`, and `[2]`; depths were checked through
  8, with a 512-step cap and a 250,000-leaf guard. This is finite evidence
  only. A Lean transition and its exact history list remain open; proving
  that macro is the next step toward a reusable, target-preserving update.
- A provisional gap formula that omitted the remainder length failed on a
  one-layer remainder by exactly two contractions; the corrected formula
  includes `2*rest.length`. Earlier payload equality keyed only by `rest`
  also failed across targets; the surviving formula includes the target frame.

## Target-indexed stack increment refinement — 2026-12-08

- Resumed at pushed commit `acf99e2` on `agent/constructive`; no new worktree
  was created. Re-ran the pinned B06 Lean check and the updated offline Rust
  follow-on replay. `bash scripts/check-lean.sh A01Selector B06ArchiveDispatch`
  exited 0; the existing active-index-zero theorem
  `archiveActive_zero_BPower_indexed_transition_lo_exact` audits to
  `[propext, Classical.choice, Quot.sound]`. Its log has no `sorryAx`,
  `Lean.ofReduceBool`, `trustCompiler`, or errors. The Rust command exited 0
  with 224 cases, 224 first-target hits, 1,736 target-active B-stack hits and
  1,512 consecutive transitions; no leaf caps, all 224 traces reached the
  512-step horizon, maximum state 51,620 leaves, marker retained.
- Broadened tails put zeros both before and after positive layers. For each
  tail, let `j` be the first zero, `rest` the suffix after it, and
  `active_rest` the suffix after the last zero in `rest` (or all of `rest` if
  there is no later zero). The first target-active payload was exactly
  `B (archiveTowerStack active_rest (archiveFrame (target+1)))`. Its entry
  delay from the same-stack re-entry was `15 + 4*j + sum(rest weights)`,
  where each zero weighs 7 and each positive layer weighs 2, across all 224
  cases. Intervening zero-delimited segments contribute time but are absent
  from the residual payload.
- For target index `i=target+1`, active positive suffix length `L`, and
  previous B-depth `d`, consecutive states in the target-active grammar had
  contraction gap `8*(d+i)+10+2*L` and history-length increment
  `3*d+3*i+4+L`. Each old history remained an exact suffix. This suggests a
  generalization to `archiveActive i (bIter d
  (archiveTowerStack levels (archiveFrame i)))`, with a retained block of
  length `3*d+3*i+4+levels.length`; the bounded replay did not recover the
  block's exact terms and proves no such Lean theorem. The existing queue
  bridge is specialized to `archiveFrame 0`, so it does not directly prove
  this target-indexed statement.
- Evidence dossier:
  `search/results/b06-target-indexed-stack-increment-2026-12-08.txt`. Next
  isolate the local transition at active index one with empty stack and
  derive its exact history list from LO residuals. Then seek induction on
  active index and positive stack length. Counter-mode return and independent
  state remain open.
- A focused diagnostic at active index 1, source depth 1, and empty positive
  suffix tested the direct relay-block extension: replace the seed by
  `T_(i+1) current`, use `T_i current` in each generated term, and extend the
  relay range by `i`. It matched history entries 0..6, then failed at entry 7.
  The actual entry is `T_1 x (T_0 x seed)`; the candidate is
  `T_1 x ((B x) (B x) seed)`. The replay still exits 0 and prints this
  bounded candidate miss without asserting the false block. The new dossier
  records the evidence. The extra terminal records need a separate schema;
  do not generalize `archiveBPowerHistoryBlock` by merely extending its relay
  range.
- Followed the entry-7 mismatch with a narrowly bounded screen against the
  existing `terminalRuntimeRecord` constructor: terminal indices 1..4 and
  both parameters selected from `frame`, `current`, `next`, indexed seed,
  and `B current`, at every contiguous triple position in the 10-entry
  block. No triple matched. This does not refute the terminal recurrence
  with different parameters or a different block placement; it means the
  extra records are not obtained by this direct component substitution.
  The 224-case Rust replay still exits 0 with the same aggregate. Next derive
  the full three-term residual from the concrete LO path, rather than widening
  this finite parameter screen.
- Captured the complete local transition from the target-active state at
  offset 15 (index 1, depth 1, empty positive suffix) to depth 2 at offset 41.
  It is exactly 26 LO contractions. Every redex address is on the left spine,
  with successive lengths
  `18,17,18,17,19,18,19,18,21,21,20,21,20,22,21,22,21,24,23,24,23,25,24,25,24,27`.
  The first two are the generic positive-active-iterator exposure; the last
  contracts stored `archiveFrame 1` on `B x` and reaches the next active
  B-depth. The full 224-trace replay passed again. The exact path remains Rust
  evidence only; next split its middle 23 contractions into reusable
  suffix-preserving Lean macros.

- Continued the local history investigation with two direct
  `archiveQueueTowerPairCycleBlock`-shaped candidates for the smallest target
  case (`i=1`, `d=1`, empty positive suffix), at queue index/depth `(0,1)` and
  `(1,0)`. Both screens returned `matches=false`. This is a narrow negative
  result: neither queue block is the exact 10-entry target history prefix as
  constructed; it does not rule out a differently parameterized or composed
  queue macro. The 224-case replay exited 0 with the prior aggregate intact.
  Next recover the history prefix from the captured 26-step LO residual and
  factor its middle contractions into Lean lemmas.

## Indexed B-power history schema — 2026-12-08

- Recovered a candidate exact block for positive active index `i` and
  B-depth `d`. It begins with `T_(i+1) (B^d (archiveFrame i))`, appends
  ordinary relay triples for levels `0..d`, then terminal relay triples for
  levels `1..i`. The Lean definitions
  `archiveIndexedBPowerHistoryEntry`, `archiveIndexedBPowerTerminalEntry`,
  and `archiveIndexedBPowerHistoryBlock` encode this list and prove its length
  is `3*d+3*i+4`.
- The pinned offline Rust screen
  `--archive-target-indexed-history-screen-only` passed 25 cases over
  `i,d=1..5`. It checked the indexed active endpoint after exactly
  `8*(d+i)+10` strict-LO contractions, term-by-term history equality, and
  caller-suffix retention. The previous candidate screens were narrow
  direct queue-block misses; this hybrid list matches all tested cases.
- Fresh `bash scripts/check-lean.sh A01Selector B06ArchiveDispatch` exited 0.
  `archiveIndexedBPowerHistoryBlock_length` audits to `[propext, Quot.sound]`;
  no errors or forbidden axioms were found. The result remains a candidate
  history lemma plus bounded Rust evidence: no suffix-preserving general LO
  transition proof has yet been established. Next factor the indexed active
  path so the ordinary countdown relays and the additional terminal relays
  compose from exact Lean macros.

## Indexed transition residual decomposition — 2026-12-08

- Added `archiveActive_positive_iterator_suffix_lo_exact`, a reusable exact
  two-contraction Lean lemma exposing the positive active iterator while
  preserving an arbitrary caller suffix. Fresh
  `bash scripts/check-lean.sh A01Selector B06ArchiveDispatch` exited 0; the
  theorem audits to `[propext, Quot.sound]`, with no forbidden axioms or
  errors.
- Replayed `--archive-target-indexed-history-screen-only` offline. All 25
  indexed cases (`i,d=1..5`) again matched the exact endpoint, candidate
  history block, and caller suffix at cost `8*(d+i)+10`.
- Captured compact LO checkpoints at offsets 23, 31, 39, and 41 for the
  smallest transition (`i=1,d=1`). The 26 contractions split into the exact
  two-step iterator exposure, three eight-step relay-shaped portions, then
  the target-frame activation. At offset 23, the dispatcher prefix is
  `S S current indexed_seed`; offset 41 reaches the next indexed B-depth.
  These are residual diagnostics only; the middle relay portions and their
  terminal history entries are not yet factored as Lean lemmas.
- Next derive suffix-preserving macros for those residuals, compose the
  indexed transition, and generalize by active index and depth. No general
  transition theorem or controllable update has been established.
- Tested direct reuse of `archiveQueue_cell_dispatch_prefix_lo_exact` as the
  middle macro. Its proof needs the seed to be exactly `tower 1 x` so that the
  second continuation exposes `tower 1 x cell`; the positive indexed source
  instead supplies `tower (i+1) payload`. Added and verified
  `archiveActive_positive_indexed_seed_ne_tower_one_seed`, using the exact
  tower leaf formula to prove these seed terms differ for every `i>0`. Thus
  direct substitution into this queue dispatcher is structurally impossible;
  a new indexed-seed prelude must account for the additional terminal records.
- Screened every state in the `i=d=1` 26-step corridor against the existing
  `terminal_positive_macro_state` schema, trying remaining layer 0..4 and
  both parameters independently selected from frame, current/next B-depth,
  indexed seed, and `B current`. The pinned Rust mode checked 3,125 state
  instantiations and found no exact state match; all 25 indexed endpoint and
  history cases still passed. This excludes only those direct substitutions.
  Next derive the terminal prelude from the actual indexed-seed residual.
- Added `archiveTerminalSeedCell_positive_expand_lo_exact`: for arbitrary
  seed `s`, the cell `tower (k+1) (B x) s` reaches
  `s (tower k (B x) s) (x s (tower k (B x) s))` in exactly four LO steps,
  preserving any suffix. Fresh targeted Lean verification passed; the theorem
  audits to `[propext, Quot.sound]`. This generalizes the inner terminal-cell
  expansion but is not yet composed with the indexed transition.
- Composed that result into
  `archiveIndexedBPowerTerminalEntry_layer_lo_exact`: each positive terminal
  level emits the exact three-term indexed terminal entry in eight LO steps.
  `archiveIndexedBPowerTerminalCountdown_lo_exact` composes levels `i..1` in
  `8*i` steps and proves the complete terminal suffix of the candidate block
  in LO order. Both audit to `[propext, Classical.choice, Quot.sound]`; the
  fresh targeted Lean check passed with no errors or forbidden axioms.
- Searched the whole `i=d=1` corridor for the layer source as a subterm,
  trying 1,200 exact candidates over levels 1..4 and frame/current/next with
  indexed-seed, current, next, or `tower 2 a` seeds. The only match was at
  offset 41, where it is the next active endpoint itself. Thus the new
  countdown is a verified exact submacro for the candidate records, but the
  current 26-step transition does not expose it directly under this bounded
  parameter grammar. Next derive the contextual prelude that creates those
  records in the actual transition.

## Evening verification refresh and residual refinement — 2026-12-08

- Resumed the existing `stellix-constructive` worktree on
  `agent/constructive`; no worktree was created. Fresh pinned
  `bash scripts/check-lean.sh A01Selector B06ArchiveDispatch` completed with
  exit 0 using the session's local permissions. The terminal seed expansion
  audits to `[propext, Quot.sound]`; the indexed terminal layer and countdown
  audit to `[propext, Classical.choice, Quot.sound]`. The B06 audit log has no
  `sorryAx`, `Lean.ofReduceBool`, `trustCompiler`, or errors. Existing Lean
  linter warnings remain.
- Replayed the pinned offline
  `--archive-target-indexed-history-screen-only` mode: all 25 cases
  (`i,d=1..5`) again matched endpoint, exact candidate history, cost, and
  caller suffix. The 1,200-candidate subterm screen still has one match, only
  the next active endpoint at offset 41. Existing Rust warnings are an
  unused `n` and dead `frontier_side`.
- Enriched the local trace labels for the exact index-one/depth-one transition.
  At offset 23, the suffix already contains the terminal triple at level 1:
  `tower 1 current relay`, `frame relay generated`, `frame indexed_seed relay`,
  where `relay = tower 0 current indexed_seed` and
  `generated = tower 1 current relay`. The same triple remains in the suffix
  at offsets 31 and 39. This explains where the terminal records are assembled
  in the actual path, though it is not yet an exact Lean composition theorem.
- The next proof target is the eight-contraction contextual prelude that
  creates this level-`i` terminal triple, followed by the already proved
  `8*(i-1)` countdown on the resulting relay. Then factor the ordinary
  history-producing residual and compose the full indexed transition. This
  local next-step note is superseded by the following section; the control
  return question remains open.

## Positive-index B-power transition — 2026-12-08

- Proved `archiveActive_indexed_terminal_prelude_lo_exact`: for every `i>0`,
  active payload `B^(m+1) (archiveFrame i)`, and caller suffix, the first
  eight contractions emit terminal relay entry `i` and leave the exact
  level-`i-1` seed relay. Composed the existing countdown into
  `archiveActive_indexed_terminal_suffix_lo_exact`, which emits the entire
  terminal suffix in exactly `8*i` contractions.
- Generalized the six-step queue-cell dispatcher to seed `tower (i+1) x`,
  proved arbitrary-base indexed-cell decrement and countdown lemmas with
  exact ordinary relay entries, and proved the seven-step indexed terminal
  seed re-entry.
- Composed these pieces in
  `archiveActive_positive_BPower_indexed_transition_lo_exact`. For every
  `i>0`, `n=m+1>=1`, it proves the exact transition
  `archiveActive i (B^n (archiveFrame i)) ->
  archiveActive i (B^(n+1) (archiveFrame i))`, with cost `8*(n+i)+10`,
  history block `archiveIndexedBPowerHistoryBlock i n` of length
  `3*n+3*i+4`, and arbitrary suffix preserved. The B06 audit reports
  `[propext, Classical.choice, Quot.sound]` for the composed transition and
  no forbidden axioms or errors.
- Replayed the pinned offline indexed-history Rust screen: all 25 tested
  `(i,n)` cases for 1..5 matched the exact endpoint, history list, cost, and
  suffix. This is independent bounded corroboration of the new theorem.
- This establishes an indexed increment orbit, not a controllable update:
  no decrement or return from this B-power family to counter mode is proved.
  Next test whether the new exact transitions can join the existing decrement
  and branch macros into one repeatable state grammar; otherwise record the
  precise state-boundary obstruction.

## Positive stack-tail increment refinement — 2026-12-08

- Generalized the positive-index transition from the empty tower-stack tail
  to any finite positive tower stack over `archiveFrame i`. The theorem
  `archiveActive_positive_BPower_stack_transition_lo_exact` advances the
  B-depth by one, preserves the stack and arbitrary caller suffix, and has
  exact cost `8*n + 8*i + 10 + 2*levels.length`. The prepended history has
  length `3*n + 3*i + 4 + levels.length`.
- Fresh `bash scripts/check-lean.sh B06ArchiveDispatch` exited 0. The generic
  queue seed return audits to `[propext, Quot.sound]`; the composed stack
  transition audits to `[propext, Classical.choice, Quot.sound]`. No forbidden
  axioms or errors were reported; existing linter warnings remain.
- The target-active stack-selector replay exited 0: 224 cases, 1,512
  stack transitions, 1,736 tower-stack hits, 224 target hits, no leaf caps,
  and no counter-bridge hits. The observed cost gap was
  `8*(depth+target+1)+10+2*active_rest.length`; history deltas were
  `3*depth+3*target+7+active_rest.length`. This supports the generalized
  stack-tail formula on the bounded cases but does not supply a counter
  bridge. The separate indexed screen remains 25/25 for indices and depths
  1..5.
- This proves stack-preserving B-depth increment only. It does not return to
  counter mode or establish an independently writable state. Continue by
  composing with the existing decrement/selector route, or record the exact
  boundary where their residual states fail to join.

## Finite stack-tail orbit and counter-boundary audit — 2026-12-09

- Proved `archiveActive_positive_BPower_stack_orbit_lo_exact`: for every
  positive active index, positive tower stack, initial depth `m+1`, and finite
  `rounds`, the B-depth reaches `m+rounds+1` with exact cost
  `4*rounds^2 + (8*m+8*i+14+2*levels.length)*rounds`. Every per-depth history
  block is retained in LO order ahead of the caller suffix. The B06 check
  passed; the theorem audits to `[propext, Classical.choice, Quot.sound]`.
- Proved `archiveActive_positive_BPower_stack_ne_archivePayload`. At every
  positive B-depth, the B-power stack payload has spine arity 2, while every
  `archivePayload` counter state has arity 4. Thus no finite B-power orbit
  endpoint is directly the source encoding of the existing payload-counter
  decrement theorem. This exact endpoint mismatch does not exclude an
  intermediate conversion path or a different shared encoding.
- Fresh pinned bootstrap passed (Lean Mathlib smoke and Rust: 114 passed,
  0 failed, 12 ignored). Fresh
  `bash scripts/check-lean.sh A01Selector B06ArchiveDispatch` passed before
  the new theorems; focused `bash scripts/check-lean.sh B06ArchiveDispatch`
  passed after them. No forbidden axioms or errors; existing linter warnings
  remain.
- Offline Rust replay
  `--archive-counter-stack-selector-follow-on-only` exited 0: 224 cases,
  1,512 B-stack transitions matched consecutive depth, exact delay and
  history delta; 224 first target hits; 1,736 tower-stack hits; no leaf caps.
  The bounded scan found no counter-bridge hits in its 512-step horizon.
- Next derive a real LO conversion/handoff from a B-power active state to a
  counter or shared update grammar, or prove a stronger invariant that rules
  out the candidate handoffs. Do not treat endpoint arity mismatch or bounded
  horizon misses as a global no-return theorem.

## First-zero handoff trace refinement — 2026-12-09

- Extended the existing focused Rust trace to print the entire first
  zero-stack follow-on corridor (offsets 1..41) and state snapshots at offset
  15. Pinned offline command
  `nix develop --offline .#search -c cargo run --release --locked
  --manifest-path problems/wolfram-s-combinator/search/Cargo.toml --example
  b06_archive_dispatch -- --archive-target-indexed-history-screen-only`
  exited 0; the existing indexed-history assertions remained 25/25.
- For the smallest case, after the proved first-zero re-entry to
  `archiveActive 1 (archiveTowerStack [0] (archiveFrame 1))`, the next 15
  strict-LO contractions reach the target-active depth-one B-power state.
  All 15 redex addresses are on the left spine. The same run then continues
  through offsets 16..41 to depth two, composing with the now-proved indexed
  B-power increment at the endpoint level in this concrete case.
- This isolates a concrete re-entry-to-growth handoff candidate, but the
  15-step segment is only Rust evidence and its full parameterized Lean
  history theorem is still missing. For the subsequent depth-one-to-two
  increment, the bounded hybrid history candidate matches; the standalone
  indexed-history block still differs at its eighth entry. Next prove the 15-step
  first-zero handoff for the smallest case, then generalize over target and
  the suffix after the last zero. This is a counter-to-growth handoff, not a
  return operation or independent register update.

## First-zero history suffix check — 2026-12-09

- Strengthened `--archive-target-indexed-history-screen-only` at the smallest
  first-zero case (`outer_level=0`, target 0, stack `[0]`): the first active
  depth-one B-power state must retain the entire history suffix from the
  first-zero re-entry and prepend exactly six entries. The focused offline
  Rust run passed; it printed all six entries, and the indexed screen remained
  25/25. The six-entry assertion is concrete trace evidence, not yet a Lean
  theorem for the 15-step corridor.
- The local diff is scoped to this Rust assertion and checkpoint. Continue
  from the first five contractions (positive iterator suffix, then zero-queue
  dispatch) and factor the remaining ten contractions into exact
  suffix-preserving Lean lemmas before generalizing.

## Formal first-zero queue boundary — 2026-12-09

- Added `archiveActive_firstZero_stack_queue_prefix_lo_exact`. For arbitrary
  `x` and caller suffix, it proves the exact five-contraction prefix from
  `archiveActive 1 (tower 0 x)` to the residual queue state, preserving the
  generated queue cell, its continuation argument, and the complete caller
  suffix.
- Fresh `bash scripts/check-lean.sh B06ArchiveDispatch` compiled the module.
  The new theorem audits to `[propext, Quot.sound]`; its log has no errors,
  `sorryAx`, `Lean.ofReduceBool`, or `trustCompiler`. Existing linter warnings
  remain. `git diff --check` passed.
- Compared the theorem's five-step endpoint directly with the target-indexed
  Rust trace at offset 5; the full state, including old suffix, generated
  history, and both queued arguments, matched exactly. The same pinned offline
  run retained the 25/25 indexed-history result. Diagnostic-only trace edits
  were removed after the comparison.
- Made that correspondence a permanent assertion in the focused Rust probe;
  the pinned offline mode passed again with the new exact residual check and
  all 25 indexed cases matching.
- The ten-step continuation and six-entry history update are proved in the
  following checkpoint; the remaining gap is generalization beyond the
  single-level stack.

## Exact first-zero re-entry-to-growth handoff — 2026-12-09

- Proved `archiveActive_firstZero_stack_queue_return_lo_exact`: the explicit
  noncanonical queue residual returns in ten contractions to the selected
  frame's active `B` state. Its six-entry suffix block is retained in order
  ahead of any caller arguments.
- Composed the five-step queue prefix and ten-step return in
  `archiveActive_firstZero_stack_handoff_lo_exact`. For every frame level and
  arbitrary caller suffix, `archiveActive 1 (tower 0 frame)` reaches
  `archiveActive frameLevel (B frame)` in exactly 15 LO contractions. The
  history list is explicit: `seed`, `nextCell`, `branch`, `middle`, `other`,
  and `tail` as defined in the theorem. Both declarations audit to
  `[propext, Quot.sound]`.
- Fresh `bash scripts/check-lean.sh B06ArchiveDispatch` compiled the theorem
  with no errors or forbidden axioms. The offline focused Rust replay now
  asserts the offset-five residual and compares all six offset-fifteen history
  entries against the Lean block; it passed, as did all 25 indexed-history
  cases. Existing unused-variable/dead-code Rust warnings remain.
- The formal handoff currently covers the single-level stack `[0]`. Next
  generalize it across the zero layer's remaining stack, including later zero
  layers and the exact `15 + 4*first_zero + rest_cost` continuation, then
  compose that route with the existing indexed B-depth increment and control
  branch macros. This still does not establish a repeatable register update.

## Count-one to depth-two composite — 2026-12-09

- Added `archiveActive_counter_one_to_BPower_two_handoff_lo_exact`. For the
  smallest count-one payload with stack `[0]`, it composes the 20-step
  counter drain/re-entry, the 15-step first-zero handoff, and the 26-step
  indexed B-depth increment into one exact 61-contraction path to depth two.
  The theorem retains the entry history, six handoff records, ten indexed
  growth records, and arbitrary caller suffix in the correct order. Its audit
  is `[propext, Classical.choice, Quot.sound]`; the B06 check log has no
  errors or forbidden axioms.
- The selector/follow-on Rust replay passed with the new assertion that the
  smallest case reaches depth two after `entry_cost + offset = 61`. Across
  224 cases it found 224 first-target hits and 1,512 consecutive B-stack
  transitions, with zero leaf caps and max 51,620 leaves. The hybrid bounded
  history block matched for the smallest depth-one increment. Existing
  warnings remain.
- This is a one-way selected macro into the B-growth orbit, not a reusable
  increment/decrement pair or independently writable register. Continue by
  generalizing the first-zero handoff over the remaining stack and then test
  whether a genuine return to counter mode exists.

## Positive-stack first-zero handoff — 2026-12-09

- Generalized the 15-step first-zero queue handoff over any positive stack
  suffix. `archiveActive_firstZero_positiveStack_queue_return_lo_exact`
  proves the exact `10 + 2*r` queue return, and
  `archiveActive_firstZero_positiveStack_handoff_lo_exact` composes the
  five-step prefix for `15 + 2*r`, preserving the stack-peeling history,
  six handoff records, and caller suffix. Both audit to
  `[propext, Quot.sound]`.
- Added `archiveActive_counter_one_positiveStack_to_BPower_two_lo_exact`:
  count-one entry, generalized handoff, and indexed B-depth increment compose
  into `61 + 8*target + 4*r` steps, with the full history blocks in LO order.
  It audits to `[propext, Classical.choice, Quot.sound]`.
- Fresh `bash scripts/check-lean.sh B06ArchiveDispatch` passed. The log has
  no errors, `sorryAx`, `Lean.ofReduceBool`, or `trustCompiler`.
- Extended the focused Rust follow-on probe with positive suffixes `[0,2]`
  and `[0,1,2]`. Fixed its expected history construction to use the remaining
  stack in the handoff records, matching the Lean theorem. The full offline
  selector/follow-on replay passed: 256 cases, 256 first-target hits, 1,728
  consecutive B-stack transitions, no leaf caps, max 56,861 leaves; no
  counter-bridge hits were found within the bounded 512-step horizon.
  `git diff --check` passed. Existing Rust unused-variable/dead-code warnings
  remain.
- This proves the generalized route only when levels following the first
  zero are positive. Later zero wrappers, a return from stack growth to
  counter mode, and a repeatable update mechanism remain open.

## Zero inside the post-zero suffix — 2026-12-09

- Isolated the smallest unresolved suffix case `[0,0]` in the existing Rust
  follow-on replay. From the active stack state reached after the count-one
  entry macro, strict LO reaches the target-indexed B state at offset 22,
  matching the observed `15 + 7` cost. It prepends nine history entries and
  retains the prior entry history.
- Snapshots at offsets 7 and 15 are not `archiveActive` states; therefore this
  path does not split as a simple composition through an intermediate active
  state. The seven-step zero-layer contribution must be factored inside the
  nonactive queue handoff. The Rust replay is bounded evidence for this case,
  not a Lean proof or a general zero-suffix theorem.
- Next derive the exact nine-entry block and a suffix-preserving zero-layer
  queue-return lemma; then compose by induction over zero and positive
  segments. This trace added no persistent Lean or Rust source changes; its
  checkpoint is pushed at `82c02a5`.
- Follow-up residual screen: immediately before the seven-step contribution,
  the 21-argument LO spine starts with `B B frame`. A direct subterm search
  found no `A (A frame) (B (A (A frame)))` zero-iterator call, so the existing
  `tower_zero_iterator_suffix` lemma cannot be inserted by direct matching at
  that boundary. The residual screen used the same isolated `[0,0]` Rust
  trace; it did not change the source. Next factor the actual contextual
  `B B frame` corridor and recover the nine-entry history from its redexes.
- Pushing this checkpoint failed with `Recv failure: Connection reset by
  peer`. Local HEAD is `8ba69ed70a32c18e24e9715fbf6c4822f86c32ff`; the
  available `origin/agent/constructive` tracking ref remains
  `82c02a5562ae434c7944cced359edcbedf31fd39`. Remote persistence is pending
  connectivity recovery; no repeated network polling was attempted.

## Contextual zero-tail continuation — 2026-12-10

- Resumed the existing `stellix-constructive` worktree on
  `agent/constructive`; no new worktree was created. The required
  `bash scripts/agent-bootstrap.sh constructive` passed: Mathlib smoke
  `[propext]`, Rust library smoke 114 passed, 0 failed, 12 ignored. A fresh
  `bash scripts/check-lean.sh A01Selector B06ArchiveDispatch` also passed on
  the committed baseline. The `[0,0]` queue
  residual can be factored through the five-step zero iterator on
  `frame (B x)`, two S-continuation contractions, and one frame activation.
  This accounts for the seven extra contractions and three additional
  history entries observed in the bounded trace. An initial formalization had
  an endpoint/source mismatch; writing the inner state directly as
  `tower 0 frame` aligned the composition.
- Added `archiveActive_firstZero_zeroTail_queue_return_lo_exact`: the
  contextual queue return is exactly 17 steps and prepends the explicit
  nine-entry history block. Composed it with the five-step queue prefix in
  `archiveActive_firstZero_zeroTail_stack_handoff_lo_exact`, proving the
  exact 22-step `[0,0]` handoff with arbitrary caller suffix.
- Added `archiveActive_counter_one_zeroTail_to_BPower_two_lo_exact`, which
  composes the existing 20-step count-one re-entry, the 22-step zero-tail
  handoff, and the 26-step indexed B-depth increment. It proves a 68-step
  path from the count-one `[0,0]` stack state to B-depth two, preserving all
  history segments and the caller suffix. Fresh `bash
  scripts/check-lean.sh B06ArchiveDispatch` passed; the two handoff theorems
  audit to `[propext, Quot.sound]`, and the composite audits to
  `[propext, Classical.choice, Quot.sound]`. No errors or forbidden axioms
  were reported.
- The new focused offline Rust mode
  `--archive-two-zero-handoff-only` passed its exact nine-entry history,
  offset-five residual, 68-step combined route, and indexed growth-block
  assertions for the isolated `[0,0]` case. It scanned 512 follow-on steps,
  found eight tower-stack states and seven consecutive B-depth transitions,
  had no leaf cap, and retained the caller marker; maximum observed state
  size was 32,797 leaves. This replay is bounded corroboration of the Lean
  results.
- The result covers one zero in the post-zero suffix. Arbitrary later zero
  runs and positive/zero mixtures remain open, as do a return from B-growth
  to counter mode and a repeatable controllable update.
- Added a single-case `--archive-three-zero-trace-only` probe for stack
  `[0,0,0]`. The bounded replay confirms the predicted first target at offset
  29, preserves the entry history and caller marker, and observes exactly 12
  new handoff records (`6 + 3*2`). It continues through 512 steps with eight
  tower-stack hits, seven consecutive B-depth transitions, no leaf cap, and
  maximum state size 32,830 leaves. This is diagnostic Rust evidence; the
  12-entry block does not yet have a parameterized Lean proof.
- Next factor the nested contextual queue residual responsible for the
  second post-zero zero and prove its recursive history order. Then generalize
  over finite zero/positive suffixes without promoting bounded traces. The
  counter-mode return and a repeatable controllable update remain open.

## Recursive all-zero callback — 2026-12-10

- Resumed the existing branch and worktree; no new worktree was created.
  Fixed the unfinished count-one composite proof and freshly ran
  `bash scripts/check-lean.sh B06ArchiveDispatch` with host permissions; it
  exited 0. The callback, zero-stack queue return, zero-stack handoff, and
  count-one composite audit to `[propext, Quot.sound]` for the handoff pieces
  and `[propext, Classical.choice, Quot.sound]` for the composite. The log
  contains no errors, `sorryAx`, `Lean.ofReduceBool`, or `trustCompiler`.
- `archiveZeroStack_callback_lo_exact` proves the recursive callback for any
  number `n` of zero wrappers: exactly `7*n+1` contractions, the recursive
  history in LO order, and any caller suffix preserved.
  `archiveActive_firstZero_zeroStack_queue_return_lo_exact` and
  `archiveActive_firstZero_zeroStack_handoff_lo_exact` compose that callback
  with the queue prefix, at costs `10+7*n` and `15+7*n` respectively.
  `archiveActive_counter_one_zeroStack_to_BPower_two_lo_exact` composes
  count-one entry, that generalized handoff, and the indexed B-depth
  increment into `61+7*n` contractions, preserving each history segment and
  an arbitrary suffix.
- Replayed the focused Rust command
  `nix develop .#search -c cargo run --release --locked --manifest-path
  problems/wolfram-s-combinator/search/Cargo.toml --example
  b06_archive_dispatch -- --archive-three-zero-trace-only` with host
  permissions. It passed: first target at offset 29, the expected 12 handoff
  records, caller marker retained, 512-step horizon, eight stack hits, seven
  consecutive B-depth transitions, no leaf caps, and max 32,830 leaves.
  This remains bounded corroboration; the parameterized Lean theorem supplies
  the all-zero callback/handoff result.
- The all-zero suffix case is now formalized for every finite length.
  Arbitrary mixtures of zeros and positive levels, return from B-growth to
  counter mode, and a repeatable controllable update remain open.

## Mixed zero/positive suffix probe — 2026-12-10

- Extended the focused Rust follow-on mode to enumerate every mixed level list
  of length 1 through 3 over `{0,1,2}` (22 cases). Each case checks the exact
  first target-active payload and offset, preserves the full entry-history
  suffix and caller marker, and checks the candidate new-history length.
- All 22 cases passed. From the active stack state, the candidate delay is
  `15 + 4*j + sum(rest_cost)`, where `j` is the first-zero position and the
  post-zero levels cost seven for each zero and two for each positive level.
  The target payload is `B` applied to the trailing positive suffix after the
  last zero. New history length is `6 + 3*z + p + 2*j`, with `z,p` counting
  zero and positive levels after the first zero. The trace then contains 154
  consecutive indexed B-depth transitions across the cases; there were no
  leaf caps, max 48,562 leaves, markers were retained, and no same-stack or
  payload-counter bridge appeared within 512 contractions. Exact command and
  limitations are in
  `problems/wolfram-s-combinator/search/results/b06-mixed-zero-handoff-2026-12-10.txt`.
- This gives a sharper finite statement of the mixed-tail handoff but does
  not yet prove its parameterized history list. Next factor the LO callback
  over mixed zero/positive levels into reusable suffix-preserving Lean lemmas,
  then use that bridge to continue the counter-return/control investigation.
- Proved the `zero^n ++ positiveLevels` subfamily. New suffix-preserving
  declarations are `archiveZeroPrefix_positiveStack_callback_lo_exact`,
  `archiveActive_firstZero_zeroPrefix_positiveStack_queue_return_lo_exact`,
  and `archiveActive_firstZero_zeroPrefix_positiveStack_handoff_lo_exact`,
  with costs `7*n+2*r+1`, `10+7*n+2*r`, and `15+7*n+2*r`. The composed
  `archiveActive_counter_one_zeroPrefix_positiveStack_to_BPower_two_lo_exact`
  reaches B-depth two at exact cost `61+8*target+7*n+4*r`. Fresh B06 Lean
  check exited 0; callback/handoff audit `[propext, Quot.sound]`, composite
  audit `[propext, Classical.choice, Quot.sound]`, with no errors or forbidden
  axioms.
- Reran the mixed Rust mode with exact depth-two cost assertions. It passed
  22 mixed lists of length at most three over `{0,1,2}`; 154 indexed
  transitions, 48,562 maximum leaves, no caps, and caller markers retained.
  Interleavings remain bounded evidence only. Continue by formalizing the
  positive/zero interleaving callback, then seek a return path from B-growth
  to a reusable counter/control state; no such return was observed in the
  bounded 512-step scans.

## Evening resume and verification — 2026-12-10

- Resumed the existing worktree on `agent/constructive` at `8200803`; the
  branch was in sync with its tracking ref. No new worktree was created.
- Re-ran `bash scripts/check-lean.sh B06ArchiveDispatch` with the refreshed
  session permissions; it exited 0 and compiled the full module. Existing
  declaration audits remain as recorded above; this replay did not add a new
  theorem.
- Re-ran the focused
  `--archive-mixed-zero-history-only` Rust mode. All 22 cases passed, with 154
  consecutive indexed transitions, no leaf caps, max 48,562 leaves, and the
  caller marker retained. The existing unused-variable and dead-code warnings
  remain. This is a replay of the bounded evidence already recorded in the
  mixed-handoff result file.
- A first attempt to encode a general callback exposed the contextual seed
  constraint: the seven-step zero-layer reduction applies when its seed is
  `B` of that exact stack. A positive layer before a later zero changes that
  stack context, so the simple layerwise recurrence does not compose. The
  unfinished definitions were removed; arbitrary positive/zero interleavings
  remain unproved. Next isolate a contextual zero-layer lemma that carries the
  residual positive prefix through the handoff. The B-growth return and
  repeatable controllable update remain open.

## Mixed contextual residual trace — 2026-12-10

- Instrumented the existing focused Rust mode to print the `[0,1,0]` LO
  redexes and boundary spine states. Added an exact structural assertion that
  after offset 16 the first three spine arguments are `B, B, frame`.
- A fresh run passed all 22 mixed cases: 154 consecutive indexed transitions,
  no leaf caps, max 48,562 leaves, and caller marker retained. For `[0,1,0]`,
  the handoff is observed at offset 24: the known five-step first-zero prefix
  and nine-step queue return reach offset 14; one positive iterator takes two
  steps to offset 16; an eight-step contextual zero continuation activates the
  target. The replay prints redex addresses for those final eight steps.
- This narrows the next formal target to a suffix-preserving eight-step path
  from the `B B frame` spine residual. The generic zero iterator theorem does
  not match that context directly, so no Lean theorem is claimed for this
  interleaving. See the expanded bounded trace in
  `search/results/b06-mixed-zero-handoff-2026-12-10.txt` and the reusable trace
  mode in `search/examples/b06_archive_dispatch.rs`. Counter-mode return and a
  repeatable controllable update remain open.

## Positive run followed by zero — 2026-12-10

- Formalized the traced contextual callback as
  `archiveZeroContext_Bouter_frame_activate_lo_exact`: for any outer term and
  suffix, five zero-iterator steps, two outer-B continuations, and one frame
  activation produce the three callback history records.
- Generalized the composition to any finite all-positive run `levels` above a
  zero. Queue return and handoff cost `17+2*r` and `22+2*r`, where
  `r=levels.length`. The composite
  `archiveActive_counter_one_positiveZero_to_BPower_two_lo_exact` proves that
  full stack `[0] ++ levels ++ [0]` reaches B-depth two in
  `68+8*target+2*r` contractions, preserving entry, handoff, growth histories,
  and caller suffix.
- Fresh `bash scripts/check-lean.sh B06ArchiveDispatch` exited 0. The callback,
  queue-return, and handoff audits are `[propext, Quot.sound]`; the composite
  audits to `[propext, Classical.choice, Quot.sound]`. No errors or forbidden
  axioms appear in the log. The focused Rust replay passed its matching
  exact-cost assertion for `[0,1,0]` and all 23 cases, including `[0,1,2,0]`,
  with 161 indexed transitions, no caps, max 48,562 leaves, and marker
  retained.
- Longer alternating positive/zero segments still need recursive contextual
  callbacks. Next generalize across those segments, then continue testing
  whether B-growth can return to counter mode. A repeatable controllable
  update remains unproved.

## Length-four mixed-tail probes — 2026-12-10

- Expanded `--archive-mixed-zero-history-only` to enumerate every mixed list
  of lengths 1–4 over `{0,1,2}` (at least one zero and one positive). All 86
  cases matched the candidate exact first-target offsets, payloads, and
  history counts; each retained entry history and caller marker.
- The focused run recorded 86 first-target hits, 688 B-stack hits, and 602
  consecutive indexed transitions, with no caps and max 55,749 leaves. The
  bounded 512-step continuation found no same-stack return or payload-counter
  bridge. Existing unused-variable/dead-code Rust warnings remain.
- These cases sharpen the recursive contextual-callback target but are
  bounded evidence only. No all-interleavings Lean theorem or reusable
  controllable state update has been established. Next derive the callback
  recursion across multiple positive/zero runs, then compose it with a
  nontrivial state update.

## Mixed callback proof checkpoint — 2026-12-10

- Proved `archiveMixedStack_callback_lo_exact` for arbitrary finite zero/positive level lists, with recursive history, exact callback cost, and arbitrary caller suffix preserved. Added `archiveActive_firstZero_mixedStack_queue_return_lo_exact` and `archiveActive_firstZero_mixedStack_handoff_lo_exact`, composing the queue return and first-zero prefix. The callback/base-positivity and handoff declarations pass the fresh pinned B06 check; audits are `[propext, Quot.sound]`. The log has no errors or forbidden axioms.
- The callback handles a mixed tail by carrying the original B seed through positive layers and resetting to the suffix after each zero. Rust exhaustive focused replay covers 86 mixed lists of lengths 1–4 over `{0,1,2}`: all exact first-target offsets, payloads, history lengths, and caller markers passed; 688 B-stack hits and 602 indexed transitions, no caps, maximum 55,749 leaves. The added leading-zero exact cost assertion passed. This is bounded corroboration.
- Attempted to compose the mixed handoff with indexed B-growth for a count-one payload. The candidate composite did not typecheck and was removed; do not claim a mixed-tail B-depth-two theorem. The reusable B-growth return to counter mode and controllable update remain open.

## Mixed callback growth composition and cross-lane exchange — 2026-12-10

- The earlier failed composition attempt noted above was subsequently repaired. `archiveActive_counter_one_mixedStack_to_BPower_two_lo_exact` now composes count-one entry, the arbitrary mixed callback/handoff, and indexed B-growth for an external zero sentinel followed by any finite mixed tail. It reaches B-depth two over the positive suffix after the last zero at exact cost `60 + 8*target + archiveMixedStackCallbackCost levels + 2*baseLevels.length`. Entry, callback, queue, growth histories, and caller suffix are preserved.
- Fresh pinned `bash scripts/check-lean.sh B06ArchiveDispatch` exited 0. The callback/handoff audit is `[propext, Quot.sound]`; the composite is `[propext, Classical.choice, Quot.sound]`. The log contains no errors, `sorryAx`, `Lean.ofReduceBool`, or `trustCompiler`.
- Reran `--archive-mixed-zero-history-only`: all 86 mixed lists of lengths 1–4 over `{0,1,2}` passed; 86 first-target hits, 688 B-stack hits, 602 indexed transitions, no leaf caps, maximum 55,749 leaves, and markers retained. This remains bounded Rust corroboration.
- Adopted the protocol at main commit `92ab642777311c392f1d574e59b9ec6126c3446b`. Read the peer's committed lane checkpoint at SHA `0dbffdcf0105cc18140d64d2b6e6f0a0a97f0637` and latest F3 context result: finite table closure reports context states `{3,16,20}`, with state 3 still outside `f3Core`; no Lean context theorem or B06 state map is claimed. Review verdict: that F3 result does not presently apply to the strict-LO B06 `archiveActive`/`bIter` boundary. The exact B06 growth family, one-way counter-to-growth gap, and a concrete request to test detector/invariant transfer are recorded in `coordination/exchange/constructive.md` as C-R001/C-R002/C-Q001. No peer code or worktree was changed; no new search was run for this exchange.
- The mixed callback now reaches the growth family for arbitrary finite tails, but no return to payload-counter mode, second writable register, or reusable update is proved. Continue with return/re-entry or a specific obstruction; do not infer impossibility from bounded scans.
- Composed the mixed count-one entry through `archiveActive_counter_one_mixedStack_BPower_run_lo_exact`, extending it through any additional finite number of indexed B-depth rounds over the positive suffix after the last zero. The exact cost is the depth-two entry cost plus `4*rounds^2 + (8 + 8*(target+1) + 14 + 2*baseLevels.length)*rounds`; history and caller suffix remain ordered. Fresh pinned B06 Lean check passed with `[propext, Classical.choice, Quot.sound]`, no errors or forbidden axioms. This establishes a parameterized finite orbit, still one-way growth; registry entry C-R003 pins its source theorem.
- Refreshed and reviewed negative commit `33484367f47d43c46f830dab4d100437b4120141` and its mailbox. Their exact F3 context result gives callback-base state `3 -> 3`, outside `f3Core`, and their B10 theorem G-accepts both pure endpoints; this challenges blanket F3-core applicability, not the B06 indexed-return question. Replied to their N-Q001 with the B06 `i=1,m=0,levels=[]` increment pair (26 steps, 10 history entries), the already-proved 2-vs-4 spine-arity separation from every payload-counter boundary, and the missing intermediate-state invariant. No new computation or peer-tree edit. The reply and remaining open C-Q001 are in `coordination/exchange/constructive.md`.
- The reply checkpoint is local commit `70f43ef7f530e2dfb8834c5dc762e0fdbd7a2bea`. Two push attempts ended with `Recv failure: Connection reset by peer`; the last confirmed remote SHA is `fae4be4c301f260f8ef4bdd74a39891e909e6acf` from immediately before the reply commit. The reply is not yet verified on origin. Stop network retries until a later substantive checkpoint/connectivity refresh; keep working from the local commit.
- To test the peer's N-Q001, performed a read-only F3 table calculation against the shared Foundation blob (same blob SHA `d9ce91fa537f8fa5c2a702f65ed968d8ef0b4186` in both branches), retaining the peer's 128 MiB/five-second caps. `tower` has F3 period one; the concrete `i=1,m=0,levels=[]` B-depth increment maps `3 -> 3` outside `f3Core`, and all 23 seed states with arbitrary counter/frame/index representatives give F3 state `3` for active `archivePayload` endpoints. This shows the existing F3 state value cannot separate the direct endpoint grammars; it does not classify intermediate LO states. Updated the local exchange reply; no large search or Lean replay.

## Branch-to-B-power control-boundary check — 2026-12-10

- Added and kernel-checked `archiveCounterStack_branch_stack_ne_BPower`.
  For every source level, target, depth, and finite stack tail, the selected
  count-one branch endpoint has a nonempty tower-stack payload with spine
  arity 3; every positive B-power payload has arity 2. Thus direct endpoint
  composition is impossible for these two macro grammars. The theorem audits
  to `[propext, Quot.sound]`; the fresh pinned B06 module check exited 0 with
  no errors or forbidden axioms.
- Added `--archive-counter-stack-bpower-handoff-only` and ran the pinned
  offline Rust experiment. Across 16 source/target pairs in `{0,1,2,3}²`,
  each exact 21-step branch endpoint was followed for at most 120 strict-LO
  steps while checking same-target B-depths 1–5. There were no hits, no
  200,000-leaf caps, maximum 14,147 leaves, and caller markers remained.
  This is a bounded miss; no intermediate-state obstruction is claimed.
- Recorded C-R005 and updated the open C-Q001 review in
  `coordination/exchange/constructive.md`. The result narrows the next target
  to a proved intermediate bridge or a different shared state encoding; it
  does not establish a return path or a repeatable controllable update.

## Combinator-duality handoff review — 2026-12-11 UTC

- Fetched `research/combinator-duality` at the requested exact commit
  `d2fbcae8db9c84ac7f828a4a3038c4236f327e24` and read its handoff, results,
  checkpoints 02–05, references, and README via Git object inspection. Did not
  merge or check out the research branch. Treated each result as a paper proof
  with bounded corroboration, not Lean verification or established novelty.
- Answered the constructive-lane question in
  `coordination/exchange/constructive.md`: there is no existing B06 adapter
  from D03.4's selected-child residual plus `[S, Y S]` or
  `[S, (X Y) S]` history into `archiveActive` counter/stack states. Existing
  B06 arbitrary-suffix lemmas lift paths only after the active prefix matches
  their B06 source grammar; they do not convert the active tree prefix.
  D03.4 is a finite pre-encoded selector, and D03.6's bit is supplied at
  entry, so neither resolves B06's reusable state-update problem.
- Sent the negative lane a scoped observation through our lane-owned mailbox:
  D02.5 cannot classify the current closed S-only B06 terms because their
  inert-marker word is empty. A useful application would first require a
  sound origin-marker lifting for a specific strict-LO B06 path; no such map
  is currently established. This does not close N-Q001 or imply a return
  obstruction.
- This review introduced no new computation, Lean declaration, or resource
  increase. The B06 return/re-entry and reusable controllable update remain
  the active unresolved targets.

## Duality checkpoint and mandatory cross-lane exchange — 2026-12-10

- Fetched `main` and `research/combinator-duality`; protocol/main is
  `92ab642777311c392f1d574e59b9ec6126c3446b`, and the requested research
  commit is `d2fbcae8db9c84ac7f828a4a3038c4236f327e24`. Read the updated
  `coordination/COLLABORATION.md`, `AGENTS.md`, `HANDOFF.md`, `RESULTS.md`,
  checkpoints 02–05, references, and README from pinned Git objects. Stayed
  on `agent/constructive`; no peer branch or research branch was checked out,
  merged, reset, or edited.
- Reviewed the negative lane's latest committed checkpoint/mailbox at
  `6a178abf053c591a571aeab0097c2c4f5bcb7c9b`. Its N-R005 conclusion agrees
  with our earlier conditional D02.5 assessment: no marked-origin lift for
  the closed B06 witnesses is established. Replied to N-Q002 in our mailbox:
  identity marking is empty, while any nonempty-hole map needs a substitution
  representation and a proof the full strict-LO path preserves opaque holes
  and projects stepwise. This answers its stated source-review acceptance
  criterion only; it is not an obstruction theorem. C-Q001 is answered at
  its acceptance criterion by the peer's F3/G/B09 applicability review; no
  applicable invariant on intermediate B06 states has been found.
- Added C-R006 to make explicit the exact increment grammar, arbitrary-suffix
  transition, strict-LO strategy, cost, evidence status, and one-way update
  limitation. Added C-Q002 as the request/reply record for D02.5 transfer.
  The finite selector, semantic duality, bit dispatcher, ordered-copy
  invariant, and exact-cycle argument add no adapter or repeatable B06 update:
  the selectors have pre-encoded choices, their active tree shrinks, the
  dispatcher bit is supplied at entry, D02.5 lacks a sound B06 hole lift, and
  exact-cycle exclusion does not obstruct the growing B06 orbit.
- No new Lean/Rust run was required or performed for this paper-proof review;
  no resource limit was raised. Continue the assigned B06 question: seek an
  exact intermediate-state return/re-entry lemma or another shared state
  grammar, without repeating the already closed selector proof or treating
  bounded misses/boundary disjointness as impossibility.

## Uniform selector-increment return test — 2026-12-10

- Added `archiveCounterStack_positive_increment_endpoint_ne_next_entry`:
  for every `counter`, the one-cycle output
  `A(counter+1, reset=counter+1, levels=[3])` is not the next selector's
  `A(counter+1, reset=counter+2, levels=[])` parse. Added
  `archiveCounterStack_positive_increment_run_ne_next_entry`: after any
  finite run in the explicit A/B state macro grammar, its output cannot parse
  as that next selector state with the same history/suffix, because the run
  preserves the old reset level. This is exact for the macro grammar; no
  claim is made about intermediate native LO terms outside the grammar.
- Fresh `bash scripts/check-lean.sh A01Selector B06ArchiveDispatch` exited
  0. Both new declarations audit to `[propext, Classical.choice,
  Quot.sound]`; the module log contains no `sorryAx`, `Lean.ofReduceBool`,
  or `trustCompiler`. Unrelated pre-existing Lean linter warnings remain.
- The sandbox Rust invocation initially failed to reach the Lix daemon socket;
  the approved host retry of the same offline command passed. The focused
  `--archive-counter-stack-increment-only` replay checked positive selector
  inputs 1–4, with exact cycle costs 37, 49, 61, and 73, resulting counts
  1–4, stack `[3]`, and both caller markers retained. This is bounded
  corroboration of the one-cycle output, not the all-counter Lean result or
  an intermediate-return test.
- Refreshed the negative branch to SHA
  `6a178abf053c591a571aeab0097c2c4f5bcb7c9b`; its latest N-R005/N-Q002
  material is unchanged from the preceding review. C-Q001 remains answered
  only at its source-review acceptance criterion; the stronger bridge
  question across arbitrary intermediate LO states remains open. The new
  decoder corollary narrows re-entry failure inside the fixed state grammar,
  but supplies no new grammar for rewriting its saved level.

## Targeted post-increment native re-entry screen — 2026-12-10

- Added Rust mode `--archive-counter-stack-repeat-entry-scan-only` to test
  the next out-of-grammar route from selector increments 2 and 3. After
  asserting the exact entry and reset-cycle endpoint, the reducer followed
  strict LO for at most 600 steps and checked the precise next-selector
  active state with marker retention. Neither case hit; neither reached the
  existing 250,000-leaf guard. Final sizes were 65,558 and 65,621 leaves.
- The pinned offline release run passed. This is bounded evidence for two
  trajectories, not a general bridge obstruction. No resource limits were
  changed. The proof-backed conclusion remains restricted to the explicit
  A/B state macro grammar; the all-intermediate LO return question is open.
- The new mode plus the earlier selector-1 screen now provide three bounded
  examples of the same precise next-entry miss. The next attempt should start
  from a source-checked intermediate grammar/state representation, rather than
  extend these horizons without a new structural hypothesis.

## Re-entry exclusion with independent history suffixes — 2026-12-10

- Added `spineArgs_applyLOArguments` and
  `applyLOArguments_equal_length_injective`, then used the fixed four-argument
  active spine to prove
  `archiveCounterStackStateTerm_fields_injective_suffixes`. Equality of any
  two explicit state terms now decodes all fields and forces their suffix
  lists equal, even when those lists were not assumed to match.
- Strengthened the increment/re-entry result with
  `archiveCounterStack_positive_increment_run_ne_next_entry_any_suffix`:
  every finite A/B macro run from the selector increment endpoint differs
  from the next selector's initialized state for arbitrary independent
  suffixes. The mismatch follows from reset-level preservation. The theorem
  does not classify native LO states outside the explicit grammar.
- Fresh pinned A01/B06 Lean check exited 0. The new field decoder and
  all-suffix re-entry obstruction audit to `[propext, Classical.choice,
  Quot.sound]`; no forbidden axioms or errors were reported. This is a stronger
  grammar-local endpoint theorem, not a general strict-LO no-return result.

## Duality handoff cross-review — 2026-12-10

- Fetched main at `92ab642777311c392f1d574e59b9ec6126c3446b` and the pinned
  coordinator research commit `d2fbcae8db9c84ac7f828a4a3038c4236f327e24`;
  reviewed HANDOFF and checkpoints 02–05 from Git objects. Reviewed latest
  negative lane/mailbox at `bbe50643db8ba2c4a2e96af5ca28d5975543ddd1`.
- D03.4's finite selectors and semantic duality are a bounded finite-control
  baseline: all choices are pre-encoded and the active tree strictly shrinks.
  D03.6's common dispatcher accepts a supplied bit but does not regenerate
  it from state. Their residual/history grammars have no proved adapter into
  B06's `archiveActive`/counter/stack grammar; existing B06 suffix theorems
  preserve a suffix only after that active grammar is already supplied.
- Refined the D02.5 review in the lane mailbox in response to N-R010: the
  B06 certified macros do support a sound inert-suffix specialization using
  `[.hole 0, .hole 1]`, via arbitrary-suffix preservation and a direct
  constructor induction on each certified `LOStep`. This projection is
  paper-level, not a declared or Lean-checked cross-module lemma. Both
  endpoints have word `01`, with the same last-occurrence segments, so the
  ordered-copy criterion is vacuous for separating them. This corrects the
  earlier overly broad “no inert-hole lift” wording without producing an
  obstruction for arbitrary intermediate LO states.
- No new computation or Lean replay was required. No branch was merged or
  checked out, no resource limit changed, and the B06 re-entry question stays
  open outside the existing macro grammars.

## Same-history re-entry obstruction beyond the macro grammar — 2026-12-10

- Source checkpoint: `90e2f8e180432b79246c86090048be9a47f5ce69`.
- Added `tplLeaves_le_of_LOStep` and its finite-path corollary
  `tplLeaves_le_of_LOSteps`: each strict-LO S step is nondecreasing in total
  S-leaf count, with root-step change `tplLeaves thirdArgument - 1`.
- For every selector counter, the state immediately after its increment
  (`A(counter+1, reset=counter+1, levels=[3])`) has exactly 18 more leaves
  than the next selector's initialized active core
  (`A(counter+1, reset=counter+2, levels=[])`). Equal suffixes add equal
  leaf counts. Hence no finite strict-LO path can connect those exact
  endpoints while retaining the same history/caller suffix, even if the
  path leaves the fixed A/B macro grammar.
- This strictly strengthens the prior macro-local no-reparse statement for
  the same-suffix endpoint pair. It does not cover the actual next selector
  invocation if its generated history record is added, nor any re-entry that
  changes the suffix; the broad control gap remains open.
- Fresh pinned `bash scripts/check-lean.sh A01Selector B06ArchiveDispatch`
  passed. The new monotonicity and no-re-entry declarations audit to
  `[propext, Classical.choice, Quot.sound]`; the log has no `sorryAx`,
  `Lean.ofReduceBool`, `trustCompiler`, or errors. No Rust probe was warranted
  for this exact structural claim. The latest negative tip reviewed before
  recording the result was `7b8e723564a57f57d0afd11e1ad6d80bebd0bb59`;
  its N-R011 bounded state-3 F3 frontier has no established B06 mapping and
  does not bear on this leaf-count argument.

## Exact size of a fresh selector history — 2026-12-10

- Source checkpoint: `fe0b607071f7cf5d3aa4c72585cef61b792286ef`.
- The next raw selector term `archiveInvoke (counter+2) (archiveFrame 2)`
  has `119 + 4*counter` fewer S-leaves than the completed increment state.
  Generic strict-LO leaf monotonicity therefore rules out a path to that exact
  same-suffix invocation syntax.
- The positive input's five-step entry instead adds its callback history
  record, which has `95 + 6*counter` leaves. The initialized active state
  after adding that record has `77 + 6*counter` more leaves than the
  increment endpoint. This is compatible with leaf monotonicity and therefore
  leaves the history-extended re-entry path unresolved; it neither proves nor
  constructs that path.
- Fresh pinned A01/B06 Lean check passed. The raw-call theorem audits to
  `[propext, Classical.choice, Quot.sound]`; the fresh-history equation to
  `[propext, Quot.sound]`. No Rust probe was useful for these exact formulas.
- Refreshed negative-lane checkpoint/mailbox at
  `9e229596cfba25f4e827552fc1df761a487b2651`. N-R011's complete bounded
  distance-11 frontier remains specific to the F3 seed/context family and has
  no established B06 state map; recorded the cross-review in our mailbox.

## Bounded fresh-history re-entry scan — 2026-12-10

- Source checkpoint: `3a2e92041449b81e318cc781a577a37c75d09d38`.
- Extended the existing repeat-entry Rust probe to check both the next active
  core and its exact initialized form after the next positive entry appends
  `archiveInvokePositiveUpdateCallback` as the first suffix record. The scan
  retains its prior bounds: selectors 2 and 3, at most 600 strict-LO steps,
  and a 250,000-leaf guard.
- Pinned offline release run passed. Neither form appeared for either
  selector. Both scans used all 600 steps, retained the caller marker, and
  ended at 65,558 and 65,621 leaves below the cap.
- This is a bounded miss on the history-extended, size-compatible candidate;
  it is not an impossibility result. The fresh history makes the endpoint
  larger, so the leaf-count theorem cannot exclude later return. No resource
  limit changed. The negative lane at `9e229596cfba25f4e827552fc1df761a487b2651`
  was refreshed before the experiment; N-R011 remains a bounded F3 result
  without a B06 transfer.

## Suffix leaf-budget obstruction — 2026-12-10

- Source checkpoint: `0684706b0b6327035252500d9499ec157509d5fc`.
- Generalized C-R010 to independent suffix lists. If the target suffix has
  at most 17 more leaves than the source suffix, no finite strict-LO path
  can take the increment state to the next selector's initialized active
  state: the active core loses 18 leaves, while every S step is
  nondecreasing in total leaves.
- The theorem quantifies arbitrary suffix syntax and does not require equality
  or a macro-grammar interpretation of the suffixes. The fresh callback adds
  `95 + 6*counter` leaves, so that concrete target lies outside the proven
  budget; a path is neither proved nor disproved there.
- Pinned A01/B06 Lean check passed. The new declaration audits to
  `[propext, Classical.choice, Quot.sound]`, with no errors or forbidden
  axioms. The latest negative checkpoint reviewed before this result remained
  `9e229596cfba25f4e827552fc1df761a487b2651`; its bounded F3 result has no
  current B06 state map.

## Combinator-duality handoff review — 2026-12-10

- Reviewed coordinator branch commit
  `d2fbcae8db9c84ac7f828a4a3038c4236f327e24` and its handoff/checkpoints 02–05
  against the B06 source at `10e4af68acc56cf314f57741d82f5a6425685fb8`.
  The finite selector and shared dispatcher offer complementary one-shot or
  finitely pre-encoded first-hit examples, but neither derives the next B06
  control bit or maps its branch-dependent history to
  `archiveCounterStackStateHistory`. No adapter into the assigned state grammar
  is proved; B06 remains the campaign.
- The handoff's suffix-boundary criterion sharpens this mismatch. A finite
  selector leaf is `E(leaf(p)) = S S (S p)`, whose left-spine arity is 2. Its
  generated history has at least two arguments after any nonempty selected
  path. By the D03.3 boundary lemma, the next strict-LO step consumes the first
  history slot; that residual is not a passive suffix interface. The B06
  state core `archiveActive 2 payload` has left-spine arity 5 (since
  `tower 2` has arity 3), and its certified transitions rely on that exact
  active grammar. This is a precise mismatch, not a no-adapter theorem for
  other encodings.
- D02.5's certified B06 suffix-hole projection remains vacuous on the macro
  endpoints (`01` at both); D02.6 excludes exact cycles only. Neither
  classifies the history-extended strict-LO bridge. The negative lane's latest
  checkpoint/mailbox at `c1774f1c90a03ed9f72761723c497f20a16dfd44` contains no
  B06 representation map for its N-R013/N-R014 results.
- Updated the constructive mailbox with this review and request C-Q003 for a
  B09/B10 mapped invariant or adapter against the history-extended increment
  candidate. Source-level reasoning only; no Lean replay or new computation.

## Right-spine obstruction for empty-suffix re-entry — 2026-12-11 UTC

- Source: `397e340` in `B06ArchiveDispatch.lean`.
- Added `tplRightSpineDepth` and proved nondecrease for one strict-LO step and
  finite paths. The proof handles root, left-context, and right-context cases;
  the measure strictly grows at a root contraction.
- Exact calculation: for every positive selector `counter`, the increment
  endpoint with no caller suffix has right-spine depth 12. The next initialized
  positive counter-stack state with its fresh callback history has depth 11.
  Thus `archiveCounterStack_positive_increment_no_fresh_entry_empty_suffix`
  rules out that finite strict-LO path.
- Also proved endpoint depth equality for any shared suffix represented as
  `preArgs ++ [last]`. Since every nonempty finite suffix has a final element,
  the invariant cannot obstruct the ordinary retained-marker instance. This
  is a scoped addition to C-R010/C-R013, not resolution of C-Q003.
- The canonical positive-input entry theorem already puts its callback into
  the suffix, so this empty-suffix source is an abstract state boundary rather
  than a point on that initialized orbit. The actual history-bearing source
  lies in the equality case above.
- Fresh `bash scripts/check-lean.sh A01Selector B06ArchiveDispatch` passed.
  Exact audits for new results use `[propext, Classical.choice, Quot.sound]`
  or `[propext, Quot.sound]`; no `sorryAx`, `Lean.ofReduceBool`,
  `trustCompiler`, or compile errors. No Rust run was needed. Added C-R014 to
  the constructive mailbox; the negative lane's latest fetched tip remained
  `c1774f1c90a03ed9f72761723c497f20a16dfd44` and gave no B06 representation
  map, so this exact source-level result is now available there for review.

## Duality handoff follow-up and pop-to-next-head screen — 2026-12-11 UTC

- Reviewed coordinator handoff and `RESULTS.md`, `CHECKPOINT-02.md` through
  `CHECKPOINT-05.md` at `d2fbcae8db9c84ac7f828a4a3038c4236f327e24`.
  The constructive-lane question is already answered at source level: the
  finite selector removes pre-encoded tree nodes, while the shared dispatcher
  supplies its bit at entry; neither residual list is proved to parse as a
  B06 active counter/stack state. Existing B06 suffix lifting starts only
  after that active prefix is supplied. This is a precise interface mismatch,
  not an impossibility result for other encodings.
- As a narrow continuation of the checkpointed “pop-to-next-head” question,
  ran `--archive-counter-stack-pop-next-head-only` under the existing 600-step
  and 250,000-leaf caps. For 12 cases (reset 0–1, next head 1–3, tail empty
  or `[1]`), the exact stack-pop endpoint retained its caller marker, but no
  `archiveActive 2 (archivePayload nextHead 2 (towerStack tail))` target was
  reached within 600 further strict-LO steps. The largest observed tree had
  69,350 leaves; no leaf cap was hit. This is bounded negative evidence only,
  not an arbitrary-path obstruction. No Lean check was run.
- The finite selector/dispatcher and D02.5/D02.6 observations therefore do
  not advance the B06 return problem. They remain useful comparison cases and
  constraints; the assigned B06 campaign continues without adopting a new
  architecture or repeating the coordinator's generic selector work.

## Same-suffix head reformatting cost — 2026-12-11 UTC

- On the existing pop-to-next-head candidate, proved
  `archiveActive_payload_of_towerStack_head_leaf_gain`: changing the exposed
  stack head into the payload-counter active core costs exactly 44 leaves,
  uniformly in the head, tail, base, and identical retained suffix. Therefore
  total leaf monotonicity cannot rule out this transition.
- Updated the bounded Rust probe to compare the exact source and target with
  the same full suffix and assert the `+44` cost. The 12 bounded cases remain
  misses within 600 steps and the existing 250,000-leaf cap.
- `bash scripts/check-lean.sh B06ArchiveDispatch` passed after removing an
  unsuccessful right-spine proof attempt; only the leaf theorem is claimed.
  The C-R016 exchange entry records this scope. Next seek an invariant that
  distinguishes intermediate history-bearing states, or a structurally
  different candidate supported by the existing B06 transition theorems.
- Follow-up: proved `archiveActive_payload_of_towerStack_head_rightSpine_eq`
  for every head, tail, base, and identical suffix. The declaration audits to
  `[propext]`; fresh `bash scripts/check-lean.sh B06ArchiveDispatch` passed.
  Together with the exact +44 leaf identity, both simple endpoint measures
  fail to obstruct this candidate. Added C-R017 to the lane mailbox and asked
  whether the negative lane's N-R025 event-signature counterexample transfers
  to this grammar, and for an independent candidate-specific invariant.
- Refreshed the negative lane at `14564ab22f38ac9a2227d6415b8ffe6a47ecadd2`.
  N-R026's full context map separates its N-R025 pair, but there is no
  step-preserving B06-to-Template map: B06 suffix entries are applied callback
  history, not established inert holes. Recorded C-R018 with the exact missing
  representation/projection lemma requested. No cross-lane computation was
  run; continue B06 independently.
- Tested the corresponding left-spine descriptor. The new
  `archiveActive_payload_of_towerStack_head_leftSpine_eq` proves equality for
  every head, tail, base, and identical suffix; it audits to `[propext]` and
  the fresh B06 check passes. Thus +44 leaves with equal two spine depths
  still does not distinguish the same-suffix endpoint pair. Recorded C-R019;
  next investigate redex-position or ordered-history data rather than another
  endpoint size/spine statistic.
- Extended only the existing bounded Rust probe to record the first redex
  address and local argument leaf profile on the source and target. In all 12
  cases, the first address agreed (`L^16`–`L^20`), while profiles were
  `(1,7,z)` versus `(1,7,z+22)`, with sampled
  `z=34+2*nextHead+2*reset+7*tail.length`; after one LO step the leaf gap
  became 66.
  Added assertions for these observations, and reran the same 600-step and
  250,000-leaf caps: 12 misses, max 69,350 leaves, no cap stops. This identifies
  a local redex-profile difference but gives no global obstruction. Recorded
  C-R020; next compare the actual redex contracta or derive a parameterized
  formula for the `+22` third-argument difference.
- Added `tplLeaves_LOStep_exact_gain`: every relational LO step has a witness
  redex argument `z` with `leaves(target)+1 = leaves(source)+leaves(z)`.
  Induction over root/left/right LO constructors proves the same witness gain
  survives arbitrary contexts. The fresh B06 check passes; audit is
  `[propext, Quot.sound]`, with no forbidden axioms. This gives the exact
  local law behind the observed change from a 44-leaf endpoint gap to 66
  after the first contraction. It still does not identify the z term in the
  general B06 family; next formalize that first-redex selector/profile or
  redirect effort to a programmable state update.
- Added `tplLeaves_LOStep_pair_gap_shift`: for paired LO steps, supplied exact
  third-argument gain witnesses and a source gap `g` imply target gap `g+d`,
  where `d` is the difference of redex-argument leaf counts. Fresh B06 check
  passed; audit `[propext, Quot.sound]`. This formally explains the observed
  `44→66` update when combined with C-R020's bounded `+22` redex-profile data,
  but the candidate-specific first-step witnesses remain unproved. Recorded
  C-R023 and retain that exact missing premise as the next Lean target.
- Refreshed negative lane tip `b6c460f49008ac8fab4f8c8ed3722aa9349c68b6`.
  N-R029/N-R030 confirm the B10 context map currently has no step-preserving
  B06 transfer and no additional monotone invariant; this agrees with the
  source review. Replied as C-R021, noting C-R020's new local profile evidence
  and setting a Lean characterization of the first LO contraction as the next
  proof target. No peer computation was run.
- Generalized the positive-stack zero-boundary re-entry and archived-seed
  unroll to active/frame level `m+1`, then composed A/B phases into an exact
  full cycle. `archiveActive_positive_towerStack_two_phase_cycle_push_level_lo_exact`
  proves that any chosen `k ≥ 2` can be pushed as `k :: levels` in exactly
  `12*counterLevel + 4*levels.length + 26` contractions, preserving the
  counter, active level, ordered macro histories, and arbitrary caller suffix.
  The Lean audit is `[propext, Quot.sound]`; fresh pinned B06 check passed with
  no forbidden axioms. This is a parameterized state update: `k` is selected
  by the active/frame level `k-1`, which stays fixed during the cycle. It does
  not establish runtime instruction changes, branching, or general computation.
  Recorded C-R024, asked the negative lane whether any current result applies
  to this exact closed-LO macro, and continued the gap-specific re-entry work
  without enlarging Rust limits.
- Reviewed the coordinator's combinator-duality dossier at pinned commit
  `d2fbcae8db9c84ac7f828a4a3038c4236f327e24` and the negative lane at
  `90dc1ff7076db69905e7bfbba5b0d3b6cd43dcb3`. The finite selector consumes
  pre-encoded tree nodes; the bit dispatcher takes its bit at entry. Neither
  maps to the B06 active counter/stack grammar. The exact-cycle measure allows
  history-growing runs. D02.5 transfers to certified B06 macros using two
  inert suffix holes, but both endpoint marker words are `01`, so it does not
  separate them. No intermediate origin map is available: it would need a
  strict-LO trace projection with protected labelled origins. Replied to
  N-R022/C-Q003 with this precise missing lemma; no search or proof replay was
  needed. C-R024's indexed push remains a closed-term update whose selected
  level is fixed through the cycle, and supplies no such template map.
- Added an exact Rust replay for the indexed push cycle. All 27 tested
  combinations (`pushLevel=2..4`, `counterLevel=0..2`, stacks `[]`, `[1]`,
  `[2,3]`) matched the full generated history, exact cost and final two-marker
  suffix; max endpoint size 5,230. Then tested one source-indexed branch to
  indexed-push re-entry candidate over 16 configurations. No target appeared
  within the existing 600-step / 250,000-leaf caps; max size was 92,287, with
  no cap stops and both markers retained. This bounded miss does not rule out
  later return or another encoding. Recorded C-R026/C-R027 and opened C-Q004
  for a source-specific B09/B10 applicability review. The branch-to-cycle
  bridge and a reusable instruction update remain unproved.
- Refreshed the negative lane to `02d1c1a155d4aa0f69b5435fda81cf4ec52f7fd7`.
  N-R045 answers C-Q004: current B10 event abstractions do not separate the
  closed branch-to-push candidates without a step-preserved origin map. A
  direct `Tpl` to `Template` embedding carries LO steps into arbitrary
  symbolic steps, but G accepts every pure S term and supplies no separator.
  Reviewed N-R043's `H0` event recurrence and exact `S(hQ)` /
  `S(h(Q S))` collision: after `Q -> P`, only the second residual has the
  saturated `P S` redex. The missing datum is the position of the residual
  event relative to the context's following spine argument. D03's pre-encoded
  selector and supplied-bit dispatcher do not model that higher-order action;
  N-R044's fixed H1 probe separates this pair but gives no closure theorem.
  Replied in the mailbox; no replay or computation was needed.
- Formalized the zero-step boundary for C-R027:
  `archiveCounterStack_branch_stack_ne_indexedPushInput` proves the raw
  branch output stack (spine arity 3) cannot equal the next indexed-push input
  payload (`archivePayload`, arity 4), for all source/target/counter levels
  and stack tails. Fresh pinned B06 Lean check passed; audit
  `[propext, Quot.sound]`, with no forbidden axioms or errors. This only
  proves a direct-boundary mismatch; a nonempty LO conversion remains
  possible, and the bounded C-R027 scan is not a no-return theorem. Reviewed
  and answered N-R045/C-Q004: the pure-term B10 embedding accepts all such
  terms and does not separate them; an origin map is still missing for D02.5.
  C-R028–C-R030 record the exchange and boundary lemma.
- Resumed from the current pushed lane tip and fetched the pinned duality
  branch at `d2fbcae8db9c84ac7f828a4a3038c4236f327e24`; also refreshed main
  and inspected the latest negative-lane checkpoint/exchange at
  `dd11a0dfee8204066f6ae0f9766938a084f4fa93`. The D03.4 finite-tree
  selector and D03.6 supplied-bit dispatcher remain baselines only: neither
  produces the B06 active/frame configuration or dynamically updates its
  selector. D02.5 remains unusable on closed B06 intermediates without a
  step-preserved origin map; D02.6 permits history-growing updates. N-R039
  independently confirms no current B10 transfer for C-R024's indexed push.
  Recorded that scoped reply as C-R031; no new search/replay was justified.
- Refined C-R020's existing bounded probe with an exact first-address
  assertion on both same-suffix endpoints. The pinned offline release replay
  passed all 12 cases: address `L^(16 + 3*reset + tail.length)`, source/target
  third-redex-argument leaf counts differing by 22, and first-step leaf gap
  66. The 600-step/250,000-leaf bounds were unchanged; all candidate scans
  still missed, max size 69,350 leaves, no caps, marker retained. Recorded
  C-R032 and the exact replay in the pop dossier. Next prove a generic spine
  boundary lemma linking this address to history-list length, then try to
  instantiate it on the arbitrary reset/tail grammar; no arbitrary-parameter
  theorem follows from the 12-case sample.
- Proved the exact first LO step at `archiveActive 2`: it contracts the
  `(S, tower 1, payload)` redex; `archiveActive_two_first_LOStep_suffix`
  lifts that contraction across every finite suffix. The redex payloads in
  the pop-to-next-head pair differ by exactly 22 leaves for every reset,
  next head, and arbitrary tail list, because the target payload inserts
  precisely `S (archiveFrame 2)` above the shared tail. Fresh pinned B06
  check passed; audits are `[propext, Quot.sound]`, no errors or forbidden
  axioms. This proves the local event-profile shift beyond the 12-case
  sample, but says nothing about later paths and does not prove the redex
  address formula. Recorded C-R033 and updated the B06 dossier. Continue by
  proving the exact left-depth relation between a lifted first redex and the
  generated history length.
- Generalized the source-side third-redex-argument size to arbitrary stack
  tails: `archiveTowerStack_leaves_sum` gives the exact overhead
  `sum (5 + 2*level)` for the wrappers, and
  `archiveCounterStack_pop_source_redex_payload_leaves_general` specializes
  it to `34 + 2*nextHead + 2*reset + sum_tail(5+2*level)`. This specializes
  to the bounded Rust formula on all-one tails and combines with C-R033's
  exact +22 target gap. Fresh pinned B06 check passed; the new formula audits
  to `[propext, Quot.sound]`, with no errors/forbidden axioms. Recorded
  C-R034. The remaining local-profile task is the exact LO address exponent
  from the history list; neither local leaf formula is a path obstruction.

## Exact pop-history address and duality review — 2026-12-11

- Named `archiveCounterStackPopHistory` and proved that the exact history
  emitted by `archiveActive_counterStack_pop_lo_exact` has length
  `9 + 3*head + 3*resetLevel + levels.length` for arbitrary level lists.
  Proved `archiveActive_counterStack_pop_lo_exact_named_history` to identify
  this list with the actual macro endpoint, then derived the first redex depth
  `16 + 3*resetLevel + tail.length` for head 1, levels `nextHead :: tail`,
  and a two-argument caller suffix. Its position induction is separate from
  the `LOStep` proof of legality. Fresh pinned `bash scripts/check-lean.sh
  B06ArchiveDispatch` passed; the tower/countdown history-length helpers
  audit to `[propext]`, while pop-history length, named endpoint, and depth
  audit to `[propext, Quot.sound]`.
  Recorded C-R035. This upgrades C-R032's exact address formula from its 12
  sampled cases to this quantified pop-macro family; it is not a later-path
  obstruction.
- Read the coordinator's duality dossier at pinned commit
  `d2fbcae8db9c84ac7f828a4a3038c4236f327e24`. The finite selector's generated
  history and the shared bit dispatcher's branch-specific residual lists do
  not map to a proved B06 active/frame input. B06's arbitrary suffix theorems
  preserve suffixes after the prescribed active prefix and do not inspect or
  adapt a selector result. Thus the duality results do not advance the
  reusable B06 state-update gap. D02.6 permits history-growing macros and
  supplies no obstruction to them.
- Reviewed negative mailbox N-R047 at peer SHA
  `0ce70aa196213686273917a4cc71e990b63f3c4f`. Its event-collision diagnosis
  points to residual redex position relative to later spine arguments. The
  selector and dispatcher head lemmas prove only fixed encoded-spine traces
  with opaque suffix preservation, so they do not encode an event-bearing
  context action or resolve that positional issue. Added the scoped reply and
  C-R035 to the constructive registry/mailbox. No peer files or branches were
  changed.

## Same-suffix next-head obstruction — 2026-12-11

- Formalized uniqueness of the strict-LO successor and the exact first two
  contractions from `archiveActive 2 payload`. For a stack payload
  `archiveTowerStack (head :: tail) (archiveSeed reset (archiveFrame 2))`,
  these two forced contractions add exactly `2*|payload|+9` leaves.
- Compared the same-suffix target that reformats `head` into
  `archivePayload head 2 (archiveTowerStack tail seed)`. Its total is exactly
  44 leaves above the source, while every source payload has at least 34
  leaves; thus after two forced steps the source is at least 33 leaves beyond
  the target. Zero steps fail by leaf count, one step by left-spine arity,
  and longer paths are impossible by LO determinism plus leaf monotonicity.
  The Lean theorem
  `archiveCounterStack_pop_no_same_suffix_next_head_reentry` quantifies over
  all head/reset/tail/suffix parameters. Its audit is
  `[propext, Classical.choice, Quot.sound]`; helper LO uniqueness and path
  decomposition lemmas have no axioms.
- Extended the existing Rust next-head probe without changing its 600-step or
  250,000-leaf limits. All 12 cases passed exact assertions for the two-step
  leaf gain and target overshoot; all bounded scans remained misses, no leaf
  caps were hit, and the largest term had 69,350 leaves.
- This upgrades the bounded same-history next-head miss to a path obstruction
  for exactly that target grammar. It does not cover changed callback history
  or alternate active/index encodings, and does not close the programmable
  update objective. The fresh pinned B06 module check passed with no forbidden
  axioms/errors. Peer mailbox refreshed at
  `0ce70aa196213686273917a4cc71e990b63f3c4f`; no new peer result was present.

## Callback re-entry and combinator-duality review — 2026-12-11

- Continued the existing B06 campaign and proved
  `archiveCounterStack_positive_increment_no_fresh_entry_reentry`: for every
  counter and caller suffix, the completed positive increment cannot reach
  the next positive selector state even when its fresh callback history is
  prepended. The target adds `77+6*counter` leaves; the two mandatory LO
  steps add `151+8*counter`, while the one-step spine arities differ. Strict
  LO uniqueness and monotone leaf count close all longer paths. Fresh pinned
  `bash scripts/check-lean.sh B06ArchiveDispatch` passed; audit is
  `[propext, Classical.choice, Quot.sound]`, with no forbidden axioms.
- Extended the existing repeat-entry Rust probe with exact size, arity and
  two-step overshoot assertions, retaining its 600-step / 250,000-leaf limits.
  The offline run passed for selectors 2 and 3; both bounded scans remained
  misses with no cap hit and retained the caller marker. This corroborates the
  Lean obstruction only on those two cases.
- Generalized the obstruction to arbitrary replacement histories of any
  lengths whose total S-leaf gain is at most `73+2*counter`:
  `archiveCounterStack_positive_increment_no_bounded_reencoded_history_reentry`.
  The target is then at most `150+8*counter` leaves above the source, below
  the forced two-step gain `151+8*counter`. For zero steps the third spine
  payloads differ in leaf count (`71+4c` vs `62+4c`); after one step the
  source's first spine argument is its large payload while the target's is
  `S`. These block zero/one-step hits even at arity resonances. Fresh B06
  module audit passed with
  `[propext, Classical.choice, Quot.sound]` and no forbidden axioms.
- Refreshed the negative lane at SHA
  `0ce70aa196213686273917a4cc71e990b63f3c4f` before this theorem milestone;
  its checkpoint and mailbox were unchanged. C-Q005 remains open. The new
  result screens history edits within the leaf budget at every suffix length,
  but not larger growth, another index, or another state grammar.
- Reviewed the isolated duality dossier at
  `d2fbcae8db9c84ac7f828a4a3038c4236f327e24`, including all cited
  mathematical checkpoints. The finite tree selector endpoint
  `E(leaf(p))[J ++ H]` and the shared dispatcher's branch-specific residual
  lists have no proved adapter into B06's `archiveActive`/`archivePayload`
  state grammar. B06's arbitrary-suffix theorems preserve an already formed
  active state; they do not adapt the duality endpoints. The finite selector
  pre-encodes flags and the dispatcher supplies its bit initially, so neither
  fills B06's runtime state-update gap. Exact source review only; no replay of
  branch-only JavaScript corroboration and no novelty claim.
- Published C-R037/C-R038 and opened C-Q005 in the owned registry/mailbox.
  C-Q005 asks whether any current B09/B10 invariant transfers to the exact
  callback re-entry pair under fixed strict LO, including an intermediate
  preservation map. Peer tip `0ce70aa196213686273917a4cc71e990b63f3c4f`
  was reviewed read-only. No peer files or branch changed; no computation was
  run for the cross-lane review itself.

## Direct-state selector adapter — 2026-12-11

- Corrected the earlier handoff verdict after formalizing selector node macros whose leaves are direct B06 states. With `E(leaf(p))=p`, the fixed left and right selector choices reduce to a selected B06 state term while prepending residual history records; the exact B06 state transition theorem then applies with those records and any caller suffix intact. The one-step and two-step node macros and both compositions are Lean-checked with audits `[propext, Quot.sound]`.
- The tree and its choices remain pre-encoded; the adapter does not implement updated choices or re-entry. The checkpoint-04 tagged leaf encoding remains unadapted as stated; checkpoint-05 bit dispatcher remains open. No new search or increased limits.
- Reviewed negative tip `a61c1460f8adae8275e0b7af2d5b47513f745af0` and N-R050/N-Q004. Replied in our mailbox: its affine event-set summary has no stated address/order component and no successor closure proof; no exact counterexample was established, so N-Q004 remains unresolved.

## Shared bit-dispatcher zero branch — 2026-12-11

- Formalized the checkpoint-05 supplied-zero dispatcher branch as an exact three-step strict-LO path for arbitrary continuations and arbitrary suffix. Composed it with `archiveCounterStackState_step_lo_exact`: a selected B06 state can execute its ordinary transition after the dispatcher prepends its two branch records. Both new declarations audit to `[propext, Quot.sound]`.
- Added and ran the focused offline Rust mode `--archive-counter-stack-bit-dispatcher-zero-only`. For a concrete phase-A count-one state, the exact 3-step dispatch and 6-step B06 transition matched the expected active term/history; all dispatcher addresses matched the forced left-spine positions and the caller marker remained once. No search horizon or resource limit was expanded.
- Refreshed negative tip `7be0be51e625d31fd21dd6a905accd556f04213c`; reviewed N-R052/N-Q005. N-R052 exactly refutes the old event summary, while N-Q005 remains about a stronger B10 abstraction. The B06 adapter has no map into that abstraction and is not evidence for its closure. Recorded C-R041.
- Still open: the 9-step supplied-one branch's adapter, generation of a bit from B06 state, and a loop/re-entry that chooses a fresh transition. The result advances the one-shot interface but does not close controllable state update.

## Shared bit-dispatcher one branch — 2026-12-11

- Formalized the complementary supplied-one path for arbitrary continuations and suffix: nine forced strict-LO steps yield the selected right continuation with its three branch records. Composed this exact path with `archiveCounterStackState_step_lo_exact`; the branch-specific history and caller suffix remain in order. Both new declarations audit to `[propext, Quot.sound]`.
- The pinned offline Rust mode `--archive-counter-stack-bit-dispatcher-one-only` passed on a concrete phase-A count-one state: all nine dispatcher redex addresses matched, six B06 steps reached the exact expected term/history, and the caller marker remained once. No bounds were expanded.
- With C-R041, both input-bit branches now have finite direct adapters into the B06 state transition. This improves the supplied-bit interface but still does not derive the bit from state, update the choice, re-enter the dispatcher, or implement a loop. C-R042 records the theorem; N-R052/N-Q005 remain B10-specific and do not transfer.

## Whole-state literal-bit obstruction — 2026-12-11

- Proved `archiveCounterStackStateTerm_at_least_twenty_leaves`: every B06 active state with every suffix has at least 20 leaves from its fixed `tower 2`/`tower 3` active prefix. With `tplLeaves_le_of_LOSteps`, `archiveCounterStackStateTerm_cannot_reduce_to_dispatcher_bit` rules out reducing the entire active state to literal `S` or `B`. Both declarations audit to `[propext, Quot.sound]`.
- This is a precise obstruction to the simplest bit-source interface, not to contextual extraction or other encodings. It explains one missing bridge for the shared dispatcher without promoting a size argument into a general impossibility claim.
- Refreshed/reviewed negative tip `c2eff8cc6e86528fadb2a2af91de1d75a8989f26` and N-R055/N-Q006. The finite event-summary hierarchy result is independent of this B06 leaf-size obstruction; no transfer follows. Recorded C-R043.

## Reply to negative N-Q007 — 2026-12-11

- Refreshed negative branch to `ddb9bbddd5c4112922337e61f0969ff238572829`; reviewed N-R056/N-Q007. Supplied a concrete phase-B-zero to phase-A return: state `⟨.phaseB,0,1,[]⟩`, caller suffix `[hole 0,hole 1]`, exact 15-step target `⟨.phaseA,1,1,[3]⟩` with its B-boundary history prepended before the unchanged markers.
- The exact path factors into 7+1+1+6 step lemmas, each carrying the full suffix and lifting LO contractions over the saturated core. All generated state/history entries are closed S terms, so the marker word remains `01` at each step. This is identity in the reflexive case of D02.5's left-copy closure.
- This answers N-Q007 for a phase-return transition, with the explicit limitation that the projection is vacuous and does not distinguish a selector re-entry or obstruct another path. The projection argument is source-level over existing Lean-checked suffix-preserving paths; no new marker-projection theorem or computation was added.

## Collaboration refresh and two-phase controller assessment — 2026-12-11

- Fetched main at `92ab642777311c392f1d574e59b9ec6126c3446b` and read its mandatory cross-lane protocol and updated `AGENTS.md`. Stayed on the existing `agent/constructive` worktree; no branch switch, merge, reset, peer edit, or resource increase.
- Reviewed negative tip `30f4189f70ff0ab7b8ca4f9b9484e08d7b3f769b`, especially N-R057. A regular bottom-up tree annotation can preserve the peer's seed bit for all depths of its `W` family, so N-R055 cannot be promoted to an obstruction against arbitrary finite algebras. It still gives no map on the B06 callback path or closure argument for its intermediate strict-LO terms. Recorded this scoped review and opened C-Q008 in our mailbox.
- Rechecked the B06 controller's precise status against `archiveCounterStackState_step_lo_exact`, `archiveCounterStackStateIterate_cycles`, and `archiveActive_archivedCounter_towerStack_cycle_lo_exact`: at fixed `resetLevel`, positive counts decrement, the A-zero boundary enters B, the B-zero boundary restores that count and prepends level 3, and repeated full cycles preserve the saved count while growing the stack. This is a genuine deterministic, state-dependent two-phase update with exact arbitrary-suffix LO paths; it is not a programmable instruction set, because the saved reset level is fixed and the stack update is always the same push. It is already proved, so no duplicate theorem or computation was added.
- **Next:** continue seeking a state-derived choice that changes the update or a return/re-entry into the positive selector grammar. Keep the current cycle as a verified controller-qualified primitive, not as a universality claim. The C-Q008 cross-lane question is open; no response is presumed.

## State-selected branch replay — 2026-12-11

- Re-read the assigned queue criterion against the exact selector theorem `archiveActive_counter_towerStack_branch_selector_lo_exact`. Its branch condition is a property of the encoded stack list: all-positive lists route to the archived target and prepend the source-derived tower level `outerLevel+2`; a first zero routes to the source active index while retaining the same stack. Both exact paths preserve arbitrary caller suffixes. This is a genuine single-transition state-dependent update, separate from the fixed two-phase cycle and from any claim of a programmable machine.
- Replayed the existing bounded Rust modes with current pinned local tools. `--archive-two-phase-state-only`: 48 positive decrements, 8 A-zero boundaries, 8 B-zero boundaries, 32 full cycles, two markers retained. `--archive-counter-stack-selector-only`: 12,480 cases (6,800 growth; 5,680 first-zero), counts 1–5, outer levels/targets 0–3, max 5,139 leaves, marker retained. The selector mode passed without changing its case ranges or leaf cap.
- Fresh `bash scripts/check-lean.sh B06ArchiveDispatch` passed. The log reports `archiveActive_zero_BPower_indexed_transition_lo_exact` and `archiveActive_counter_towerStack_branch_selector_lo_exact`; neither `sorryAx`, `Lean.ofReduceBool`, `trustCompiler`, nor compile errors occur in the audit log. The recurrence proof and the data-dependent selector are therefore verified locally in the current session.
- Added and checked `archiveActive_towerStack_ne_payloadCounter`: for every parameter and every stack list, including zero-containing lists, a bare stack over an archived frame cannot equal any payload-counter state. Its two/three versus four left-spine arity proof audits to `[propext, Quot.sound]`. This closes the direct endpoint match for both selector routes, without addressing intermediate strict-LO paths.
- **Boundary/next target:** the selector's zero route ends in a bare `archiveTowerStack` active term, while the counter selector input grammar requires an `archivePayload`. Pursue a suffix-preserving bridge for a specific zero-branch endpoint through intermediate reductions, or prove a stronger exact obstruction for that explicit history grammar. Do not promote endpoint arity or bounded misses to an arbitrary-path obstruction.

## Forced-prefix screen for stack-to-counter re-entry — 2026-12-11

- Proved `loStepsExact_functional` from strict-LO successor uniqueness and `archiveActive_towerStack_short_counter_suffix_lengths` from the forced first two contractions of an active-index-two stack. For arbitrary source and target suffixes, a one-step stack-to-counter hit requires the target suffix to be one item shorter; a two-step hit requires it to be one item longer. Both audits are `[propext]` and `[propext, Quot.sound]`, respectively.
- Together with C-R046, this rules out same-suffix re-entry in zero, one, or two steps for every nonempty stack list, including first-zero cases. It does not constrain longer paths or arbitrary history re-encoding. Recorded C-R047; no Rust run was needed for this exact syntactic prefix result.
- **Next:** use the first two forced residuals to screen a specific history-enriched counter target, then prove a longer-path obstruction only if a monotone measure controls its exact history cost. Avoid another broad bounded scan.

## Arbitrary-suffix one/two-step re-entry obstruction — 2026-12-11

- Added `archiveActive_towerStack_no_counter_reentry_one_two`: for a
  nonempty bare tower stack at active index 2, no strict-LO path of exactly
  one or two contractions reaches any `archivePayload` counter state there,
  even with arbitrary, independently chosen source and target suffixes.
- The proof uses exact-path functionality to compare against the forced LO
  prefix. At one step the first spine argument forces the whole stack payload
  to equal `S`, contradicted by leaf counts. At two steps, a first-zero head
  forces `B=S`; a positive head forces the residual stack tail to equal a
  payload counter, contradicted by its 2/3-vs-4 spine arity. Audit:
  `[propext, Quot.sound]`.
- Fresh pinned `bash scripts/check-lean.sh B06ArchiveDispatch` passed in this
  session. The log contains no `sorryAx`, `Lean.ofReduceBool`,
  `trustCompiler`, or compile errors. No Rust run was needed.
- This sharpens the previous suffix-length test: arbitrary suffix content
  and length are now covered at one/two steps. It does not constrain paths
  of length at least three or other active indexes/grammars. C-R048 records
  the theorem. **Next:** pursue a target invariant along the forced residual
  path for length three and beyond, without launching a broad scan.

## Three-step arbitrary-suffix re-entry obstruction — 2026-12-11

- Extended the forced LO analysis by one step. For a nonempty active-index-2
  tower stack, `archiveActive_towerStack_three_forced_LOStep` gives the exact
  third contraction for both zero and positive outer heads. In the zero case
  the first two spine arguments of the new reduct are `[S, tailStack]`; in
  the positive case they are `[tailStack, tower n tailStack]`.
- `archiveActive_towerStack_no_counter_reentry_three` uses exact-path
  functionality and the counter prefix `[S, tower 1]`. Every archived tail
  stack has at least 13 leaves, whereas `S` has one and `tower 1` has seven.
  Thus neither head case can reach any payload-counter target at index 2 in
  exactly three steps, regardless of source/target suffix contents or
  lengths. Audit `[propext, Quot.sound]`.
- Fresh `bash scripts/check-lean.sh B06ArchiveDispatch` passed. The exact
  theorem audit has no forbidden axioms or compile errors. No Rust run was
  needed.
- Together with C-R046 and C-R048, this rules out zero through three steps
  for the stated active-index-2 grammar. Paths of at least four contractions,
  other active indexes and alternate state encodings remain open. Refreshed
  peer lane SHA `258ef6cd58dcc2b6545b0cc807554aa2333cf03f`; N-R059 through
  N-R062 provide no transition-closed map on these exact B06 intermediates.
  Opened C-Q009 for a source-level applicability review; no peer response is
  presumed. **Next:** inspect the fourth forced residual and seek a uniform
  structural invariant, rather than broaden the bounded scan.


## Four-step arbitrary-suffix re-entry obstruction — 2026-12-11

- Proved the forced fourth LO step and stack spine form, then established the no-four theorem: no nonempty stack over an archived frame at active index 2 reaches any payload-counter target there in exactly four contractions, for arbitrary independent source and target suffixes.
- The cases expose a first-spine mismatch, except a positive tail that would force restStack = targetPayload and tower 3 payload = tower 3 targetPayload; strict leaf growth contradicts these equalities.
- Fresh pinned B06 check passed. Audits: fourth step [propext, Quot.sound], spine form [propext], no-four theorem [propext, Classical.choice, Quot.sound]. No sorryAx, Lean.ofReduceBool, trustCompiler, or compile errors. No Rust replay was needed.
- Combined with C-R046 through C-R049, exact lengths 0 through 4 are excluded for this grammar. Length >=5, other active indexes, and alternate encodings remain open.

## Cross-lane review — 2026-12-11

- Reviewed negative lane commit 1646007d65ab27544ea8cadcfd4239e9cf6f27f7, also fetched as origin/agent/negative. N-R065 gives scoped non-applicability for C-Q009: existing B09 summaries lack a proved map of all B06 forced intermediates and targets into the declared domain with required transition closure. The shared syntax embedding does not discharge either obligation. This is a proof-route limitation, not a B06 obstruction; no peer replay or computation was performed.
- N-R065 narrows peer N-Q009 to paths of length four or more. The new C-R050 theorem rules out exactly four even for arbitrary suffixes, including the inert suffix and zero-headed stack. It neither supplies a >=5 bridge nor rules one out. N-Q009 remains open for length five or more.


## Fifth forced stack contraction — 2026-12-11

- Added private fifth-residual syntax and proved archiveActive_towerStack_fifth_forced_LOStep for every frame label, outer level, tail, and caller suffix. The fifth redex is determined by the current tail shape: zero outer head contracts the residual S node; positive outer head with empty tail contracts the archive frame; zero tail exposes its duplicated B residual; positive tail contracts inside its B wrapper.
- Fresh pinned B06 check passed. The new step lemma audits [propext, Quot.sound], with no sorryAx, Lean.ofReduceBool, trustCompiler, or errors.
- For the peer-requested first-zero outer branch, the verified fifth reduct has first spine arguments [S, tailStack]. Since the archived tail has at least 13 leaves and tower 1 has 7, it cannot be a payload-counter target at exactly five steps, regardless of suffixes. This is a source-level consequence of the verified endpoint shape; no separate no-five theorem was added. Longer paths remain open.


## General exact five-step re-entry obstruction — 2026-12-12

- Proved archiveActive_towerStack_no_counter_reentry_five: every nonempty tower stack over an archived frame at active index 2 fails to reach every payload-counter target at that index in exactly five strict-LO steps, uniformly for arbitrary independent source and target suffixes.
- The proof reuses the forced first five contractions. The zero outer-level case uses the dedicated first-zero theorem. For positive levels, the fifth spine exposes either a large remaining stack, or the single-positive-level/frame-label-2 case; after the first two arguments align there, the third would equate a three-argument tower application with a four-argument payload counter.
- Fresh pinned B06 verification passed. The general theorem and dedicated first-zero theorem audit to [propext, Quot.sound]; no forbidden axioms or errors.
- This answers N-Q009 through exact length five. It does not exclude six or more steps, other active indexes, or changed state grammars.

## Peer review of negative lane — 2026-12-12

- Refreshed and reviewed negative lane at ce73ea3fe27a79742a9bd11306a883a0f5296a67. N-R079 is conditional on a fixed inert-origin map at every concrete B06 intermediate; current closed S cores provide no such origin map, and passive suffix markers yield only the reflexive projection. C-R052 now removes the need for a marker argument through length five, but no path of length six or more is certified, so N-Q010 remains open.
- The negative lane F3/G/profile results in N-R074–N-R080 do not transfer: no map or closure statement puts this B06 stack/counter trace into their F3 or local-profile domains. Source-level review only; no peer branch was changed or replayed.


## First-zero bounded Rust corroboration — 2026-12-12

- Replayed the existing pinned offline mode --archive-counter-stack-first-zero-counts-only. It passed 355 cases: counts 1–5 over bounded zero-containing stacks with entries 0–4 and length at most three; expected exact branch costs, preserved complete stack, and retained caller marker. Maximum observed size: 3,421 leaves.
- This corroborates the established first-zero branch boundary and exact history handling. The replay stops at the branch endpoint and does not test later re-entry or prove the arbitrary-suffix exact-five obstruction. Existing bounds were unchanged. Rust emitted the two known warnings in symbolic.rs (unused n and dead frontier_side).


## First-zero six-step re-entry obstruction — 2026-12-12

- Proved archiveActive_towerStack_firstZero_sixth_forced_LOStep and archiveActive_towerStack_firstZero_no_counter_reentry_six. For every first-zero stack 0 :: tail at active index 2, no exact six-step strict-LO path reaches any payload-counter target there, for arbitrary independently chosen suffixes.
- The sixth residual begins with tower 3 applied to the source stack payload; the counter target begins with S. Leaf count separates them. Audits are [propext, Quot.sound], with no forbidden axioms or errors in a fresh pinned B06 check.
- Combined with C-R046 through C-R052, first-zero outer stacks have no re-entry at exact lengths 0–6. This is not an all-length obstruction; length seven or longer and positive outer stacks remain open.
- Reply to N-Q010: arbitrary caller markers remain passive and project only to the reflexive identity along the forced prefix. They do not mark the changing closed S core. Assigning a marker to an active S subtree would not meet the fixed inert-origin premise. No candidate path of length >=7 has been found; this is a limitation of the proposed suffix-marker encoding, not a claim that no useful origin map exists.


## First-zero seven-step obstruction and bounded sentinel — 2026-12-12

- Proved archiveActive_towerStack_firstZero_seventh_forced_LOStep and archiveActive_towerStack_firstZero_no_counter_reentry_seven. For every frame, tail, payload-counter target, seed, and independent caller suffixes, a zero-headed active-index-2 stack cannot reach the target in exactly seven strict-LO steps. The endpoint begins with [S, tower 2], unlike the target [S, tower 1]. Audits [propext, Quot.sound]; fresh pinned B06 check has no errors or forbidden axioms.
- Ran existing offline Rust mode --archive-zero-stack-sentinel-only at unchanged limits: 15 configurations from active indices 1–3 and five small zero-containing stacks; each scanned 2,048 strict-LO steps. No target payload counter was found; all markers remained, no leaf cap was hit, all traces remained reducible. Maximum size 244,334 leaves. The target set was restricted to counter 0–3, frame and seed levels 0–3, and counter indices 1–4. This is bounded evidence only.
- **Cross-lane review:** refreshed negative branch to 37cf20f8546af565e27082bca5c1df37684537c3. N-R084 agrees that D02.5 has no active-core marker map; N-R059 answers C-Q008 with an automaton whose source/target evaluations collide at the empty state. Both are scoped source-level findings, not new B06 obstructions. No peer replay or edits.
- **Next:** prove or refute exact six-step re-entry for positive outer heads; first-zero exact lengths 0–7 are now excluded. Seven-step obstruction does not imply an all-length result.


## Positive single-level six-step re-entry obstruction — 2026-12-12

- Proved `archiveActive_towerStack_positive_sixth_forced_LOStep` and `archiveActive_towerStack_singlePositive_no_counter_reentry_six`. For every positive one-entry stack `[predecessor + 1]` at active index 2, the exact six-step forced endpoint cannot equal any payload-counter target at that index, with arbitrary frame, counter, seed, and independently chosen source/target suffixes.
- The forced sixth-step lemma applies to positive outer heads with arbitrary tails. For the single positive entry, the no-reentry proof distinguishes frame label zero by the second spine argument (`tower 3` over the source payload versus `tower 1`) and positive frame labels by the first argument (`tower 3` application versus `S`); the leaf-count contradiction proves inequality. Both declarations audit to `[propext, Quot.sound]` in a fresh pinned B06 check; no errors or `sorryAx`.
- This extends exact six-step coverage to the single-positive-level branch, not arbitrary positive stacks or later lengths. C-R057 responds to N-Q011 with concrete intermediate constructors in the Lean theorem and asks whether the negative lane's current finite descriptors separate these forced endpoints or admit an explicit collision. Reviewed the newer negative checkpoint at `3c2c01ef593b79d4d0a86f32036b3688a6558eab`: N-R095 and N-R100 further refute specific finite B10 descriptor rejection proposals, but neither is a B06 invariant.
- **Next:** test positive multi-level heads at six steps, then exact seven-step endpoints for either sign. Keep arbitrary longer re-entry open.


## Positive-head exact six-step obstruction for arbitrary tails — 2026-12-12

- Generalized the singleton result to `archiveActive_towerStack_positive_no_counter_reentry_six`: for every positive outer head `predecessor + 1`, arbitrary tail, frame, counter target, seed, and independent source/target suffixes, the exact six-step forced strict-LO endpoint is not a payload-counter target. The proof composes the verified first six contractions, then compares the first spine arguments; the only delicate positive-tail cases reduce to a tower-level mismatch or a two/three versus four spine-arity mismatch.
- Fresh pinned `bash scripts/check-lean.sh A01Selector B06ArchiveDispatch` passed. The new theorem audits to `[propext, Quot.sound]`; no errors or `sorryAx`. No Rust replay was needed for this exact parameterized statement.
- Together with the first-zero six-step theorem, every nonempty active stack is now excluded at exact length six; C-R052 excludes exact lengths through five generally, and C-R055 excludes first-zero length seven. This is still a bounded-length obstruction, not an all-length statement or a programmable-state result.
- **Peer exchange:** fetched negative SHA `dbd74013883255e25a95c00eff40418e35b1474a`; N-R105 answers the earlier C-R057 descriptor request with a bounded concrete collision for N-R095. N-R102 separates that endpoint from its target but still collides at the source. These B10 descriptors do not transfer to a uniform B06 path invariant. No independent replay was performed.
- **Next:** derive the positive-head seventh forced endpoint and test exact seven-step re-entry for arbitrary tails. Keep the larger return/re-entry and controllable-update objectives open.


## Positive singleton exact seven-step obstruction — 2026-12-12

- Proved `archiveActive_towerStack_positive_single_seventh_forced_LOStep` and `archiveActive_towerStack_singlePositive_no_counter_reentry_seven`. For every one-level positive stack `[predecessor + 1]`, every frame/target/seed, and independent source/target suffixes, no exact seven-step strict-LO path reaches the payload-counter grammar at active index 2.
- The seventh contraction is forced from C-R058's exact sixth reduct. At frame label zero, the seventh endpoint's first spine argument is `B` applied to the source tower term, unlike target `S`; at positive frame labels its prefix is `[S,tower 2]`, unlike `[S,tower 1]`. Leaf counts refute equality. Fresh pinned B06 check passed; both new declarations audit to `[propext, Quot.sound]`, with no errors or `sorryAx`.
- **Peer review:** refreshed negative SHA `4c2e2065abe13f75e9b1d8e372bdb8b7e8867972`. N-R105's descriptor collision remains compatible with this exact obstruction: abstract endpoint/target equality does not imply concrete term equality or LO reachability. New N-R121/N-R122 are finite-profile B10 results/attempts and have no map into this B06 grammar.
- **Next:** extend the seventh forced reduct and exact-seven obstruction to positive heads with arbitrary tails; keep all longer returns and the programmable update objective open.


## Arbitrary-tail seventh-step proof attempt — 2026-12-12

- Attempted to derive the seventh LO contraction uniformly after `archiveActive_towerStack_positive_sixth_forced_LOStep`, splitting the empty, zero-headed, and positive-headed tails. The proposed root redexes were not integrated into a compiled endpoint proof.
- The pinned B06 check rejected three `simpa` endpoint equalities in the nonempty positive-tail branches with Lean type mismatches (then-source lines 29841, 29861, and 29881). The draft was removed; this is an unfinished proof attempt, not a counterexample or obstruction. The verified singleton exact-seven theorem remains intact.
- **Next:** state each seventh residual endpoint with explicit local suffix arguments and prove the corresponding step lemma before composing the no-reentry argument. Do not infer the arbitrary-tail result from the singleton theorem.


## Positive-tail seventh-step residual lemmas — 2026-12-12

- Added `archiveTowerStack_positive_root_LOStep_suffix` and
  `archiveTowerStack_zero_root_LOStep_suffix`. These isolate the exact next
  strict-LO contractions for positive and zero inner stack heads while
  preserving arbitrary caller suffixes. The positive redex is
  `S S (tower n) inner`; the zero redex is `S B B inner`.
- Fresh pinned `bash scripts/check-lean.sh A01Selector B06ArchiveDispatch`
  passed. Both declarations audit to `[propext, Quot.sound]`; the audit has no
  `sorryAx`, `Lean.ofReduceBool`, `trustCompiler`, or compile errors.
- This corrects the residual nesting in the failed general seventh-step draft.
  The exact arbitrary-tail endpoint theorem is still open; these are reusable
  one-step lemmas, not a no-reentry result.
- Replayed the existing bounded `--archive-counter-stack-zero-target-delayed-only`
  mode at its unchanged horizon: 15 cases, no hits, 1 leaf cap, maximum 250008
  leaves, marker retained. This is corroboration only and duplicates the
  established bound in the results dossier; it is not proof of non-reentry.
- Next compose these root lemmas with the exact sixth residual by tail shape,
  then prove the positive-tail seventh endpoint and compare it against the
  payload-counter prefix.


## General positive-tail seventh forced contraction — 2026-12-12

- Proved `archiveActive_towerStack_positive_seventh_forced_LOStep`: after
  the verified sixth residual, the seventh strict-LO step is forced for every
  positive outer level, arbitrary tail, archive frame, and caller suffix.
  The proof handles empty tails with the singleton lemma, zero tails with the
  exposed B-wrapper root, and positive tails with the frame, zero-root, or
  positive-root residual lemmas.
- Fresh pinned `bash scripts/check-lean.sh A01Selector B06ArchiveDispatch`
  passed. The declaration audits to `[propext, Quot.sound]`; no errors,
  `sorryAx`, `Lean.ofReduceBool`, or `trustCompiler` occur in the final log.
- Tried to extend this to exact-seven no-reentry for arbitrary positive tails.
  The forced path composes, but several endpoint `spineArgs` prefix goals do
  not normalize as expected. That draft was removed. No general no-reentry
  claim follows from this one-step theorem.
- Next isolate exact spine-prefix equations for the zero-tail and nested
  positive-tail seventh endpoints, then finish the functionality comparison.


## Exact-seven obstruction for every nonempty stack — 2026-12-13

- Proved `archiveActive_towerStack_positive_no_counter_reentry_seven` for
  every positive outer head and arbitrary tail, then combined it with the
  existing first-zero theorem as
  `archiveActive_towerStack_no_counter_reentry_seven`. Every nonempty
  active-index-2 stack is excluded from every payload-counter target at exact
  length seven, with arbitrary independent source and target suffixes.
- The positive proof composes the forced first seven contractions. The only
  exceptional frame is label 2, where the first two spine arguments agree;
  the third source argument has spine arity 3 while every payload counter has
  spine arity 4. Other cases separate by first-argument leaves or arity.
- Fresh pinned `bash scripts/check-lean.sh A01Selector B06ArchiveDispatch`
  passed. Both new declarations audit to `[propext, Quot.sound]`; the final
  log has no errors, `sorryAx`, `Lean.ofReduceBool`, or `trustCompiler`.
- Scope is exact length seven only. This does not exclude later re-entry or
  prove a uniform all-length obstruction.
- Next: pursue the first possible return at length eight, using the certified
  endpoint constructors and the frame-2 arity split; do not infer longer-path
  exclusion from exact-seven coverage.


## Eighth-step continuation map after exact-seven — 2026-12-13

Correction: in this file `B = S S`; it is not ordinary composition. The earlier draft formulas below this heading misread a `B`-headed spine and are superseded by these actual strict-LO contractions. Writing `x = app (tower 3) payload`, `z = app (app (tower predecessor) tailStack) x`, and `y = app (app (tower 1) payload) x`:

- Tail begins with zero: the endpoint has core `B restStack x t`, with `t = restStack (B restStack) x`; one root `S` contraction gives `(S x) (restStack x) t`, followed by `z,y` and the caller suffix.
- Tail begins positive and ends there: for frame label 0, the outer `S` consumes `tower 1 x`, yielding `(B x) (tower 1 x) ((x (B x)) (tower 1 x))`, followed by `z,y`. For frame label `k+1`, the redex is inside `x = (B (tower 2)) payload`: `S S (tower 2) payload` contracts to `(S payload) ((tower 2) payload)`, followed by the existing two tail arguments and then `z,y`.
- Tail begins positive then zero: the core `B innerStack (B innerStack) x` contracts to `(S (B innerStack)) (innerStack (B innerStack)) x`; the remaining suffix starts `q,z,y`.
- Tail begins with two positives: `S innerStack (tower n innerStack) x` contracts to `innerStack x (tower n innerStack x)`; the remaining suffix starts `q,z,y`.

These reductions are formalized by archiveActive_towerStack_positive_eighth_forced_LOStep for every positive outer stack, with arbitrary tails and suffixes. The singleton positive branch includes an internal redex lifted over its tail arguments. First-zero eighth endpoints are not covered. Exact-eight target comparison remains open; do not infer exact-eight exclusion from C-R062. Next compare the positive endpoints with payload-counter targets, then handle the zero-headed branch independently.


## Positive-stack eighth forced contraction — 2026-12-13

- Added `archiveActive_towerStack_positive_eighth_forced_LOStep` and its
  explicit endpoint constructor. For every positive outer stack level,
  arbitrary tail, frame label, and caller suffix, the seventh residual has a
  further forced strict-LO contraction. The proof splits on the tail and
  frame and lifts the local S-root step over the complete passive suffix;
  the singleton positive-frame case contracts inside its leftmost argument.
- Fresh direct pinned check
  `bash scripts/check-lean-inner.sh B06ArchiveDispatch` passed under Lean
  4.33.1. The declaration audits to `[propext, Quot.sound]`; no
  `sorryAx`, `Lean.ofReduceBool`, `trustCompiler`, or compile errors appear
  in the captured log. No Rust replay was run for this symbolic theorem.
- The usual `check-lean.sh` wrapper stopped before Lean because Nix rejects
  this shallow worktree as a flake input. The inner check used the existing
  pinned toolchain and shared cache, with no dependency or cache changes.
- Correction to the prior paper-level endpoint note: `B = S S`, not
  ordinary composition. The B-headed eighth residuals therefore contract
  their leading S redex as recorded in the corrected case map below.
- Scope: only the forced eighth step after positive outer stacks is proved.
  No exact-eight target exclusion or first-zero eighth endpoint theorem is
  claimed. Next compare the positive endpoints with the payload-counter
  grammar, then handle the zero-headed branch independently.


## Positive-stack exact-eight trajectory — 2026-12-13

- Added `archiveActive_towerStack_positive_eight_LOStepsExact`, composing the
  already forced first seven steps with C-R063's eighth contraction. The
  endpoint constructor retains all caller suffix entries and permits arbitrary
  frame labels and stack tails.
- Direct pinned `bash scripts/check-lean-inner.sh B06ArchiveDispatch` passed.
  The new declaration audits to `[propext, Quot.sound]`; no Lean errors or
  forbidden axioms were reported. This is a checked trajectory lemma, not a
  target non-reentry result.
- An exact-eight comparison against all payload-counter targets was attempted
  using spine prefixes and leaf/arity bounds. The case split did not close all
  endpoint shape goals, so that draft was removed before checkpointing. No
  exact-eight exclusion is claimed. Next derive reusable spine-argument
  equations for the eight-step endpoint constructor, then handle the
  first-zero branch separately.


## Exact-eight singleton-stack obstruction — 2026-12-14

- Proved `archiveActive_towerStack_positive_singleton_no_counter_reentry_eight`
  for every singleton positive stack, every frame label, payload-counter
  parameter, and independent source/target suffix. It composes the forced
  exact-eight path with LO functionality, then separates endpoint spines:
  at frame zero the second spine argument is `tower 3 payload`; at positive
  frames the first spine argument is `payload`. Both differ in leaf count from
  the target prefix `[s, tower 1, ...]`.
- Direct pinned `bash scripts/check-lean-inner.sh B06ArchiveDispatch` passed;
  the new theorem audits to `[propext, Quot.sound]`, with no compile errors or
  forbidden axioms. No Rust replay was needed for the symbolic argument.
- This closes exact-eight re-entry only for one-level positive stacks. Longer
  paths, positive tails, and the first-zero eighth branch remain open. Next
  derive endpoint spine forms for longer positive tails, avoiding assumptions
  based only on their inactive constructor nesting.

- Extended the exact-eight exclusion to two-level positive stacks with
  `archiveActive_towerStack_positive_twolevel_no_counter_reentry_eight`.
  The depth-two tail branch has the same `[s,x]` spine prefix at frame zero;
  at positive frames its prefix begins `[x,...]`. Pinned B06 compilation
  passed; audit `[propext, Quot.sound]`. Positive stacks of length at least
  three remain open.
- Latest peer tip `81f659050e3729d557c3be54307ca8c9c9256d37` adds N-R155: closed
  contexts can turn some locally accepted one-hole events rejecting for
  unrestricted contextual steps. This does not give a B06 strict-LO invariant:
  the contexts are not B06 reachable states, and the reported contextual
  contraction is not certified to be the globally leftmost redex. Recorded
  this scoped review and asked whether any exact B06 embedding exists.
- Extended exact-eight exclusion to three-level positive stacks with
  `archiveActive_towerStack_positive_threelevel_no_counter_reentry_eight`.
  The eighth endpoint's first spine argument is `tower frameLabel`, whose leaf
  count differs from the target's `s`. Pinned B06 compilation passed with audit
  `[propext, Quot.sound]`. General positive tails remain open.
- Generalized the result to every positive outer stack in
  `archiveActive_towerStack_positive_no_counter_reentry_eight` for arbitrary
  tails, including zeros. Case analysis on the first four tail entries gives
  the endpoint's leading spine arguments; the sole matching tower case reduces
  to a 2-or-3 versus 4 arity mismatch. Direct pinned Lean check passed; audit
  `[propext, Quot.sound]`.
- Proved the first-zero eighth contraction, its exact eight-step trajectory,
  and `archiveActive_towerStack_no_counter_reentry_eight` for every nonempty
  stack. At the first-zero endpoint, the first argument is the archived stack
  payload, with at least 13 leaves, versus `s` in every payload-counter target.
  The combined theorem audits to `[propext, Quot.sound]`.
- Exact-eight no-reentry now covers all nonempty stacks at active index two.
  Later path lengths remain open. Next determine the ninth contraction and
  continue the exact-return analysis without inferring all-length exclusion.
- Read negative tip `53a6741dcbbb4a6d67d1c4117512144e44aeb2f3`: N-R157 extends
  the finite one-hole `(F3,G)` event closure but includes both accepted and
  rejected targets. N-R159 answers C-Q010 with no sound B09/B10 map for the
  closed B06 pair. This confirms the interface gap, not an impossibility
  result; see the mailbox for the reviewed SHA and scope correction.
- For outer-zero stacks, proved the ninth forced contraction and exact
  nine-step trajectory, then `archiveActive_towerStack_firstZero_no_counter_reentry_nine`.
  At the endpoint the first spine argument is `B`, while every payload-counter
  target begins with `s`. Direct pinned B06 compilation passed; all three new
  declarations audit to `[propext, Quot.sound]`. Positive outer stacks at
  length nine remain open.
- Extended length-nine coverage to singleton and two-level positive stacks
  for all frame labels with `archiveActive_towerStack_positive_singleton_no_counter_reentry_nine`
  and `archiveActive_towerStack_positive_twolevel_no_counter_reentry_nine`.
  Their exact ninth contractions are lifted over retained suffixes; endpoint
  spines separate by leaves or, in the aligned singleton case, frame/payload
  arity. Pinned B06 compilation passed; all new audits are
  `[propext, Quot.sound]`. Three-or-more-level positive stacks at length nine
  remain open.


## Generic ninth-step obstruction — 2026-12-14

- An attempted induction for a forced ninth contraction on arbitrary positive
  tails was rejected by the pinned Lean check and removed. In the zero-headed
  tail case, the proposed local root step `S x (tailStack x) t` contracts to
  `x t ((tailStack x) t)`, not `x t (tailStack t)`. Therefore the proposed
  endpoint constructor is invalid for a general tail; no generic ninth-step
  theorem or deeper-stack ninth-step claim follows.
- Verification evidence: `bash scripts/check-lean-inner.sh B06ArchiveDispatch`
  reached the attempted declarations and reported two type mismatches; the
  attempted theorem audit also showed `sorryAx`, so it was not accepted as a
  proof. The bad addition was removed, leaving the prior verified exact-nine
  singleton and two-level results untouched.
- Next: derive a valid ninth-step endpoint from the actual strict-LO residual,
  or isolate deeper positive cases with an independently checked constructor.
  Exact-nine for three-or-more-level stacks and all later lengths remain open.


## Fresh indexed-transition and control recheck — 2026-12-14

- Re-read C-B06-01: the core indexed transition is already formalized by
  `archiveActive_zero_BPower_indexed_transition_lo_exact`. It advances depth
  `n >= 1` to `n+1` in exactly `8*n+10` strict-LO contractions, prepends
  `P_n` of length `3*n+4`, and preserves any caller suffix. The fresh direct
  pinned check `bash scripts/check-lean-inner.sh A01Selector B06ArchiveDispatch`
  passed; the indexed theorem audits to `[propext, Classical.choice,
  Quot.sound]`, with no forbidden axioms or compile errors. The outer Nix
  wrapper still rejects this shallow worktree; the prescribed bootstrap exits
  at its missing migration-ancestor check even though the import receipt and
  shared workspace are present.
- Replayed the focused Rust bridge offline with
  `cargo run --offline --release --locked --manifest-path
  problems/wolfram-s-combinator/search/Cargo.toml --example
  b06_archive_dispatch -- --archive-bpower-queue-bridge-only`. Depths 1-4
  matched exact active endpoints under two suffix variants; queue-source offset
  was 3 and subsequent active offsets were 15, 23, 31, 39.
- Replayed `--archive-counter-stack-selector-follow-on-only` at its existing
  bounds (288 cases, 512-step scan horizon, 250,000-leaf guard). It recorded
  2,232 B-stack hits and 1,944 indexed transitions, no counter-bridge or
  same-stack hits, no leaf caps, maximum 56,861 leaves, and retained markers.
  These bounded misses do not prove non-reachability. The Lean-proved mixed
  selector-to-growth path remains one-way and consumes the selector; no
  repeatable two-way update or programmable controller has been established.
- The exact indexed recurrence acceptance item is verified. Continue on the
  separate control obligation: derive the missing terminal history record at
  entry 7 from the exact residual, then test whether its corrected block can
  re-enter the selector while retaining its control data. Do not infer a
  global obstruction from the bounded scan.

## Exact finite stack-growth controller cost — 2026-12-14

- Correction to the preceding next step: the entry-7 miss rejected the simple
  extension of the zero-index relay formula. It is not a missing record in the
  current proof. The source already defines `archiveIndexedBPowerTerminalEntry`
  and proves the complete positive-index and positive-stack-tail transitions
  with their terminal-relay blocks. Do not repeat that derivation.
- Added `archiveActive_positive_tower_stack_reentry_lo_exact`, giving the
  stack-growth macro exact cost `2*levels.length+3`, and
  `archiveActive_positive_tower_stack_iterated_lo_exact`, giving exact cost
  `rounds^2 + (2*levels.length+2)*rounds` for every finite run. Both preserve
  the indexed endpoint and full reverse-chronological history. Fresh direct
  pinned B06 compilation passed; the two declarations audit to
  `[propext, Quot.sound]`, with no `sorryAx`, `Lean.ofReduceBool`,
  `trustCompiler`, or compile errors.
- Replayed the existing bounded Rust indexed tower-stack push-cycle mode:
  `cargo run --offline --release --locked --manifest-path
  problems/wolfram-s-combinator/search/Cargo.toml --example
  b06_archive_dispatch -- --archive-indexed-tower-stack-push-cycle-only`.
  It passed 27 cases over push levels 2–4, counter levels 0–2, and three stack
  shapes, with two caller markers retained and maximum 5,230 leaves. This is
  finite corroboration for the adjacent push cycle, not independent proof of
  the new arbitrary-round theorem.
- The stack-growth phase now has an exact finite-run cost and history schema,
  but its output remains disjoint from payload-counter states at macro
  boundaries. The open work is a conversion or selector re-entry through
  intermediate LO states, or a sound obstruction for a precisely delimited
  family; the bounded scans do not settle this.

## Exact mixed-control macro and finite-run proof — 2026-12-14

- Extended exact-cost proofs through the selector's zero branch. The new
  component lemmas audit exact costs 8 for positive zero-frame handoff, 4 for
  its positive tail relay, 12 for the two-frame cycle, and 3 for the final
  positive frame dispatch. Together with the exact six-step counter
  decrement, `archiveActive_positive_payload_one_zero_branch_reentry_lo_exact`
  proves the full zero branch in 21 contractions.
- Added `archiveMixedControlState_next_lo_exact` for every legal state:
  a positive counter decrements in 6 steps; count one branches to the
  target-labelled stack mode in 21; each stack-growth step costs
  `2*levels.length+3`. Added
  `archiveMixedControlState_finite_run_lo_exact`, composing any finite number
  of these exact macros while preserving the concrete term, history order,
  and caller suffix. Fresh direct pinned B06 check passed; new theorem audits
  are `[propext, Quot.sound]` or `[propext, Classical.choice, Quot.sound]`,
  with no forbidden axioms or compile errors.
- Offline Rust replay
  `cargo run --offline --release --locked --manifest-path
  problems/wolfram-s-combinator/search/Cargo.toml --example
  b06_archive_dispatch -- --archive-mixed-control-only` exited 0: 27 positive
  decrement cases, 3 zero re-entries at 21 steps, and 18 stack-growth steps.
  The sampled growth costs were `5, 7, 9, 11, 13, 15`; two caller markers
  remained unique in every replay.
- This is an exact, one-way controller-qualified update path, not a reusable
  two-way counter: the zero branch changes mode to stack growth, which has no
  proved return to payload-counter mode. Next derive a closed cost/state
  formula from an initial count for arbitrary macro rounds, then pursue a
  conversion back to the counter or a narrower invariant-based obstruction.

## Closed mixed-control countdown-to-growth formula and protocol exchange — 2026-12-14

- Adopted the cross-lane protocol from main commit
  `92ab642777311c392f1d574e59b9ec6126c3446b` without changing lane, worktree,
  branch, or resource limits. Refreshed the negative remote tip to
  `784c2996762c62e4d5b69c04fa4acdc77bd4241d`; reviewed its latest checkpoint
  and exchange, including N-R157/N-R159/N-R161. The one-hole event and
  right-spine results do not map to these closed B06 terms under a reviewed
  stepwise strict-LO interpretation. Opened C-Q011 asking for a scoped
  source-level transfer or first missing map/hypothesis.
- Reviewed coordinator dossier
  `d2fbcae8db9c84ac7f828a4a3038c4236f327e24` and its referenced checkpoints.
  D02.5's inert-origin word criterion is still reflexive on the unchanged
  caller suffix and has no proved map on the changing closed core. D04.1's
  flag-0/flag-1 node forms exactly match existing B06 selector nodes, and the
  B06 theorems accept both branch-specific history prefixes when the selected
  child is already a B06 state. D04's tagged leaf `S S (S p)` is not such a
  state, however, and no B06 adapter removes that wrapper while preserving the
  common first-hit observer. Recorded C-R073; no peer branch was modified.
- Added `archiveMixedControl_payload_countdown_lo_exact`: from stored
  `countMinusOne=k`, exactly `k` positive-counter macros reach count one in
  `6*k` contractions with explicit history order and arbitrary suffix.
  Composed it with the 21-step zero branch and the exact stack-growth run in
  `archiveMixedControl_payload_to_stack_growth_run_lo_exact`. The final levels
  are `archiveTowerStackIterLevels (target+1) [outerLevel+2] g`, total cost is
  `6*k + 21 + g^2 + 4*g`, and every history entry precedes the unchanged
  caller suffix. This is a complete exact formula for the existing one-way
  mixed grammar, not evidence of return or universality.
- Fresh `bash scripts/check-lean-inner.sh B06ArchiveDispatch` passed. Both new
  declarations audit to `[propext, Quot.sound]`; no `sorryAx`,
  `Lean.ofReduceBool`, `trustCompiler`, or compile errors occur in the log.
  Rust replay was not repeated because this extension composes already checked
  exact macros without changing executable behavior.
- Next: continue on the separate all-length return/re-entry problem; use any
  peer reply to C-Q011 as scoped evidence, and do not infer impossibility from
  these one-way macro endpoints.

## Exact-ten positive-singleton return boundary — 2026-12-14

- Extended the exact return analysis by one contraction for every positive
  singleton stack at active index two. The ninth residual's next selected
  redex is forced: at frame zero it is the exposed `S` dispatcher; for a
  positive frame it is the root redex inside the archived stack payload.
- Added `archiveActive_towerStack_positive_singleton_tenth_forced_LOStep`
  and the exact ten-step trajectory. `archiveActive_towerStack_positive_singleton_no_counter_reentry_ten`
  then rules out every counter target at that exact length. At frame zero,
  the endpoint's first two spine arguments are `[S,A]`, while the target has
  `[S,tower 1]`; the two closed terms differ in leaves. At positive frame
  labels, the endpoint's first argument is the stored frame, with at least 13
  leaves, while the target's first argument is `S`. The argument works for
  arbitrary independent source and target suffixes.
- Fresh `bash scripts/check-lean-inner.sh B06ArchiveDispatch` passed. The
  forced step, exact path, and no-reentry theorem each audit to
  `[propext, Quot.sound]`; no errors or forbidden axioms occur in the log.
  This is an exact-ten result for positive singleton stacks only. Deeper
  positive tails, zero-headed stacks at length ten, and all later lengths
  remain open.
- At that checkpoint, the next task was to derive those tenth residuals;
  they are now recorded in the follow-up section below. The all-later-length
  return problem remains open.
- Persistence check: commit `0a4fb96c810806bb670fa0576022d2177d1e9019` is
  locally verified but not yet remotely persisted. `git push origin
  HEAD:refs/heads/agent/constructive` failed with `HTTP2 framing layer`; one
  retry using `git -c http.version=HTTP/1.1 push ...` did not advance the
  remote. `git ls-remote` confirmed the remote remains at
  `e4b8a8f247415b26f623cf503161d1e77ad23139`. No further network polling was
  performed; reconcile on the next normal connected checkpoint.

## Exact-ten multi-level and first-zero boundary — 2026-12-14

- Added the lane-owned `B06ExactTenFollowup.lean` module to keep the exact-ten
  extensions isolated from the already verified main archive module. It
  reuses the public exact-nine trajectory and locally states only its residual
  endpoint constructor; no shared or peer files were changed.
- For every positive two-level stack, proved the forced tenth LO contraction,
  exact ten-step trajectory, and no exact-ten counter re-entry. The frame-zero
  endpoint has second spine argument `x = (tower 3 payload)`, with at least 19
  leaves, while a counter target has `tower 1`. At positive frame labels the
  endpoint exposes the stored payload, with at least 13 leaves, while the
  target exposes `S`. Source and target caller suffixes remain independent.
- For every first-zero stack `[0 :: tail]`, proved the tenth contraction
  reduces the root `A tailStack` redex inside the payload to
  `(B tailStack) (B tailStack)`, then composed it with the exact-nine path.
  The endpoint's first three spine arguments are `[S, tailStack, B tailStack]`;
  matching a counter target would force `B tailStack = targetPayload`. The
  former has two spine arguments and the latter has four, a contradiction.
  Thus this family also has no exact-ten counter re-entry for arbitrary suffixes.
- Fresh `bash scripts/check-lean-inner.sh B06ExactTenFollowup` passed after the
  additions. All six exported theorem audits (forced step, exact trajectory,
  and no-reentry for both families) report `[propext, Quot.sound]`; no forbidden
  axioms or compile errors occurred. This is still only an exact-ten boundary:
  later-length return paths and general re-entry remain open.
- Next inspect whether the peer lane's invariant exchange identifies a
  reusable all-length argument; otherwise derive the eleventh residual for
  these endpoint families without assuming it generalizes.

## Exact-eleventh first-zero residual — 2026-12-14

- Reviewed negative-lane checkpoint and exchange at fetched SHA
  `3adf17bac32079b7cd1a4b7598a975f29ea76dec`; its one-hole shell results have
  no embedding into this closed B06 path, and N-Q017 still seeks a sound
  stepwise marked projection. Main protocol remains
  `92ab642777311c392f1d574e59b9ec6126c3446b`.
- Extended the first-zero `[0 :: tail]` strict-LO path by one contraction.
  `firstZero_eleventh_forced_LOStep` proves that the tenth residual's root
  redex `(B tailStack) (B tailStack)` contracts to
  `(S (B tailStack)) (tailStack (B tailStack))` under the preserved continuation
  and caller suffix. `firstZero_eleven_LOStepsExact` composes this with the
  exact-ten theorem, for every frame label, tail, and suffix.
- Fresh `bash scripts/check-lean-inner.sh B06ExactTenFollowup` passed. The
  eleventh forced step and exact eleven-step path audit to
  `[propext, Quot.sound]`; no forbidden axioms or compile errors occurred.
- Added focused Rust flag `--archive-first-zero-eleventh-only`. The same-limit
  offline debug replay passed 12 combinations (frame labels 0..2 and four
  representative tails), exactly matching the tenth and eleventh residuals
  and preserving the two caller suffix markers; maximum state size was 714
  leaves. Release LTO was interrupted at the existing five-second CPU limit
  (exit 137); no resource limit was increased. The successful debug replay is
  bounded corroboration, while the universal path is the Lean theorem.
- At this checkpoint only the exact-ten no-reentry theorem had been proved;
  the first-eleventh spine argument was still open.

## First-zero no-reentry through eleven contractions — 2026-12-14

- Corrected the endpoint observation: `spineArgs` omits the head S itself.
  After the eleventh root contraction the first left-spine argument is
  `B tailStack`, not `S`; a counter target's first argument is `S`.
- Added `firstZero_eleventh_spine_prefix` and
  `firstZero_no_counter_reentry_eleven`. For every first-zero stack, frame,
  counter target, seed, and independent suffixes, exact eleven-step re-entry
  is impossible: the source's first argument has at least 15 leaves, while
  the counter target's first argument is the one-leaf S. The exact-eleven
  path remains separately proved in `firstZero_eleven_LOStepsExact`.
- Fresh `bash scripts/check-lean-inner.sh B06ExactTenFollowup` passed. The
  spine-prefix lemma audits to `[propext]`; no-reentry audits to
  `[propext, Classical.choice, Quot.sound]`. No forbidden axioms or compile
  errors were reported.
- Expanded the focused Rust replay to assert the eleventh endpoint's first
  argument equals `B tailStack` and differs from S. With the unchanged
  five-second CPU limit, the offline debug replay passed all 12 sampled
  frame/tail cases, preserved both suffix markers, and stayed below 714 leaves.
- Next extend the exact-eleven boundary to positive multi-level stacks, then
  identify the next reusable programmable operation beyond fixed stack
  growth. The original compiler requirements (application, duplication,
  composition, branch, recursive call, uniform simulation and reflection)
  remain unsatisfied.

## Positive two-level exact-eleven boundary — 2026-12-14

- Extended the `[predecessor+1, tailLevel+1]` active stack family through its
  eleventh strict-LO contraction. `positiveTwoLevel_eleven_LOStepsExact`
  gives the forced endpoint for every frame label, predecessor, tail level,
  and arbitrary caller suffix. Separate spine lemmas expose the frame-zero
  and positive-frame endpoint shapes.
- Proved `positiveTwoLevel_no_counter_reentry_eleven` for every counter
  target, seed, and independent target suffix. Exact-LO functionality pins
  the endpoint. At frame zero its first active spine argument is
  `tower 1 x`, which cannot equal the target's `S`. At positive frames, the
  first two arguments force `predecessor = 1`; the third then compares a
  three-argument tail stack against the four-argument archive payload.
- Fresh `bash scripts/check-lean-inner.sh B06ExactTenFollowup` passed. The
  exact-eleven path audits to `[propext, Quot.sound]`, its spine lemmas to
  `[propext]`, and the no-reentry theorem to
  `[propext, Classical.choice, Quot.sound]`; no forbidden axioms or compile
  errors were reported.
- Fixed and compiled the focused Rust probe. Offline debug replay passed 27
  cases (frame, predecessor, and tail levels each 0..2), matched the
  tenth/eleventh residual formulas, preserved caller suffix markers, and
  reached at most 636 leaves. This is bounded corroboration, not the proof.
- Read-only peer review at negative tip
  `1ca0e395ce30d785783daa67b4395365b43964b1`: N-R163's one-hole address
  turn-count invariant does not directly apply to these closed B06 terms;
  no sound per-step marked embedding is available. First-zero and positive
  two-level exact-eleven boundaries are now covered, but later-length
  re-entry and the compiler requirements remain open.

## Positive two-level no-re-entry through fifteen contractions — 2026-12-14

- Continued the exact endpoint construction from step 11 through steps 12–15.
  `positiveTwoLevel_twelve_LOStepsExact`,
  `positiveTwoLevel_thirteen_LOStepsExact`,
  `positiveTwoLevel_fourteen_LOStepsExact`, and
  `positiveTwoLevel_fifteen_LOStepsExact` each give the forced strict-LO
  endpoint for all predecessor, tail-level, frame-label, and source-suffix
  parameters. The corresponding forced-step theorems identify each new
  contraction.
- Proved no exact counter re-entry at each of lengths 12, 13, 14, and 15,
  with arbitrary target counter, seed, and independent target suffix. Exact
  LO functionality pins every endpoint. The separators are: at 12,
  `tower 0` versus `tower 1` in the frame-zero spine and an application versus
  `S` in positive frames; at 13, an `x` application versus `S`, or the
  archived frame's two spine arguments versus the counter payload's four; at
  14, `tower 2` versus `tower 1`, or an application versus `S`; at 15, the
  source payload application or positive tower versus `S`.
- Fresh `bash scripts/check-lean-inner.sh B06ExactTenFollowup` passed. The
  exact paths and forced steps audit to `[propext, Quot.sound]`; the four
  no-re-entry results audit to `[propext, Classical.choice, Quot.sound]`.
  No forbidden axioms or compile errors occurred.
- Updated the offline debug probe to check the exact residual formulas at
  steps 10–15, suffix preservation, and the step-15 LO address. All 27 cases
  (frame, predecessor, and tail levels 0..2) passed; every step-15 address
  was `LLLLLLLL`, with at most 908 leaves. This is bounded corroboration.
- Scope remains exact lengths 12–15 for this positive two-level source
  family. It is not an all-length obstruction and does not establish a
  programmable state update, recursive-call simulation, or halting
  reflection. Next continue the endpoint boundary or find an invariant that
  closes the return question over arbitrary path length.

## Positive two-level no-re-entry through sixteen contractions — 2026-12-14

- Added `positiveTwoLevel_sixteenth_forced_LOStep` and
  `positiveTwoLevel_sixteen_LOStepsExact`: the positive two-level source's
  step-16 residual is now specified for every predecessor, tail level, frame
  label, and caller suffix. At positive frames the stored `archiveFrame`
  supplies the next S redex, exposing adjacent tower applications before the
  old tail arguments. At frame zero the residual begins with the archived
  payload applied to the current branch argument.
- Proved `positiveTwoLevel_no_counter_reentry_sixteen` for every target
  counter, frame level, seed, and independent target suffix. Exact-LO
  functionality pins the candidate endpoint. At frame zero, equality of the
  first three spine arguments would force predecessor 1, after which the
  one-layer tail has spine arity 3 while `archivePayload` has arity 4. At a
  positive frame, the second argument forces the tower index, then the third
  compares a three-argument tower application with the four-argument payload.
- Fresh `bash scripts/check-lean-inner.sh B06ExactTenFollowup` passed. The
  forced step, exact path, and no-re-entry theorem audit to
  `[propext, Quot.sound]`; no forbidden axioms or compile errors were
  reported.
- The capped offline Rust replay matched the exact residual at step 16 in 27
  cases (frame, predecessor, and tail levels 0..2), preserved caller suffixes,
  observed addresses `LLLLLLL` in 9 frame-zero cases and `LLLLLLLLL` in 18
  positive-frame cases, and reached 1,054 leaves maximum. This is bounded
  corroboration only.
- Combined with C-R080, exact lengths 12–16 now have no counter re-entry for
  this positive two-level source family. Other lengths, other source grammars,
  arbitrary-length return paths, and a programmable state update remain
  open. The negative-lane address invariant still has no marked stepwise map
  on these closed B06 terms.

## Positive-frame iterator reuse reaches step eighteen — 2026-12-14

- Reused the existing two-step theorem
  `archiveTower_positive_iterator_suffix_lo_exact` on the step-16 positive
  frame residual. `positiveTwoLevel_eighteen_LOStepsExact` gives the exact
  18-step endpoint for every positive frame label, predecessor, tail level,
  and caller suffix. This composes an existing suffix-preserving iterator
  macro; it does not introduce a new reduction rule.
- Proved `positiveTwoLevel_no_counter_reentry_eighteen` for every positive
  frame label and every archive-payload counter target, seed, and independent
  target suffix. The endpoint's first three spine arguments force the frame
  index; its third is `tower 3 payload` with arity 3, against the target
  payload's arity 4.
- Fresh targeted Lean audit passed. The exact-18 and no-re-entry theorems
  audit to `[propext, Quot.sound]`; no forbidden axioms or errors. The capped
  offline Rust replay matched the step-18 formula for all 18 positive-frame
  samples among 27 total parameter cases, retained suffixes, and observed
  step-17 addresses `LLLLLLLLL` (9) / `LLLLLLLLLL` (18), step-18 addresses
  `LLLLLLLL` (9) / `LLLLLLLLL` (18), and at most 1,223 leaves. Step 17/18
  formulas are not claimed for frame zero.
- Scope is exact length 18 with positive frame labels. The frame-zero branch
  is only covered through step 16; other lengths and all-length return remain
  open. The macro reuse provides a route to continue deriving structural
  endpoints without duplicating low-level proofs.

## Cross-review of finite selector duality — corrected 2026-12-14

- Reviewed the owner-approved handoff at
  `research/combinator-duality` commit
  `d2fbcae8db9c84ac7f828a4a3038c4236f327e24`. Finite tree selection and the
  bit dispatcher give exact native traces with bounded corroboration, but
  both retain input choices in a pre-encoded tree/bit; neither proves a
  runtime-generated B06 state update.
- Correction: the earlier review conflated the recursive tagged leaf
  `E(leaf(p))` with a direct B06 state continuation. Existing theorems
  `archiveCounterStackSelectorLeftNode_then_state_step` and
  `archiveCounterStackSelectorRightNode_then_state_step` consume the finite
  node's two branch-specific history lists when the selected continuation
  is `archiveCounterStackStateTerm state []`, then perform one B06 state
  transition without externally re-encoding the records. The checkpoint-05
  bit dispatch also has zero/one composition theorems consuming its distinct
  two-record and three-record suffixes directly.
- Scope: these are one-node supplied-choice adapters. The recursive
  checkpoint-04 tagged leaf itself is still not a B06 state term, and no
  theorem computes the checkpoint-05 bit from a current B06 state and feeds
  it into a subsequent selector. Thus they improve branch-to-state
  composition but do not supply a reusable runtime-controlled loop.
- Reviewed negative tip `110c0514bd41e24fd061bd892a348950c1c3e8f5`.
  N-R163–N-R166 remain scoped to one-hole-preserving paths; the suffix-hole
  lift is reflexive on its marker word and active-head marking is not
  preserved. C-Q012 is answered for current invariants by non-applicability,
  without ruling out a future selective per-step map. Details are in the
  lane-owned exchange file. No independent replay or new compute was used.
  The corrected selector review is C-R085.

## Exact 27-step positive stack re-entry — 2026-12-14

- Proved `positiveTwoLevel_threeLayer_active_reentry_lo_exact` in
  `B06ExactTenFollowup.lean`. From an active two-level stack over
  `archiveFrame 2`, every predecessor/tail pair and arbitrary caller suffix
  reaches another active B06 stack state in exactly 27 strict-LO contractions.
  The target stack prepends three level-3 wrappers to the original two
  positive levels. The suffix records are retained in exact order: two stack
  records, payload and iterator records, eight branch records, then the
  original suffix.
- The path composes the exact positive-frame step-18 endpoint, two existing
  two-step positive-iterator macros, the general four-step positive-stack
  peel, and one frame activation. The reusable suffix lemmas supply each
  intermediate path; no new reduction rule is introduced.
- Fresh targeted Lean check passed. Axiom audit:
  `[propext, Classical.choice, Quot.sound]`, with no forbidden axioms or
  compile errors. The focused release Rust mode
  `--archive-positive-twolevel-stack-reentry-27-only` matched the full
  endpoint in 9 cases (`predecessor,tailLevel=0..2`), retained both caller
  markers, and stayed below 1,539 leaves. This is bounded corroboration;
  details are in `search/results/b06-positive-twolevel-stack-reentry27-2026-12-14.txt`.
- This is a concrete active-state re-entry and stack-growth transition, but
  iteration of the 27-step macro, runtime-controlled state updates, and
  universality remain open. A 35-step no-counter extension was attempted
  next; its verified result is C-R084 in the lane-owned exchange file.

## Exact length-35 counter exclusion — 2026-12-14

- `loStepsExact_cancel_prefix` proves that any exact path sharing a fixed
  strict-LO prefix has a residual exact path of the remaining length to the
  same endpoint. It uses one-step LO functionality and audits to
  `[propext]`.
- `positiveTwoLevel_thirtyFive_no_counter_reentry` combines that lemma with
  C-R083 and the existing general positive-stack eight-step exclusion. A
  hypothetical 35-step path to any active `archivePayload` counter must
  leave an eight-step path from the active stack
  `[3,3,3,predecessor+1,tailLevel+1]`, which the existing theorem rules out
  for arbitrary target suffix.
- Fresh targeted Lean check passed. The new no-reentry theorem audits to
  `[propext, Classical.choice, Quot.sound]`, with no forbidden axioms or
  errors. No Rust replay was run.
- Scope is exactly 35 contractions for the fixed positive two-level source
  and active payload-counter target grammar. This does not establish the
  length-35 endpoint or exclude other lengths. A previous cancellation-proof
  draft with the wrong addition order was removed; the retained theorem uses
  the checked `m+n` prefix-cancellation formulation.

## Iterating the 27-step positive re-entry — 2026-12-14

- Composed `positiveTwoLevel_threeLayer_active_reentry_lo_exact` with the
  existing `archiveActive_positive_tower_stack_iterated_lo_exact`. From the
  original active two-level stack over `archiveFrame 2`, every `rounds : Nat`
  reaches an active positive stack after exactly `rounds^2 + 12*rounds + 27`
  strict-LO contractions. The stack begins with `rounds+3` copies of level 3,
  followed by the original two positive levels. The exact endpoint retains
  the 27-step history and every subsequent stack-round history before the
  untouched caller suffix.
- Added `positiveTwoLevel_iterated_active_reentry_lo_exact` to
  `B06ExactTenFollowup.lean`. Fresh targeted Lean check passed; its axiom
  audit is `[propext, Classical.choice, Quot.sound]`, with no forbidden
  axioms or errors.
- A new release Rust mode compared complete endpoint terms for nine
  predecessor/tail pairs (`0..2`) and rounds `0..3`. It matched at cumulative
  steps `27, 40, 55, 72`, preserved the caller suffix and marker at every
  boundary, and stayed below 5,013 leaves. This is bounded corroboration;
  the Lean theorem supplies arbitrary parameters and round counts. The exact
  command and output are in
  `search/results/b06-positive-twolevel-iterated-reentry-2026-12-14.txt`.
- This proves a repeatable active stack-growth orbit from the two-level
  source. It does not compute a branch choice from the current B06 state or
  return to the payload-counter grammar. The runtime-controlled update
  question remains open.
- Orbit follow-up scan: the Rust mode now checks every strict-LO intermediate
  through cumulative step 72 for an active-index-2 payload with the exact
  outer `archivePayload` shape. It allows arbitrary seed subterms and checks
  counter/frame indices 0–12. Across nine predecessor/tail samples the
  asserted scan found no such prefix in 648 intermediate terms; marker/suffix
  checks remained active and the maximum was 5,013 leaves. This is bounded
  evidence only.
  The next proof target is a structural characterization of active prefixes
  along each positive-stack macro, which could extend shape exclusion across
  arbitrary rounds without promoting scan misses to an all-length theorem.

## Direct compact-controller extraction boundary — 2026-12-14

- Generalized the existing literal `s`/`B` dispatcher-bit obstruction to
  `archiveCounterStackStateTerm_no_small_reduct`: no native LO path from any
  state in `ArchiveCounterStackState` (with any caller suffix) can end at any
  literal term with fewer than 20 leaves. The proof composes the uniform
  twenty-leaf lower bound on B06 state terms with leaf monotonicity along LO.
- Fresh targeted Lean check passed; the theorem audits to
  `[propext, Classical.choice, Quot.sound]`, with no forbidden axioms or
  errors. No Rust replay was needed for this monotone corollary.
- This rules out direct reduction of the whole state term to any compact
  selector or Boolean representation. It does not constrain state-dependent
  branching in an enclosing context, extraction to a larger representation,
  or a selective per-step encoding. Those remain candidate routes for the
  runtime-control question.

## Cross-lane duality review — 2026-12-14

- Reviewed the current protocol at `origin/main` commit
  `92ab642777311c392f1d574e59b9ec6126c3446b`, the duality handoff at
  `d2fbcae8db9c84ac7f828a4a3038c4236f327e24`, and the negative lane tip
  `50f3108ff125f88010feaccb0e4a414c36dcb4f2` (N-R182). No peer branch was
  checked out or modified.
- C-R085 already establishes finite branch-to-B06 composition when a chosen
  continuation is supplied as a B06 state. It does not generate the selector
  leaf, return from stack growth to a counter, or provide programmable update.
- Replied to the substance of N-Q018 in the constructive mailbox: currently
  there is no stepwise origin map from the closed 27-step C-R083 path into the
  duality left-copy marker relation. The unchanged caller suffix is a trivial
  marker and cannot distinguish endpoints. This defers that projection as
  unresolved without claiming impossibility.
- No new compute was used for the peer review. The focused local
  `check-lean-inner.sh B06ExactTenFollowup` check passed earlier in this
  session; the source tree was unchanged by that check.

## Exact counter-return window after the 27-step growth macro — 2026-12-14

- Added `positiveTwoLevel_no_counter_reentry_twentyEight_to_thirtyFive` to
  `B06ExactTenFollowup.lean`. For arbitrary source and target suffixes and
  payload-counter parameters, every exact length 28–35 is excluded from the
  initial positive two-level stack to the active `archivePayload` grammar.
- The proof cancels the unique 27-step C-R083 path. At the resulting
  five-level positive stack, the residual lengths 1–5 are excluded by the
  existing general nonempty-stack theorems, and lengths 6–8 by the existing
  positive-head theorems. This adds the previously missing lengths 28–34 and
  repackages length 35; it is still a finite exact-length window.
- `bash scripts/check-lean-inner.sh B06ExactTenFollowup` passed. The new
  theorem audit is `[propext, Classical.choice, Quot.sound]`; the generated
  log contains no `sorryAx`, `Lean.ofReduceBool`, `trustCompiler`, or errors.
- Replayed the existing bounded release Rust mode
  `--archive-positive-twolevel-iterated-reentry-only`: nine predecessor/tail
  pairs, rounds 0–3, exact endpoint matches at steps 27/40/55/72, caller
  suffix retained, no active counter-shape hits for counter/frame indices
  0–12, maximum 5,013 leaves. This finite scan corroborates examples only.
- The next mathematical target remains an unbounded return classification or
  a concrete programmable update; neither follows from the 28–35 window.
- Generalized the composition to
  `positiveTwoLevel_iterated_no_counter_reentry_after_growth`: after every
  round count `r`, no active payload-counter target is reachable at any exact
  length `r^2 + 12r + 27 + j` for `1 ≤ j ≤ 8`. The proof cancels the arbitrary
  iterated-growth path, then applies the same residual exclusions to the
  positive outer stack produced at that round boundary. Thus it gives an
  infinite family of exact-length windows, not a classification of the gaps.
- The generalized theorem passed the same pinned Lean check and has audit
  `[propext, Classical.choice, Quot.sound]`. Bounded Rust evidence remains
  rounds 0–3 through step 72 only; no broader empirical claim is made.
- Next seek whether the residual stack-spine argument can extend to offsets
  9 onward uniformly in the iterated level list, or derive a concrete return
  path at a gap. Preserve the distinction between state-return reachability
  and a state-computed controller.

## Ninth-step exclusion after four level-three wrappers — 2026-12-15

- Added `archiveActive_towerStack_fourLevelThree_no_counter_reentry_nine` to
  `B06ArchiveDispatch.lean`. From any active level-2 tower stack whose outer
  levels are `[3,3,3,3] ++ tail`, no exact nine-step strict-LO path reaches any
  active payload-counter target, for arbitrary frame/counter parameters and
  independent source/target suffixes.
- The first eight contractions are forced by the existing eight-step
  theorem. The ninth contracts the residual `S S (tower 2) innerTail` redex;
  its result has `innerTail` as its first left-spine argument. Since the
  archived frame and every tower-stack extension have at least 13 leaves,
  that argument cannot equal the target's first spine argument `S` (one
  leaf). The proof is Lean-checked, not a bounded-search inference.
- `bash scripts/check-lean-inner.sh B06ArchiveDispatch` passed in the resumed
  session. The declaration audits to `[propext, Quot.sound]`; no forbidden
  axiom was reported for it. Existing Rust bounds were not increased and no
  Rust run was needed for this structural theorem.
- This supplies offset 9 for the specific four-level-three boundary; it
  does not by itself cover the round-zero three-wrapper boundary or other
  offsets. The positive-round composition is recorded below.

## Offset-nine window at every positive growth round — 2026-12-15

- Added `positiveTwoLevel_iterated_no_counter_reentry_nine_after_growth` to
  `B06ExactTenFollowup.lean`. For every `rounds ≥ 1`, arbitrary target
  counter/frame/seed and independent histories, no path of exact length
  `rounds^2 + 12*rounds + 36` reaches an active payload-counter state from
  the initial positive two-level stack.
- Cancel the exact growth prefix of length `rounds^2 + 12*rounds + 27`.
  The endpoint has four leading level-three wrappers when rounds are positive;
  apply the new four-wrapper ninth-step theorem to the residual path.
- `bash scripts/check-lean-inner.sh B06ExactTenFollowup` passed. The result
  audits to `[propext, Classical.choice, Quot.sound]`, with no forbidden
  axioms or compile errors in the generated log. No search bounds changed.
- Scope: this proves offset 9 only at positive round counts. The previous
  eight-offset theorem still covers offsets 1–8 at every round; offset 9 at
  round zero remains open. Neither result classifies the remaining gaps or
  gives a programmable update.
- Cross-review refresh: fetched main at `92ab642777311c392f1d574e59b9ec6126c3446b`
  and reviewed the negative lane at `1965eea78ee9907433f0063122f3496a981b9cc4`.
  Its latest B10/duality findings still have no B06 marked-origin projection,
  so they do not transfer to this native closed-term LO theorem. C-R092's
  mailbox question asks the peer to challenge the first-spine argument and
  identify any offset-nine counterexample or reusable invariant.

## Offset-ten exclusion at positive growth rounds — 2026-12-15

- Added `archiveActive_towerStack_fourLevelThree_no_counter_reentry_ten` to
  `B06ArchiveDispatch.lean`. For arbitrary `tail`, frame and counter
  parameters, target seed, and independent source/target suffixes, no exact
  ten-step path takes active level-2 payload
  `archiveTowerStack ([3,3,3,3] ++ tail) (archiveFrame frameLabel)` to an
  active `archivePayload` counter target.
- The forced eight-step prefix and ninth-step contraction leave the tenth
  root contraction. Its endpoint spine starts with the spine of
  `archiveTowerStack tail frame`. Heads `[]`, `0`, `1`, and `>=3` are separated
  in the first or second slot. For `tail = 2 :: rest`, the first three source
  slots are `[S, tower 1, archiveTowerStack rest frame]`; the third slot
  cannot equal the counter payload because stack spine length is two or
  three, while payload spine length is four. This closes the prior
  first-two-slot gap; it is not a reachability counterexample.
- Composed this result into
  `positiveTwoLevel_iterated_no_counter_reentry_ten_after_growth` in
  `B06ExactTenFollowup.lean`. For every `rounds >= 1`, exact length
  `rounds^2 + 12*rounds + 37` is excluded after cancelling the existing
  growth prefix of length `rounds^2 + 12*rounds + 27`.
- Verification: fresh `bash scripts/check-lean-inner.sh B06ArchiveDispatch`
  and `bash scripts/check-lean-inner.sh B06ExactTenFollowup` passed. Audits
  are `[propext, Classical.choice, Quot.sound]`; no forbidden axioms or
  compile errors for the new declarations. No Rust bounds were increased.
- Positive growth rounds now have exact no-counter windows at offsets 1–10:
  C-R091 covers 1–8, C-R093 covers 9, and C-R094 covers 10. At round zero,
  offsets 1–8 remain covered; offsets 9 and 10 remain open. Other exact
  lengths, unrestricted event reachability, and a controller-qualified state
  update remain open.
- Challenge request C-R094 asks the negative lane to check the tenth-step
  spine decomposition and independent-suffix cancellation, with special
  attention to the arity of `archiveTowerStack rest frame` and any hidden
  dependence on target parameters.
- Next resume the constructive target of a concrete controller-qualified
  update (or pursue the remaining round-zero offsets) without treating these
  finite exact-length exclusions as a return classification.

## 2026-12-15 follow-up — peer review and round-zero proof audit

- Re-read the latest negative-lane result at
  `1965eea78ee9907433f0063122f3496a981b9cc4` (N-R183/N-R184). Its one-hole
  origin and finite-product assumptions have no established stepwise map from
  the closed B06 stack contractions; recorded scoped non-applicability in
  C-R095 and left C-Q011 open.
- Retried round-zero offsets nine and ten, then removed the unverified draft.
  The error was structural: the eighth-residual helper exposes a nested
  `archiveTowerStack` head; a proposed `S S (tower predecessor)` redex was
  asserted before proving its head decomposition. No offset-nine or
  offset-ten round-zero result was obtained.
- The previous theorem checks and bounded search still supply the positive
  round conclusions only. Continue by proving the stack-head decomposition
  via a reusable exact expansion lemma, or return to the controller-qualified
  state-update milestone. Do not describe finite exact-offset windows as a
  reachability classification.
- Structural correction for the next attempt: in the eighth-residual helper's
  `(n + 1) :: innerRest` branch, the residual head is
  `archiveTowerStack innerRest frame`. For this target it is
  `archiveTowerStack [predecessor + 1, tailLevel + 1] frame`, with spine
  `[s, tower predecessor, archiveTowerStack [tailLevel + 1] frame]`.
  Thus the ninth contraction should be derived from that exact expansion
  (with its remaining suffix), rather than positing a fixed four-level redex.
- Re-ran the bounded `B06ArchiveDispatch` Lean check after removing the draft;
  it exited 0 and printed the existing positive-round nine/tenth theorems'
  axiom audits. No round-zero theorem was added.
- Added and verified `archiveActive_towerStack_threeLevelThree_positiveTwo_no_counter_reentry_nine`.
  It composes the exact eight-step transition for
  `[3,3,3,predecessor+1,tailLevel+1]` with the ninth root contraction of
  `S S (tower predecessor) innerTail`. The endpoint's first spine argument is
  `innerTail`, which has at least 13 leaves; an active payload target has `S`
  there. This proves round-zero offset nine for all independent suffixes and
  all listed state parameters. The full bounded B06 check exited 0; audit is
  `[propext, Quot.sound]` with no forbidden axiom hit.
- Read negative-lane tip `78c2ff6a2dacbdb99ef628ed6578d092b2ba4897`, including
  N-R189. It answered C-R095 with a reasoned non-applicability result for the
  B10/duality marker invariants; no stepwise map to these native closed B06
  contractions exists in the reviewed sources. Recorded the response and
  requested a source-level challenge of the new C-R096 ninth-step proof.
- Added and verified
  `archiveActive_towerStack_threeLevelThree_positiveTwo_no_counter_reentry_ten`.
  It composes the same exact eight-step prefix with the ninth and tenth root
  contractions. The tenth endpoint begins with spine arguments
  `[s,tower tailLevel,frame]`; matching a counter target forces `tailLevel=1`
  and then contradicts frame/payload spine arities 2 and 4. The final bounded
  B06 module check exited 0. Audit is `[propext, Quot.sound]` with no
  forbidden axiom hit.
- Offsets 1–10 are now excluded for every positive growth round and at round
  zero (C-R091, C-R093, C-R094, C-R096, C-R097). The unconcluded gaps outside
  these exact lengths, arbitrary intermediate return paths, and the broader
  controller-qualified update requirement remain open. C-R097 asks the
  negative lane for source-level counterexample and suffix/spine review.

## 2026-12-22 follow-up — bounded intermediate scan

- Replayed the existing offline release mode
  `--archive-positive-twolevel-iterated-reentry-only` without changing its
  cases, round horizon, or leaf cap. It checked all strict-LO intermediates
  for nine predecessor/tail pairs through rounds 0–3 (cumulative step 72).
  All exact endpoint/history assertions and suffix checks passed. No active
  index-2 `archivePayload` counter shape was found for counter/frame labels
  0–12 with arbitrary seed subterms; maximum size was 5,013 leaves. This is
  bounded evidence only, not an unrestricted return exclusion.
- Read the cached negative-lane tip
  `9df680d087d8787a2bc22a4b59ea7854c8df208e` and N-R190. Its occurrence
  projections still do not transfer to the closed B06 path without a
  per-step origin map, especially through duplicated origins. Recorded that
  scoped review in C-R098; no peer code was changed.
- Next pursue a structural invariant for every intermediate of the positive
  stack-growth orbit, using the forced residuals and event/spine profiles;
  compare that invariant with the bounded `archivePayload` shape scan. The
  exact recurrence and a controller-qualified state update are already
  established, but a general intermediate return classification and an
  arbitrary programmable compiler remain open.

## Round-zero forced path extension and cross-review — 2026-12-22

- Resumed the existing `agent/constructive` worktree. Fetched `main` at
  `92ab642777311c392f1d574e59b9ec6126c3446b` and read its
  `coordination/COLLABORATION.md` and `AGENTS.md`; no merge or worktree change
  was made. The existing branch remains the assigned lane.
- Read the latest committed negative checkpoint and mailbox at
  `67295fbab0220c25dac8308f0c9c5db6cbd91f1d`, including N-R194–N-R196.
  Their unsafe-origin condition and 408-edge slot profile concern the
  one-hole projection carrier and provide no per-step map from the closed
  B06 stack orbit. Recorded that scoped non-applicability in C-R100; no peer
  source or branch was edited.
- Added an explicit exact tenth residual and extended the round-zero
  no-counter window. The eleventh and twelfth steps carry both pending
  arguments through the contracted wrapper. The thirteenth step uses the
  existing exact frame-activation suffix lemma. C-R099 records the exact
  quantifiers and endpoint splits; C-Q013 requests a source-level challenge
  of the suffix placement, level cases and arity comparison.
- Local `bash scripts/check-lean-inner.sh B06ArchiveDispatch` exited 0.
  The exact ten-step helper, offsets eleven and twelve, exact thirteen-step
  path, and offset-thirteen exclusion each audit to `[propext, Quot.sound]`.
  No forbidden axiom hit appeared for those declarations. This is a local
  Lean check; it does not classify other lengths or arbitrary intermediate
  returns.
- Current round-zero exact no-counter offsets are 1–15. Positive-round
  offsets 1–10 remain as recorded in C-R091/C-R093/C-R094. Continue toward a
  structural invariant for every intermediate of the positive stack-growth
  orbit and the broader controller-qualified state-update objective; finite
  exact-length windows and the bounded Rust scan do not settle either.
- Extended the next forced step from the exact thirteen-step path. When
  `frameLabel=0`, the new residual's first two spine arguments are `[s,x]`;
  for `frameLabel>0`, its first spine argument is `x`. Both cases exclude the
  counter target. C-R101 records the proof and C-Q014 requests peer review of
  the two residuals and suffix handling.
- Re-ran `bash scripts/check-lean-inner.sh B06ArchiveDispatch` after this
  addition; it exited 0. The offset-fourteen theorem audits to
  `[propext, Classical.choice, Quot.sound]`, with no forbidden axiom hit.
- Continued through offset fifteen. The two new forced contractions are
  audited separately for frame label zero and for positive frame labels.
  Their endpoints differ from every target at a leading spine slot. C-R102
  records the exact claim, and C-Q015 requests a source review of the redexes,
  carried suffixes and spine comparisons. The latest B06 module check exited
  0; the offset-fifteen theorem audits to
  `[propext, Classical.choice, Quot.sound]` without forbidden axiom hits.

## Positive-round offset eleven and peer review — 2026-12-22

- Added `archiveActive_towerStack_fourLevelThree_positiveTail_no_counter_reentry_eleven`
  in `B06ArchiveDispatch.lean`. For arbitrary frame label and counter-target
  parameters, `level`, `rest`, and independent suffixes, no exact 11-step
  strict-LO path takes the active stack
  `[3,3,3,3] ++ ((level+1)::rest)` to an active `archivePayload` counter.
  Its first ten contractions are forced; the eleventh contracts the exposed
  `S S (tower level) innerRest` redex. The residual's first spine argument is
  `innerRest`, which has at least 13 leaves, unlike the target's `S`.
- Composed this result into
  `positiveTwoLevel_iterated_no_counter_reentry_eleven_after_growth` in
  `B06ExactTenFollowup.lean`. For every positive growth round and all target
  parameters and independent suffixes, exact length
  `rounds^2 + 12*rounds + 38` is excluded after cancelling the growth prefix
  of length `rounds^2 + 12*rounds + 27`. At round one the remaining tail is
  the initial positive two-level list; at later rounds it begins with level
  three.
- Pinned local checks `bash scripts/check-lean-inner.sh B06ArchiveDispatch`
  and `bash scripts/check-lean-inner.sh B06ExactTenFollowup` exited 0. The
  local theorem audit is `[propext, Quot.sound]`; the composed theorem audit
  is `[propext, Classical.choice, Quot.sound]`. No forbidden axioms or Lean
  errors were reported. No Rust check was needed, and no existing resource
  limits were changed. Proof source was committed locally as `83ae84a`
  (`Prove positive-round B06 offset eleven exclusion`).
- Refreshed main and the negative lane; latest reviewed peer SHA is
  `55fcd15af554d84c466868db6b0c1d7afc831d44`. N-R199's local S-contraction
  address maps and relaxed paths are consistent, but omit term/redex and
  sibling conditions and provide no transfer to closed B06 states. N-R200
  answered C-Q013–C-Q015 at the requested source-review level, with no
  collision or suffix dependence found and no independent replay claimed.
  Recorded this distinction and C-R103–C-R104 in the constructive exchange.
  C-Q016 requests a peer challenge of the arbitrary positive-tail theorem
  and its all-positive-round composition.
- Positive-round exact no-counter offsets now cover 1–11. Round-zero offsets
  remain 1–15. Other exact lengths, arbitrary intermediate return paths, and
  a controller-qualified state update remain open.

## Positive-round offset twelve — 2026-12-22

- Added `archiveActive_towerStack_fourLevelThree_positiveTail_no_counter_reentry_twelve`
  in `B06ArchiveDispatch.lean` and composed it as
  `positiveTwoLevel_iterated_no_counter_reentry_twelve_after_growth` in
  `B06ExactTenFollowup.lean`. For every positive growth round, exact length
  `rounds^2 + 12*rounds + 39` is excluded from an active two-level stack to
  every active payload-counter target, with independent histories.
- At offset twelve the leading spine is inherited from `innerRest`; it is not
  always `innerRest` itself. The proof covers an empty inner tail (first slot
  `tower frameLabel`), a zero head (first slot `B`), head one (second slot
  `tower 0`), head two (only first-two-slot alignment, then stack arity 2/3
  versus payload arity 4), and heads at least three (second slot differs from
  `tower 1`). The arbitrary suffixes remain after each compared prefix.
- `bash scripts/check-lean-inner.sh B06ArchiveDispatch` and
  `bash scripts/check-lean-inner.sh B06ExactTenFollowup` both exited 0. The
  local and composed offset-twelve theorems audit to
  `[propext, Classical.choice, Quot.sound]`; no forbidden axioms or errors
  were reported. No Rust run or resource-limit change was needed. Source was
  committed as `ed9a2cb` (`Prove positive-round B06 offset twelve exclusion`).
- Positive-round no-counter offsets now cover 1–12; round-zero offsets
  remain 1–15. Other lengths, unrestricted intermediate returns, and the
  controller-qualified update objective remain open. C-Q017 asks for a
  source-level challenge of the spine cases and exact suffix handling.

## Positive-round offset thirteen — 2026-12-22

- Added `archiveActive_towerStack_fourLevelThree_positiveTail_no_counter_reentry_thirteen`
  in `B06ArchiveDispatch.lean`. For arbitrary frame and active-counter
  parameters, `level`, `rest`, and independent source/target suffixes, there
  is no exact 13-step strict-LO path from the active stack
  `[3,3,3,3] ++ ((level+1)::rest)` to any active `archivePayload` target.
- The thirteenth contraction splits on the next `rest` head. An empty rest
  activates the archived frame and carries the pending `tower level` term;
  a zero head contracts the archived zero wrapper; a positive head contracts
  its S wrapper. The endpoint cases are exhaustive: empty-rest frame labels
  0, 1, 2, and at least 3 are separated respectively by `B`/`S`,
  `tower 0`/`tower 1`, spine arities 3/4, and distinct tower levels. A
  zero-headed tail is separated by stack leaves at least 13 versus 7 for
  `tower 1`; a positive-headed tail differs in the first spine slot, where
  the remaining stack has at least 13 leaves and `S` has one. The exact
  carried suffixes remain after the compared slots.
- Composed this into
  `positiveTwoLevel_iterated_no_counter_reentry_thirteen_after_growth` in
  `B06ExactTenFollowup.lean`. For every positive growth round, exact length
  `rounds^2 + 12*rounds + 40` is excluded from the initial two-level stack
  to every active payload-counter target. Prefix cancellation leaves the
  13-step local theorem, with arbitrary accumulated history and target
  suffixes.
- `bash scripts/check-lean-inner.sh B06ArchiveDispatch` and
  `bash scripts/check-lean-inner.sh B06ExactTenFollowup` both exited 0. Both
  new declarations audit to `[propext, Classical.choice, Quot.sound]`, with
  no `sorryAx`, `Lean.ofReduceBool`, `trustCompiler`, or compile errors. No
  Rust replay or resource-limit change was needed.
- Positive-round exact offsets now cover 1–13; round-zero offsets remain
  1–15. Other exact lengths and arbitrary intermediate returns remain open.
  This still does not provide a controller-qualified state update. C-Q018
  requests a source-level peer challenge of the new residual split and
  round composition.

## Positive-round offset fourteen — 2026-12-22

- Extracted the exact offset-thirteen endpoint into a private helper and
  proved the next forced contraction in
  `archiveActive_towerStack_fourLevelThree_positiveTail_no_counter_reentry_fourteen`.
  For all frame/target parameters, positive tail levels, remaining stacks,
  and independent suffixes, exact 14-step re-entry to an active
  `archivePayload` counter is excluded from
  `[3,3,3,3] ++ ((level+1)::rest)`.
- After the exact thirteen-step endpoint, the step-fourteen redex is selected
  by `rest` and, for an empty rest, by the archived frame label. The empty
  rest's zero frame exposes `[S,x]`, with `x` larger than `tower 1`; positive
  frames expose `x` first against target `S`. A zero head exposes `B restStack`
  first, with at least 15 leaves versus one. A positive head activates the
  next wrapper. Its empty tail exposes `tower frameLabel` first, its zero
  tail exposes `B`, and a positive tail exposes `[S,tower n,innerStack]`.
  The only aligned second slot is `n=1`; there the third-slot spine arity is
  2/3 versus the counter payload's 4. Arbitrary suffix arguments remain past
  each compared prefix.
- Composed this as
  `positiveTwoLevel_iterated_no_counter_reentry_fourteen_after_growth` in
  `B06ExactTenFollowup.lean`. For every positive growth round, exact length
  `rounds^2 + 12*rounds + 41` is excluded by canceling the growth prefix and
  applying the local 14-step theorem with the accumulated arbitrary history.
- Both `bash scripts/check-lean-inner.sh B06ArchiveDispatch` and
  `bash scripts/check-lean-inner.sh B06ExactTenFollowup` exited 0. The local
  and composed theorem audits are `[propext, Classical.choice, Quot.sound]`;
  the private exact-thirteen path helper audits to `[propext, Quot.sound]`.
  No forbidden axioms or errors appeared. No Rust replay or resource-limit
  change was needed.
- Positive-round exact offsets now cover 1–14; round-zero offsets remain
  1–15. Other exact-length gaps, arbitrary intermediate returns, and the
  controller-qualified update objective remain open. C-Q019 requests a
  source-level review of the nested residual and its aligned third-slot case.

## Cross-lane review of latest B10 and duality results — 2026-12-22

- Reviewed negative tip `8f13d6b86b712767577d73a090de44db33450438`, including
  N-R201–N-R203. N-R201's Lean-checked address transformations and N-R203's
  first-dangerous-step characterization are sound in their one-hole B10
  carrier. The address relaxation omits redex heads and sibling syntax; the
  B06 orbit remains a closed S-only path with no mapped inert occurrence.
  These results therefore supply no arbitrary-return invariant for B06.
- N-R202 correctly refines the duality transfer boundary: a certified
  suffix-preserving B06 macro can be lifted on paper after appending inert
  holes `[0,1]`, but both endpoints have the same marker word `01`, so D02.5
  gives no separation. C-R089 already answers its adapter question: the
  finite selector/dispatcher adapters accept their histories only when the
  selected continuation is already a B06 state. D03.4's tagged children and
  D03.6's supplied input bit still have no conversion into the active B06
  controller grammar. No compute or independent replay was used.

## General exact offset-nine exclusion — 2026-12-22

- Added `archiveActive_towerStack_no_counter_reentry_nine` in
  `B06ArchiveDispatch.lean`. For every nonempty finite level list, frame
  label, payload-counter parameters, seed, and independent source/target
  suffixes, there is no exact nine-step strict-LO path from the active
  index-2 archived tower stack to the active payload-counter form.
- The proof composes the existing exact eight-step stack transition with an
  exhaustive ninth-step split over the remaining level list. Endpoint
  profiles are separated at the first differing spine slot; leaf counts
  handle `S`, `B`, and tower collisions, and spine arity handles the one
  possible third-slot alignment. The carried suffixes stay after those
  compared slots.
- `bash scripts/check-lean-inner.sh B06ArchiveDispatch` exited 0. The public
  theorem audits to `[propext, Quot.sound]`; the log has no
  `sorryAx`, `Lean.ofReduceBool`, `trustCompiler`, or compile errors. This
  is a Lean-checked exact-length theorem, not an arbitrary intermediate
  return obstruction. It says nothing about other exact offsets or a
  controller-qualified state update. No Rust replay or resource-limit change
  was needed.
- The theorem source and initial lane checkpoint are committed at
  `308aa056f75e7c237fb769f57dcf9f0e14a27703`. Refreshed the peer to
  `f6cd98f943d55784f0a6547aead1f01011867f97` and source-reviewed N-R211:
  its unary recurrence is valid in the fixed one-hole B10 projection grammar,
  but no map places the closed B06 residuals in that grammar. C-R110 records
  the review; C-Q020 asks for a source-level challenge of the exact ninth-step
  residual and any precise B10-to-B06 map.

## General exact offset-ten exclusion — 2026-12-22

- Added `archiveActive_towerStack_no_counter_reentry_ten` in
  `B06ArchiveDispatch.lean` at commit
  `384288d97d09f556b07224c25425ac1da75617fa`. For every nonempty finite
  level list, frame label, counter-target parameters, seed, and independent
  source/target suffixes, no exact ten-step strict-LO path connects the
  active index-2 tower-stack state to an active payload-counter state.
- The proof composes the exact nine-step endpoint with its forced next
  contraction. A zero-headed list leaves prefix `[S, tailStack]`, separated
  from `[S, tower 1]` by the tower-stack shape lemma. Positive-headed lists
  split the nested tail and compare one to three leading spine slots; leaf
  bounds separate `S`/`B`/tower cases, and the sole aligned third-slot case
  has stack spine arity two or three versus payload arity four. The source
  and target suffixes remain beyond each compared prefix.
- `bash scripts/check-lean-inner.sh B06ArchiveDispatch` exited 0. The
  first-zero, positive-tail, and general ten-step exclusions audit to
  `[propext, Quot.sound]`; the log has no `sorryAx`, `Lean.ofReduceBool`,
  `trustCompiler`, or errors. No Rust replay or resource-limit change was
  needed.
- Refreshed main and the negative lane; latest reviewed peer SHA is
  `c3a2501915af5e0456f92f519437619574fdfa19`. N-R212 excludes exact cycles
  in a marked-template carrier but does not obstruct this distinct-endpoint
  B06 result. N-R213's finite address/product screen admits abstract states
  and has no marked-origin map to closed B06 stacks, so it supplies no B06
  reachability separator. C-R111 records that review; C-Q021 requests a
  source-level challenge of the exhaustive nested ten-step endpoint split.
- The result concerns exact offset ten only. Other exact lengths, arbitrary
  intermediate returns, and a controller-qualified update remain open.

## First-zero exact offset-eleven exclusion — 2026-12-22

- Added `archiveActive_towerStack_firstZero_no_counter_reentry_eleven` in
  `B06ArchiveDispatch.lean` at commit
  `8206c6d307b6c869b79e5c2c1eaf3a1772826bda`. For every frame label,
  payload-counter target, seed, tail, and independent suffixes, no exact
  11-step strict-LO path goes from the active stack with levels `0 :: tail`
  to an active payload-counter state.
- Composed the forced zero-head exact-ten endpoint with one more root S
  contraction. The eleventh endpoint has first spine argument `B tailStack`;
  its leaf count is at least 15, compared with one leaf for the target's
  first argument `S`. Caller suffixes remain after the compared argument.
- `bash scripts/check-lean-inner.sh B06ArchiveDispatch` exited 0. The new
  theorem audits to `[propext, Quot.sound]`; the log has no `sorryAx`,
  `Lean.ofReduceBool`, `trustCompiler`, or errors. No Rust replay or resource
  limit changed.
- This covers only zero-headed level lists at exact offset eleven. The
  positive-headed general offset-eleven case and all other uncovered offsets
  remain open. C-R112 records the result; C-Q022 requests a source-level
  challenge of its forced redex and endpoint comparison.

## General exact offset-eleven exclusion — 2026-12-22

- Added `archiveActive_towerStack_positive_no_counter_reentry_eleven` and
  the all-nonempty wrapper `archiveActive_towerStack_no_counter_reentry_eleven`
  in `B06ArchiveDispatch.lean`, source commit
  `f0dc02036d97daf574a81e54c832737c5ecb0539`. For every nonempty finite
  level list, frame label, payload-counter target, seed, and independent
  source/target suffixes, no exact 11-step strict-LO path runs from the
  active index-2 `archiveTowerStack` state to an active `archivePayload`
  counter.
- The positive-headed proof composes the exact-ten trajectory with an
  exhaustive forced eleventh contraction. It splits empty tails, zero heads,
  singleton positive tails, and nested positive tails. The endpoint compares
  the first differing spine argument; aligned second/third slots are
  separated by tower leaves or stack/payload spine arity. Deep residuals whose
  leading combinator is `s` are compared from their actual first argument,
  the residual stack. Arbitrary suffixes remain outside the compared prefix.
  The all-nonempty theorem combines this result with the first-zero offset-11
  exclusion.
- `bash scripts/check-lean-inner.sh B06ArchiveDispatch` exited 0. The
  positive-headed and combined theorems audit to
  `[propext, Classical.choice, Quot.sound]`; the log contains no
  `sorryAx`, `Lean.ofReduceBool`, `trustCompiler`, or compile errors. No Rust
  replay or resource-limit change was made.
- Offset 11 is now covered for every nonempty finite stack, complementing
  the general exact-offset 9 and 10 results. These are still fixed-length
  exclusions; arbitrary intermediate returns and the controller-qualified
  state-update objective remain open. C-R113 records the theorem. C-R114
  replies to N-R215's source review of offset 10. C-Q023 requests a source
  challenge of the positive-headed eleventh residual and any precise B10 map.

## Positive-round offset fifteen — 2026-12-23

- Added `archiveActive_towerStack_fourLevelThree_positiveTail_no_counter_reentry_fifteen`
  in `B06ArchiveDispatch.lean`, source commit
  `173eb7d79ec9637d51147c3d90d367bd27f48e5d`. For arbitrary frame/counter
  parameters,
  target seed, independent suffixes, and `level`, `inner`, and `restTail`, it
  excludes exact 15-step strict-LO re-entry from the active index-2 stack
  `[3,3,3,3] ++ (level+1)::(inner+1)::restTail` to any active payload counter.
- The path composes the exact 13-step positive-tail residual, the forced
  fourteenth contraction, and the forced fifteenth contraction. The endpoint
  analysis splits an empty residual tail, a zero-headed residual tail, and a
  positive-headed residual tail. Empty-tail frame label zero is separated at
  `B` versus `s`; positive frame labels compare tower levels, with the one
  aligned `tower 1` case separated by spine arities 3 versus 4. A zero tail
  compares the remaining stack with `tower 1`; a positive tail compares the
  remaining stack with `s`. The stack leaf lower bound is 13 throughout.
- Composed as
  `positiveTwoLevel_iterated_no_counter_reentry_fifteen_after_growth` in
  `B06ExactTenFollowup.lean`. For every positive growth round, exact length
  `rounds^2 + 12*rounds + 42` is excluded, with arbitrary accumulated
  history and independent target suffix.
- Fresh pinned checks `bash scripts/check-lean-inner.sh B06ArchiveDispatch`
  and `bash scripts/check-lean-inner.sh B06ExactTenFollowup` exited 0. The
  local theorem audits to `[propext, Quot.sound]`; the composed theorem audits
  to `[propext, Classical.choice, Quot.sound]`. Neither log has
  `sorryAx`, `Lean.ofReduceBool`, `trustCompiler`, or errors. No Rust replay
  or resource-limit change was needed. Positive-round exact offsets now cover
  1–15, matching the round-zero window. Other offsets, arbitrary intermediate
  returns, and controller-qualified state updates remain open. N-R218 later
  source-reviewed the offset-15 endpoint cases; C-Q024 is answered.

## Positive-round offset sixteen — 2026-12-23

- Added `archiveActive_towerStack_fourLevelThree_positiveTail_no_counter_reentry_sixteen`
  in `B06ArchiveDispatch.lean`. With source frame fixed at 2, arbitrary
  counter-target parameters, target seed, independent suffixes, and positive
  levels `level+1` and `inner+1`, it excludes exactly 16 strict-LO steps from
  `[3,3,3,3] ++ (level+1)::(inner+1)::restTail` to any active payload counter.
- The proof composes the forced 13-step residual with contractions 14–16.
  An empty residual tail exposes `x` in the first target slot; a zero head
  exposes `B deeperStack`. Both differ from `s` by leaves. For a positive head,
  the sixteenth endpoint exposes `deeperStack`: an empty stack gives `tower 2`,
  a zero head gives `B`, and a positive head starts `[s,tower k,tailStack]`.
  The aligned `k=1` case is separated by stack spine arity 2 or 3 versus the
  payload arity 4. The archive frame supplies a 13-leaf lower bound, and
  caller suffixes remain beyond the compared prefix.
- Composed as
  `positiveTwoLevel_iterated_no_counter_reentry_sixteen_after_growth` in
  `B06ExactTenFollowup.lean`. At every positive growth round, exact length
  `rounds^2 + 12*rounds + 43` is excluded from the initial two-level stack to
  every active payload-counter target, retaining arbitrary accumulated
  history and independent target suffix.
- Fresh pinned checks `bash scripts/check-lean-inner.sh B06ArchiveDispatch`
  and `bash scripts/check-lean-inner.sh B06ExactTenFollowup` exited 0. Both
  new theorems audit to `[propext, Classical.choice, Quot.sound]`; their logs
  contain no `sorryAx`, `Lean.ofReduceBool`, `trustCompiler`, or errors. No
  Rust replay or resource-limit change was needed.
- The positive-round exact-offset window now covers 1–16. This remains a
  finite set of exact lengths, not an arbitrary-return obstruction or a
  controller-qualified state update. N-R218 source-reviewed offset fifteen
  and found its endpoint/case coverage sound, while noting that no current
  B10 invariant maps to these closed residuals. C-Q025 requests a source
  challenge of the offset-sixteen split. Also reviewed peer N-R219/N-R220:
  their capped one-step projection table has no supplied encoding or
  step-preserving map from closed B06 residuals, so it does not separate this
  lane's reachability question. C-R117 records the review.

## All completed positive-growth boundaries — 2026-12-22

- Proved `archiveActive_positive_tower_stack_iterated_no_counter_boundary`
  in `B06ArchiveDispatch.lean`. For every finite positive starting level
  list and round count, exact iterated stack growth cannot end at an active
  `archivePayload` counter at active index 2. Source and target suffixes are
  arbitrary and independent; the exact path length is
  `rounds^2 + (2*levels.length + 2)*rounds`.
- The proof composes the exact finite-round growth theorem with exact-path
  functionality, then compares the first three left-spine arguments. Any
  candidate equality would identify the stack payload with the counter
  payload, but their spine arities are 2-or-3 versus 4. This closes every
  completed macro boundary uniformly in the round count, not the internal
  contractions of a macro.
- `nix develop --offline path:/home/sguzman/Code/Math/wolfram-s/stellix-constructive#search -c bash scripts/check-lean-inner.sh B06ArchiveDispatch`
  exited 0. The new theorem audits to `[propext, Quot.sound]`; the log has no
  `sorryAx`, `Lean.ofReduceBool`, `trustCompiler`, or errors. No Rust replay or
  resource-limit change was made.
- The remaining reachability target is a uniform all-phase analysis inside
  one positive stack-growth macro, retaining arbitrary suffixes. C-R118 and
  C-Q026 in the lane mailbox record the theorem and request a source challenge
  plus any relevant interior-phase invariant from the negative lane.

## Eleven-step exclusion after every positive growth round — 2026-12-22

- Added `loStepsExact_split_at` and
  `archiveActive_positive_tower_stack_iterated_no_counter_after_eleven` in
  `B06ArchiveDispatch.lean`. For any positive starting levels and positive
  number of completed growth rounds, no exact path of length
  `rounds^2 + (2*levels.length + 2)*rounds + 11` reaches an active payload
  counter at index 2, with arbitrary independent source/target suffixes.
- The proof splits a candidate exact path at the known macro cost. The prefix
  endpoint must equal the exact stack-growth endpoint by deterministic path
  functionality. Its remaining eleven steps contradict the generic
  nonempty-stack offset-11 theorem. The positive-round premise ensures that
  the endpoint level list is nonempty.
- The same pinned B06 command exited 0 after this addition. The composed
  theorem audits to `[propext, Classical.choice, Quot.sound]`; no errors or
  forbidden axiom hits. The updated paper also compiled in the pinned
  `.#paper` shell with `pdflatex -halt-on-error`; no resource limits changed
  and no replay was needed.
- This is one fixed offset after all positive-round boundaries, not an
  all-intermediate-phase obstruction. C-R119 and C-Q027 record the extension
  and request a source challenge of the split/composition.

## First eleven interior offsets after positive growth — 2026-12-22

- Generalized the composition to
  `archiveActive_positive_tower_stack_iterated_no_counter_offsets_one_to_eleven`.
  For any positive finite initial stack, any positive round count, and every
  offset 1 through 11, no exact path of length
  `rounds^2 + (2*levels.length + 2)*rounds + offset` reaches the active
  payload-counter grammar. Suffixes remain independent and arbitrary.
- Added the local aggregator
  `archiveActive_towerStack_no_counter_reentry_one_to_eleven`. It reuses the
  previously checked fixed-offset proofs, explicitly combining first-zero
  and positive heads at offset 6. The exact-path split at the growth cost
  fixes the candidate path's midpoint at the macro boundary.
- Pinned `bash scripts/check-lean-inner.sh B06ArchiveDispatch` exited 0.
  Both new theorems audit to `[propext, Classical.choice, Quot.sound]` with
  no `sorryAx`, `Lean.ofReduceBool`, `trustCompiler`, or compile errors.
  At this point offsets 12 and later remained open. C-R120 and C-Q028 record
  the 1–11 extension and its source-review request.

## Offsets twelve through sixteen after six rounds — 2026-12-22

- Proved `archiveActive_positive_tower_stack_iterated_no_counter_offsets_twelve_to_sixteen`.
  For every positive initial level list and round count at least six, each
  exact offset 12–16 after the completed growth boundary is excluded as a
  route to an active payload counter. The total length is
  `rounds^2 + (2*levels.length + 2)*rounds + offset`; suffixes are arbitrary.
- Six growth rounds prepend six level-three cells. Rewriting this stack as
  four level-three cells plus two positive tail cells lets the theorem reuse
  the existing offset-12–16 residual proofs. The exact path split and
  functionality argument then transfer them to all such round boundaries.
- Pinned B06 Lean verification exited 0. The theorem audits to
  `[propext, Classical.choice, Quot.sound]`, with no forbidden axioms or
  compile errors. For round counts at least six, offsets 1–16 are now covered
  by this theorem and the general 1–11 composition; offset 17 onward remains
  open. C-R121 and C-Q029 record this extension and request source review.

## Negative-lane source review — 2026-12-22

- Reviewed negative tip `bc8af2dc1e59bc6ec5def2c49bc80588ea4e97af` and
  N-R221–N-R223. N-R221 confirms the local offset-16 case split has no
  missing tail or suffix case, and C-Q025 is answered. It does not review the
  newly added six-round transfer, so C-Q029 remains open.
- N-R222/N-R223 add no B06 separator or reusable invariant: the bounded
  depth-two projection census is not a `Pre*(G)` classification, and no
  syntax-preserving encoding of a closed B06 residual into the one-hole B10
  carrier with a stepwise LO correspondence is supplied. C-Q026–C-Q028 and
  C-Q029 remain open. No peer proof was replayed or duplicated.

## Immediate B-power counter-reentry obstruction — 2026-12-23

- Added `archiveActive_bIter_no_counter_reentry_one_two`. For every `m`,
  arbitrary B-power base, archived-counter parameters and seed, and
  independent source/target suffixes, neither one nor two exact strict-LO
  steps from `archiveActive 2 (bIter (m+1) base)` reach an
  `archivePayload` counter state at active index 2.
- Exact-path functionality identifies any candidate endpoint with the forced
  residual. After one contraction, the residual spine begins with the
  positive B-iterate while the counter state begins with `s`. After two, the
  third compared argument has spine arity 3, while every counter payload has
  spine arity 4. This result applies directly to the B-power endpoint of
  `archiveActive_counter_one_mixedStack_to_BPower_two_lo_exact` by taking
  `m=1` and its callback-derived positive base.
- Pinned `nix develop --offline
  path:/home/sguzman/Code/Math/wolfram-s/stellix-constructive#search -c bash
  scripts/check-lean-inner.sh B06ArchiveDispatch` exited 0. The theorem
  audits to `[propext, Quot.sound]`; its log has no `sorryAx`,
  `Lean.ofReduceBool`, `trustCompiler`, or errors.
- Scope is exactly one and two contractions from the indexed B-power family
  at active index 2. Longer offsets and arbitrary return times remain open.
  C-R123/C-Q030 record the result and a focused cross-lane challenge.

## First five B-power counter-reentry offsets — 2026-12-23

- Extended the exact obstruction to offsets three through five with
  `archiveActive_bIter_no_counter_reentry_three` and
  `archiveActive_bIter_no_counter_reentry_four_five`. For any positive B
  iterate, any base, any archive-counter parameters, and independent source
  and target suffixes, no exact path of length 1–5 reaches the active-index-2
  payload-counter grammar.
- Exact-LO functionality fixes the candidate residual at each length. At
  offset three its first argument is `tower 3 payload`, with spine arity 3,
  rather than the target's `s`, with arity 0; at offset four the second
  argument is `tower 2` rather than `tower 1`; at offset five the first
  argument is the positive B-iterate rather than `s`. The third- and
  fourth-step residuals are proved by lifting the exact
  S-redex over all later arguments and suffix entries.
- Pinned B06 Lean verification exited 0. Both new declarations audit to
  `[propext, Quot.sound]`; the full log has no `sorryAx`, `Lean.ofReduceBool`,
  `trustCompiler`, or errors. Exact offsets six and later remain open.
