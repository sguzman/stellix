# Research campaign ledger — initialized 2026-12-01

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
terminal recurrence claim. Scope remains one deterministic queue orbit: no
branch, machine, or universality result. Next derive and formalize a repeatable
increment/drain orbit using the generic B-cell countdown, then test whether it
can act as a native control primitive. No Frontier15.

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
| A00 | verified-restricted | `A00_PRIOR_ART_RECONCILIATION.md`; Forage409 HEAD `fd31dfb0f018e41fef08f6d5ddef6344a10d29b1` and cstrawberry HEAD `47edfaa400209dee85837e032dec0620915004e5` match exact prior-audit pins; no independent replay | Reopen only for a changed source or a theorem-level overlap question |
| A01 | verified-restricted | `A01Selector.lean`; Lean proves zero (6 head steps) and every positive tower (3 head steps), substitution-preserving paths, continuation counts, and selected inert head; Rust trace for n=0..8 | Reopen only for a new selector or decoder question; A02 resolved the initial continuation/interface limitation |
| A02 | verified-restricted | Existing adapter has strict-LO branches and an injective payload decoder. New tower dispatcher: with `s_x=S x`, `p_k=T_k s_x y`, and `q=s_x(Bs_x)y`, Lean proves `T_(k+1)s_x y ->LO^3 x p_k (y p_k)` and `T_0s_x y ->LO^5 y q (s_x y q)`. Both continuations have two arguments and distinct heads; marker multiplicities are positive `(3,3)`, zero `(5,4)`. Both traces preserve a passive normal register frame. Lean reports only `propext` for selector results; no `sorryAx`. For `step=seed=S`, an all-level Lean induction proves the output is a no-redex term; Rust checks levels 0–8 and exact `2n+5` counts. Rust also passes 16/80 iterator cases and 80 positive-dispatch control cases. LaTeX source: `paper/b02-tower-iterator.tex`. | Closed at the restricted macro/calling-convention criterion; reopen if A03 reveals a concrete decoding or storage gap. |
| A03 | parked (exact tower-counter re-entry route obstructed) | Earlier common-continuation and branch-specific searches remain bounded-inconclusive as separately recorded. Activation probe: 256 control tuples × positive levels 1–3 and zero = 1,024 traces, strict LO capped at 128 steps / 2,000,000 leaves; 256 reached the horizon without selecting the trailing branch, 768 selected it earlier, no leaf caps. All 16 tuples surviving all four tests have `a=c=SSS`, with `b,d` arbitrary in the four-control grammar. Lean proves the six-step positive decrement, all-level descent, zero boundary, and 12-step re-arm under arbitrary suffixes. Generic `sss_control_peel_s_payload_suffix_lo` proves `SSS (S c d) y z ->LO^3 c y (d y) (S (S c d) y) z`; for `lift = S SSS`, Lean proves the second and third exact peels as `sss_zero_double_cycle_lo` and `sss_zero_triple_cycle_lo`. Rust matches four exact cases from re-arm through three peels (nine steps, suffix lengths 0–3). Lean proves the resulting payload `zero p2` has three spine arguments and cannot equal any exact `S c d`; this blocks only the same two-argument peel schema, not the LO orbit. A single-instance post-third-peel trace now follows 256 strict-LO steps under a 2,000,000-leaf cap: horizon reached, 13,444 leaves and 247 redexes. All 256 selected addresses are left-only; path depths begin 11,10,12,13,12,13,14,13,14,15,14,16 and end 128,129,130,129,131,132,131,132,133,132,134,135. No exact period 1–64 occurs in the sampled `(spine_args(x), spine_args(y), spine_args(z))` signatures of selected redexes. This is bounded evidence about one orbit/signature, not an unboundedness or nonperiodicity theorem. The new Lean declarations audit to `propext, Quot.sound`; no `sorryAx`/`trustCompiler`. Pinned Rust passes 1,280 decrement, 1,280 full descent, 256 zero boundary, 64 re-arm, 64 zero-cycle, four double-cycle, four third-peel, and 1,024 generic peel checks. Bounded re-entry remains 512 transitions with zero exact-state hits, normal forms, or leaf caps; this excludes only the listed family/horizon. Lean theorem `sss_zero_cycle_state_ne_positive_active` (audit `propext`) shows that the first zero-cycle output cannot re-enter any exact positive tower-counter active state: the final branch has 2 versus 3 S-spine arguments. This excludes only that state family, not other decoders or later orbit returns. No counter semantics, Minsky instruction, second-register invariant, halting observation, or universality result is proved. Evidence: `A01Selector.lean`, `A03_INSTRUCTION_SYNTHESIS.md`, `search/examples/a03_garbage_activation.rs`, `paper/b02-tower-iterator.tex`. | Keep this exact re-entry route parked; reopen only with a distinct decoder or adapter. Main campaign proceeds to B02 archive-aware zero-endpoint analysis. |
| A04 | queued | A03 | Uniform Minsky simulation, no false halts; owner checkpoint for credible full solution |
| B01 | parked (bounded grammars) | `dead-ends/B01-small-marker-adapters.md`; 527 multi-marker continuations / 277,729 ordered pairs through 5 leaves; narrower one-marker grammar through 6 leaves. Local Rust reports no common decoded frame under the listed predicates. | Reopen with a new decoder/state representation or CEGIS refinement; do not enlarge the same grammar blindly. |
| B02 | parked (fixed-body `A A` route obstructed by QQQ) | `B02_COUNTER_ENCODINGS.md`; exact 14-step active core is Lean-proved syntactically QQQ; Waldmann's QQQ theorem gives infinite head reduction, so this body never consumes the saved suffix. Rust confirms all 53 active cores at steps 12–64 for levels 0–8 are QQQ and syntactically identical across levels. This blocks the fixed-body `A A` dispatcher only; alternate B02 encodings remain available. | Reopen only with a distinct active body or a new queue/counter decoder outside the QQQ route; do not extend the same 64-step trace. |
| B03 | parked (bounded direct appender adapter screened) | `B03_TAG_SYSTEMS.md`, `B03_STEP_SYNTHESIS.json`, and `dead-ends/B03-small-step-appender.md`; all 2,056 pure-S step trees through 9 leaves screened for `T0/T1` under `Cell(tag,tail)=S tag tail`. Of 11,221 emitted suffix contexts probed, 9,370 replayed the old tag, 101 reached the new tail, 1,750 were inconclusive; no candidate had every context in both branches reach the new tail. The previous exact A02 relative contexts also replay the old head by Lean theorem `b03_relative_queue_context_replays_old_head`. | Reopen only for a different decoder, tag pair, queue representation, or materially new step grammar. Do not rerun the identical bounded scan. |
| B04 | candidate-breakthrough (scope unresolved; independent work continues) | `FORAGE409_V2_LOCAL_REPLAY.md`; at pinned Forage409 commit `fd31dfb`, locally compiled the full CTS Lean module and imports under Lean 4.33.1. `program_free_cts_halting_iff` audits `[propext, Quot.sound]`; it proves universal CTS halting equivalence along a fixed term-aware selected path of valid S contractions. This is a credible solution candidate under the sponsor's weaker selected-path interpretation. B04's own fixed-LO queue theorem and bounded handler screens remain separate and do not test that controller. | Preserve as a scope candidate; obtain owner review before any public solution claim or submission. The intrinsic portfolio continues under B06 while the scope question is unresolved. |
| B05 | verified-restricted (published polynomial and exact adapter re-entry routes) | `B05_RULE110_GATE.md`, `B05SpineObstruction.lean`, `search/examples/b05_rule110_gate_probe.rs`, and `search/examples/b05_adapter_reentry.rs`. Rust replay checks all eight Boolean neighborhoods: outputs match `D_NAND` states d1/d2 and Rule 110, but every output has zero LO contractions. Lean proves spine-at-least-two preservation, impossibility of reducing `G x y z` to the polynomial's `S w` output, and absence of a spine-at-least-two d2 representative in this algebra. Six A02 adapter traces (old bit 0/1/2 × next bit 0/1) remain active for 96 LO steps with 2,074–2,485 leaves and no exact tower-selector re-entry. These are two scoped route results, not general obstructions. | Reopen only with a different state encoding or a structure-based multi-component decoder at spine arity at least two. Any finite-algebra evaluation is an invariant, not a changing runtime state. |
| B06 | active (bounded control-call arity split; transition grammar open) | `B06NativeCopy.lean`, `B06ArchiveDispatch.lean`, `B06_ARCHIVE_DISPATCH.md`, `paper/b06-archive-dispatch.tex`, the `b06_archive_*.rs` probes, and `dead-ends/B06-direct-W-search.md`. Lean proves the two-shift endpoint chain, generic four-step `Z(BP)` contraction, and arbitrary-cell six-step interface `archiveQueue_cell_dispatch_prefix_lo`: `S S X Y c σ ->LO^6 c Z (q c Z) (X Y c) σ`, where `X=B q`, `Y=T_1 X`, and `Z=T_0 X c`; audit `[propext, Quot.sound]`. Lean further proves `archiveQueue_tower_cell_decrement_lo`: with `X=B q`, `Y=T_1 X`, `A=B X`, and `C_j=T_j A Y`, one eight-contraction macro sends `C_(k+1)` back to the same dispatcher with `C_k`, prepending three history terms and preserving any suffix. Induction in `archiveQueue_tower_countdown_lo` composes the positive decrements to `C_0`; both audits are `[propext, Quot.sound]`. Rust matches 54 generic single-step cases and 45 exact repeated decrements for levels 0--8 with suffix retention; those zero endpoints show no dispatcher re-entry for only the next 64 LO steps under a 250,000-leaf cap. A new `zero_readout_trace` follows the `n=0`, `q=B T_0`, `[v8,T_0]` residual for 16 steps: left-spine redexes throughout, 261 to 664 leaves, spine arity 8--15; no readout is identified, and the sample does not prove divergence. Lean proves `archiveQueue_zero_cell_unfold_lo` and the 15-step `archiveQueue_zero_cell_control_handoff_lo` to `E R (q E R) G Z W V σ` for arbitrary `q` and suffix. It now also proves `archiveQueue_zero_cell_control_handoff_next_lo`, the exact 16th LO contraction replacing `B X (B A)` by `S (B A) (X (B A))` while retaining the control call and suffix; all three audit to `[propext, Quot.sound]`. Rust matches the 15- and 16-step endpoints for five controls and a reducible two-term suffix. Rust also matches the 24-step composite, the 128-step traces across payload levels 0--3, and the six-step interface for an inert variable and `S`, `B`, `T_0`, `T_1`, and `archiveFrame 0`. At level zero all 128 redexes are on the left spine (maximum depth 61); the marker remains once; no whole-state repeat occurs among 129 sampled states; the 250,000-leaf cap is not reached. Repeated local redexes replace one context head with four arguments while preserving the rest exactly at sampled returns. Replacing the head with the six probe cells gives distinct 64-step redex paths and spine profiles, suggesting symbol-sensitive dispatch. A new exact-tree probe starts from all 16 canonical `D(q,c)=S S (B q) (T_1(B q)) c` inputs for `q,c` in `{S,B,T_0,T_1}`; after the generic six-step prefix, none returns within 64 further strict-LO contractions to that dispatcher spine with arbitrary `q`, cell and trailing suffix. The structural parser has constructor and suffix positive controls. This is bounded negative evidence for this dispatcher spine only. The four payload levels share seven repeated-redex offset groups, but their full redex-size traces differ. No finite cell table, closed grammar, decoder/readout, arbitrary-reduction safety, or universal simulation is proved. Direct-W search through 10 leaves/96 steps remains bounded inconclusive. Literature watch records the pinned Aky-lab fixed-controller claim and Forage409 v2 finite-algebra Rule 110 claim; neither is an independently verified intrinsic result. The bounded `q=B` split is now exact `B (B A) Y`; its 32-step tagged replay checks erasure and LO addresses at every step, with nine source `B` occurrences and one duplicated copy. The fixed `q=B` post-handoff path is now Lean-proved for arbitrary caller suffix by `archiveQueue_B_control_post_handoff_fifteen_lo`, ending at `B (B A) Y`; audit `[propext, Quot.sound]`, no `sorryAx`. The pinned Lean modules and targeted Rust release example passed locally; `search/src/symbolic.rs` retains unrelated warnings. New `archiveQueue_base_cell_countdown_lo` generalizes the eight-step cell decrement to `bIter` over any base, and `archiveQueue_tower_pair_cell_countdown_lo` proves the first-return `B³q₀` cell drains to `q₀ A Y`; each audits `[propext, Quot.sound]`. The terminal increment remains unproved: Rust now tests `q₀=S T_i T_1`, `B²q₀`, and cell `q₀ A Y` through `i=32` with exact `8i+10` delay, `q'=Bq`, and rebuilt-cell assertions; for `i≤8` it also covers outer depths 3 and 4. Exact selected-address sequences are asserted for `i=0,1`. The targeted canonical-snapshot probe rejects a fixed state modulo control/cell at `i=1`, then finds for separately seeded parameter snapshots `i=2..8` a 7-argument prefix and 6-argument suffix whose middle record list differs by one triple per parameter increment. The parameter delta from `i` to `i+1` is `C_i=T_i a (T_1 a)`, `z_i=T_0 a C_i`, `w_i=x C_i z_i`, `v_i=x (T_1 a) C_i`. This remains a Rust-tested finite skeleton, not a Lean transition theorem. Full formulas and reproduction are in `B06_ARCHIVE_DISPATCH.md` and the new STATE heading. | derive a fixed-seed runtime recurrence from the bounded two-parameter trace probe, then attempt a Lean LO induction. |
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
