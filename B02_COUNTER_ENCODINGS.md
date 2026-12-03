# B02 — counter-encoding comparison, first checkpoint

## Finite zero-endpoint residual decoder (2026-12-03)

The all-index active-iterator descent now has a named endpoint family
`zZeroActiveResidual`. For fixed `code`, `argument`, and original retained
arguments `args`, Lean proves its spine length is an affine function of the
iterator index. `zZeroActiveResidualIndex_correct` recovers that index by
subtracting the fixed base spine and list contribution, and
`zZeroActiveResidual_injective` proves different finite levels give different
endpoint trees. The LO descent theorem is connected to this residual family.

This decoder applies at the endpoint of the finite macro only. It does not
decode arbitrary later orbit states or establish that the retained history is
traversable. Rust followed four instances for 16 additional strict-LO steps;
those archive traces use code `(A A)B`, whereas the Lean exact phase below is
for code `A A`. This is bounded location evidence and does not extend the
decoder to those later states. The focused pinned-Nix Lean prefix check
completed; new theorem audits contain no `sorryAx` or `trustCompiler`. The
direct `A A` scan below now tests the exact Lean input family.

## Twelve-step fixed-body phase (2026-12-03)

For the fixed zero-endpoint body `A A`, `A = S (SS) (SS)`, the seven-step
endpoint admits five further strict-LO contractions under the full retained
argument suffix. Lean proves `zZeroActiveResidual_twelve_lo_steps` and its
spine corollary: at step 12 the same fixed-endpoint decoder reads `n + 3` for
every initial iterator index, argument, and suffix. The path theorem audits to
`propext, Quot.sound`; the arithmetic corollary adds only `Classical.choice`.
Neither uses `sorryAx` or `trustCompiler`.

The direct Rust checker constructs this exact code `A A` residual with
argument `B` and empty original suffix, then matches the explicitly
transcribed 12-step endpoint and decoder for levels 0--8. A separate archive
trace starts its zero residual at code `(A A) B`; that is a distinct input
family and is not used as verification of this theorem. The theorem remains
a finite fixed-body phase: it supplies no inductive orbit invariant,
dispatcher, or machine transition. The next target is a uniform recurrence
for later phases, with all carried arguments explicit.

## Thirteen-step continuation (2026-12-03)

From the exact 12-step endpoint, LO contracts the leftmost occurrence of
`A (B A)` inside `u = (A (B A)) B`. Writing
`u1 = ((B (B A)) (B (B A))) B`, the next active head is
`(u1 w) ((B u) w)` with the same suffix `[d,r,e,argument] ++ history`.
Lean proves the 13-step path for every iterator level, argument, and retained
suffix; its spine index remains `n+3`. The path audits to
`propext, Quot.sound`, and the index corollary additionally uses
`Classical.choice`, with no `sorryAx` or `trustCompiler`.

The direct Rust run from `zZeroActiveResidual (A A) B n []` independently
matches the transcribed 12- and 13-step endpoints for levels 0--8. This adds
one transition after the seven-step phase result; it does not yet give a
repeatable phase recurrence.

## Fourteenth strict-LO step (2026-12-03)

After the 13-step endpoint, LO contracts the leftmost redex
`S S (B A) X`, where `X=B(BA)`, inside `u1`. Its result is
`S X ((BA)X)`, and the active head becomes
`(u2 w)((B u)w)`, with `u2=(S X ((BA)X))B`; the full suffix
`[d,r,e,argument] ++ history` is preserved. Lean composes the previously
proved 13-step path with this final contraction, for every iterator level,
argument, and initial suffix; the fixed spine decoder is `n+2`. The path theorem audits to
`propext, Classical.choice, Quot.sound`; the decoder theorem uses
`propext, Quot.sound`. Neither has `sorryAx` or `trustCompiler`.

The pinned Rust example now independently matches the exact step-14 tree and
decoder for levels 0--8 while also checking the previous 12- and 13-step
endpoints. This cumulative result extends the named path by one edge but is
still a finite phase observation: no repeatable phase-state recurrence, unboundedness
proof, zero/nonzero test, or machine instruction follows.

## Sixty-four-step spine scan (2026-12-03)

The direct Rust run starts from `zZeroActiveResidual (A A) B n []`, matching
the Lean theorem's code and varying `n` from 0 through 8. It independently
matches the explicit step-12 residual for every tested level and continues
for 64 strict-LO contractions. For each level 2--8, the active-subterm spine
decoder remains defined at all 65 observations and has the same normalized
sequence `index - n`; levels 0 and 1 also return to the decoded range by step
7. The common offsets at steps 12--64 are

```text
3,3,2,3,2,2,1,4,3,3,2,5,5,4,5,4,7,6,7,6,6,5,8,7,7,6,9,9,8,9,8,11,11,10,11,10,10,9,12,11,11,10,13,12,12,11,14,14,13,14,13,16,15
```

The offset is not monotone: it drops immediately after several peaks. The
observed rising envelope suggests an unbounded spine-growth candidate, but a
64-step trace cannot prove unboundedness or a recurrence. This also shows that
the spine scalar alone follows the same sampled trajectory for levels 2--8;
it does not yet provide a zero/nonzero branch. The next target is a symbolic
phase-state recurrence proving or refuting translation invariance, then testing
whether additional structural data separates zero from positive levels.

## Post-endpoint head phase for the `A A` body (2026-12-03)

The strict-LO follow-on did not simply destroy the spine signal. For
`A = S (S S) (S S)` and fixed body code `A A`, Lean proves exact paths from
`zZeroActiveResidual (A A) argument n args` for arbitrary `n`, active
argument, and retained suffix. In the first two steps the spine-based index
drops from `n` to `n-1` when `n>0`; the third step restores it to `n`. A
further four steps give a seven-step path whose decoded spine index is `n+1`.
These are actual strict-LO paths with the full suffix retained.

This is a promising local counter/phase primitive, but not yet a counter
instruction: the output head is not proved to re-enter the original residual
family, and no zero/nonzero branch distinction, data-preservation invariant,
or repeatable machine transition follows. The direct Rust checker now
constructs the exact `A A` zero residual and matches its 12-step endpoint for
levels 0--8; it also follows 64 additional steps. A separate archive-macro
trace uses code `(A A)B`, so its 16-step sample does not independently check
the `A A` Lean theorems. At level 0 the checked natural decoder underflows
after two steps, while Lean's natural subtraction convention yields zero; this
is an endpoint boundary, not a zero-test theorem. The adjacent archived body
`S A (A A)` does not obey
the same local spine pattern, so do not generalize this phase beyond the
fixed `A A` body. The archive-macro trace uses code `(A A)B` and remains a
separate check. Next determine whether the fixed-body phase admits a uniform
continuation invariant under further strict-LO reductions.

Status: active, 2026-12-02. This is a scoped comparison of the currently
verified encodings; it does not establish a universal counter architecture.

## Raw Zachos tower pair

The natural active-pair interpretation is `(T_k,T_l)`, represented by the
term `T_k T_l`. Its verified root behavior is

```text
T_(k+1) T_l  ->  S T_l (T_k T_l)
T_0     T_l  ->  T_(l+1) T_(l+1).
```

The first branch preserves the right tower in the active subterm and records
it in a frozen frame. The zero reset changes the right coordinate from `T_l`
to `T_(l+1)`. Lean now proves
`ztower_reset_does_not_preserve_right_rail`: the reset result is not the
putative state `(T_(l+1),T_l)`, for every `l`. Its proof uses the exact tower
leaf formula and `omega`; the printed axiom dependencies are
`propext, Quot.sound`. The pinned Nix Lean command successfully compiled the
source prefix through this declaration and printed its axiom audit. A full
`Foundation.lean` pass was stopped after 10 minutes while processing later
audits; no whole-file completion is claimed. This rules out the direct
interpretation of the two
active towers as independent registers with the right register preserved by
the zero branch. It does not rule out decoding the right value from the
generated frame history or changing the pair representation.

## Archive-aware configuration candidate

To retain the information that the raw pair reset changes, `zConfigCode`
encodes a finite list of frame labels followed by an active tower pair:

```text
zConfigCode([], k, l)       = (T_k T_l)
zConfigCode(r :: rs, k, l) = S T_r (zConfigCode(rs, k, l)).
```

Lean proves `zConfigCode_injective`: both the archive labels and active
indices are uniquely recoverable from the complete syntax. `ztower_ne_frame_head`
uses parity of leaf counts to distinguish a tower from an archive-frame head;
`ztower_injective` recovers each index. A companion theorem
`ztower_counter_macro_has_injective_code` identifies the exact state reached
by the existing countdown macro with
`zConfigCode (List.replicate k l) (l+1) (l+1)`. The decoder theorem reports
`propext, Quot.sound`; the macro-code identity reports `propext`. Both were
compiled in a focused pinned-Nix Lean run through their declarations. The
full `Foundation.lean` audit was not completed, as noted above.

This closes the syntax-level encoding/injectivity obligation for the frozen
archive family. It does not show that an encoded archive can be traversed or
that a stored value can be reactivated as a counter while keeping the active
registers isolated.

The existing pinned Rust trace was run for eight steps from the canonical
seed. It reports one redex per state and parses the archive and active pair
through each transition. For the `l=2` cycle, the trace reaches
`frames=[1,2,2], active=(0,2)` at step 5, resets to
`frames=[1,2,2], active=(3,3)` at step 6, then starts a new countdown with
`frames=[1,2,2,3], active=(2,3)` at step 7. This is an empirical trace of the
archive decoder, consistent with the Lean injectivity theorem; it does not
test traversal of a saved frame.

## One-frame reactivation attempt

Lean proves `zConfigCode_frame_application_exposes_two_steps` for every frame
label, archive list, active pair, and supplied argument. After the root step
that applies a frozen `S T_r _` frame, the saved tower side and encoded-body
side each admit a contextual reduction. The theorem is axiom-free. It does
not assert which step strict LO selects.

The pinned Rust example `search/examples/b02_archive_reactivation.rs` checks
18 configurations with frame depths 1–2 and indices `k,l=0..2`, supplying
`S` as the frame argument. In all cases the immediate LO redexes include the
saved-tower side and a redex under the encoded-body side; strict LO selects
the saved-tower side first. All 18 traces then reached 32 further LO steps
without a selected address beginning with `R`, normalizing, or hitting the
2,000,000-leaf cap; final sizes ranged from 221 to 289 leaves. Some
contractions were at the root, so the body was not necessarily unchanged. A
focused case `frames=[0], k=l=0` was extended to 512 further steps: it again
reached the horizon with no selected address beginning with `R` or leaf cap,
at 7,603 leaves. This records selected-address locations only; it does not
show that the body remained inert or that its computation was starved.

## Exact activation of a zero-labelled frame body

For arbitrary terms `code` and `a`, write `p = zB a`, `q = code a`, and
`d = (a p) q`. Lean proves the exact five-step reduction

```text
(zA a) q  ->^5  q d ((a q) d).
```

The theorem is `zA_frame_reactivation_steps` and has no axiom dependencies.
It exposes `code a` as the function at the head of the residual. Thus the
earlier absence of selected addresses beginning with `R` is compatible with
the body being copied into the active left function spine by root steps. A
pinned Rust regression independently matched the exact residual and the
leftmost-outermost addresses `[L, L, root, L, root]` for eight combinations:
four normal arguments (`S`, `SS`, `T_0`, `T_1`) and two encoded bodies. This
proves neither an infinite traversal nor a machine instruction.

## Positive-label frame activation

For every `n`, body `code`, and argument `a`, put `q = code a`. The positive
frame has the exact strict-leftmost-outermost macro

```text
(T_(n+1) a) q  ->LO^2  (a q) ((T_n a) q).
```

Including application of the outer frozen frame gives
`(S T_(n+1) code) a ->LO^3 (a q) ((T_n a) q)`. The Lean theorem
`zPositive_frame_reactivation_lo` proves the two-step macro for arbitrary
terms, and `zPositive_frame_full_reactivation_lo` proves the framed
three-step path. Both audit to `propext` through the existing spine
infrastructure; neither uses `sorryAx`. Rust checked the exact residual and
selected paths for `n=0..2`, four normal arguments (`S`, `SS`, `T_0`, `T_1`),
and two encoded bodies: 24 cases.

This is a precise activation rule, but it is not a pop operation. The
continuation receives `q` and the decremented iterator `(T_n a)q`; that
iterator can keep LO reduction in the left component. In 18 bounded probes
(frame labels 0, 1, 2 crossed with arguments `S`, `SS`, `SSS`, `T_0`, `T_1`,
`T_2`), strict LO reached 512 steps without selecting a redex directly in
the original right body field, normalizing, or hitting the 2,000,000-leaf
cap. Leaf counts ranged from 7,565 to 16,265. This path-location test does
not track duplicated copies of the body and proves neither starvation nor
archive traversability. The next useful obligation is to follow and decode
those copies under the continuation, rather than treating a direct-right
path test as an origin invariant.

The continuation `SS` gives a sharper explanation of the selected path.
For every `n`, the four-step full-frame prefix reaches
`(S h)(q h)`, where `q=code SS` and `h=(T_n SS)q`. Lean theorem
`zPositive_SS_body_postponement` also proves `S h` is not normal for every
`n`, since the saved iterator `h` itself has an S-step. Under the strict-LO
definition, reduction cannot descend into the right child `q h` while the
left child `S h` remains reducible. For labels 1--3 Rust verifies the next
selected address is exactly `LRL`, inside `h`. This is a quantified
postponement fact for this continuation, not a global starvation or
non-universality result; the iterator may later change shape and enable body
evaluation.

The iterator/continuation pair has an exact finite recurrence. Fix `code`,
let `q=code SS`, `h_n=(T_n SS)q`, and `W_n=(S h_n)(q h_n)`. Lean proves

```text
W_(n+1) ->LO^3 S W_n (q h_(n+1)).
```

Thus after `n` such peel transitions the residual is a nested S-history
`H_0=W_0`, `H_(n+1)=S H_n (q h_(n+1))`; the exact strict-LO path
`W_n ->LO* H_n` is proved by induction. The term-size decoder is also exact:

```text
leaves(H_n) = n^2 + (2 leaves(code)+13)n + 3 leaves(code)+21.
```

For fixed `code`, these sizes are strictly increasing, so Lean proves
`zPositive_wait_history_injective`. The unwind and recurrence audit to
`propext`, `Classical.choice`, and `Quot.sound`; the leaf formula and decoder
have only `propext` and `Quot.sound`. This decodes the finite iterator index
in this specific family, but it is not a uniform machine-state invariant:
the residual at zero and the subsequent evaluation of the accumulated body
copies remain open. Rust independently checked each three-step recurrence
for `n=0..3`.

### Strict-LO zero endpoint of the SS wait state (2026-12-03)

The positive-level wait recurrence ends at
`W_0 = (S h)(q h)`, where `q = code SS` and `h = (T_0 SS)q = (A SS)q`.
Lean now proves the zero frame's five-step activation is itself strict LO,
`zA_frame_reactivation_lo`. Lifting it beneath the outer `S` and retained
right continuation gives `zZero_wait_boundary_lo`:

```text
W_0 ->LO^5 S (q d ((SS q) d)) (q h)
p = SS SS, d = (SS p) q
```

The general frame theorem audits to `propext`; the wait-state theorem audits
to `propext, Classical.choice, Quot.sound`. Neither uses `sorryAx`. The local
Lean source-prefix compiled both declarations.

Rust independently matched the five-step residual and selected addresses
`[LRL, LRL, LR, LRL, LR]` for `code = zConfigCode [] 0 0` and for
`code = zConfigCode [0] 0 0`. Starting afresh from each `W_0`, it also ran a 512-step
leftmost-outermost trace (including the five-step prefix), with a
2,000,000-leaf cap. Both traces reached the horizon without normalizing or
hitting the cap. For all 512 selected
addresses in each trace, the address began `LR` and contained only `L`
thereafter (zero violations). Maximum selected depths were 134 and 135;
final sizes were 10,180 and 10,116 leaves, with 580 and 583 redexes.

This is bounded path evidence: it shows the tested orbit continues selecting
inside the left iterator branch after the exact zero macro. It does not prove
infinite descent, non-normalization, or that the duplicated code copies are
never evaluated. The next obligation is to derive a code-dependent state
decoder for the residual `S (q d ((SS q) d)) (q h)` and follow those copies.

### Positive outer archive frame after the zero boundary

The first three strict-LO steps after the zero macro can now be characterized
when the stored code begins with a positive frame. Let
`code = S T_(n+1) body`, `q = code SS`, and `q_body = body SS`. With
`h=(A SS)q`, `p=(SS)(SS)`, `d=(SS p)q`, and `r=(SS q)d`, Lean proves the
composed eight-step path

```text
W_0(code) ->LO^8 S ((((SS q_body) (T_n SS q_body)) d) r) (q h).
```

The first five steps are the zero-boundary macro. The next three are the
positive-frame application under both generated continuations. The residual
retains `q` in the right branch and separately exposes `q_body` and its
decremented iterator in the active left branch. This distinguishes the stored
frame code from its applied body copy; it is not yet a pop operation or a
machine-state decoder. `zPositive_frame_application_with_suffix_lo` handles
both suffixes parametrically, while
`zZero_wait_positive_archive_unfold_lo` composes the case into `W_0`. The
focused Lean source-prefix check reports `propext` for the local three-step
lemma and `propext, Classical.choice, Quot.sound` for the composed theorem;
neither reports `sorryAx`.

The Rust example independently matched the full eight-step residual for
outer labels 1 and 2, with archive bodies `zConfigCode [] 0 0` and
`zConfigCode [0] 0 0`. Both
selected-address traces were
`[LRL, LRL, LR, LRL, LR, LRLL, LRLLL, LRLL]`. This verifies those concrete
instances and the exact residual shape; the quantified Lean theorem supplies
the arbitrary `n` and body result. Next derive a decoder or recurrence for the
new nested active term and track both the applied body copy and retained `q`.
The zero-labelled outer-frame case and a reusable counter invariant remain
open.

Two more strict-LO contractions of that residual are now exact. Put
`v=(T_n SS) q_body`. Lean theorem
`zPositive_wait_active_push_lo` proves the general two-step rule

```text
S ((((SS q_body) v) d) r) right
  ->LO^2 S (((v d) ((q_body v) d)) r) right.
```

Composing it with the eight-step archive theorem gives
`zZero_wait_positive_archive_push_lo`, a ten-step path from `W_0` to
`S (((v d) ((q_body v) d)) r) (q h)`. The active left function is now the
decremented iterator applied to `d`; the instantiated body and both
continuations are retained as arguments. Lean audits for the generic and
composed results are `propext, Classical.choice, Quot.sound`, with no
`sorryAx`. Rust matched the ten-step residual for outer labels 1 and 2 with
the same two archive bodies; the address sequences were
`[LRL, LRL, LR, LRL, LR, LRLL, LRLLL, LRLL, LRLL, LRL]`. This gives a more
precise next target: characterize `v d` uniformly down to `n=0`, while
tracking the retained `q_body`, `d`, `r`, and `q h`. It still proves no
counter interpretation or archive traversal invariant.

## Uniform active-iterator descent to the zero endpoint (2026-12-03)

The active argument can now be tracked through every positive iterator layer,
with an arbitrary finite list of retained arguments. `zApplyArgs` applies a
term to a list from left to right. For `q_b = body SS`, let
`v_j = (T_j SS) q_b`; for an active argument `d`, let
`g_j = (q_b v_j) d`. The Lean theorem
`zPositive_active_iterator_drain_args_lo` proves, for every `j` and every
retained list `G`, the exact four-step strict-LO transition

```text
S (appArgs (v_(j+1) d) G) right
  ->LO^4 S (appArgs (v_j d) (g_j :: G)) right.
```

The theorem `zPositive_active_iterator_descends_to_zero_lo` composes these
transitions by induction for all starting indices `n`. Its history list is
`[g_0, g_1, ..., g_(n-1)] ++ G`: every newly generated continuation is
prepended during descent, so the final ordering is explicit and no prior
argument is erased. At zero,
`zZero_active_iterator_drain_args_lo` gives the five-step strict-LO path

```text
S (appArgs (v_0 d) H) right
  ->LO^5 S (appArgs (q_b d_0 ((SS q_b) d_0)) (d :: H)) right,
d_0 = (SS (SS SS)) q_b.
```

The composed theorem `zPositive_active_iterator_to_zero_activation_lo`
combines the all-level descent and the zero macro. In the ten-step outer
archive residual, `right = q h` remains unchanged throughout this active-left
subtrace; `q_b`, the applied argument `d`, and the entire generated history
remain in the left term. The list-context helper audits to
`propext, Quot.sound`; the four iterator theorems kernel-check in the pinned
local Nix/Lean environment and audit to
`propext, Classical.choice, Quot.sound`. No `sorryAx` or `trustCompiler`
appears.

The Rust example `search/examples/b02_zero_wait_base.rs` matched the exact
residual after each four-step positive drain and the final five-step zero
activation for starting indices 0, 1, 2, and 3. In all cases the earlier
ten-step archive prefix also matched exactly. The generated LO paths differed
with the accumulated suffix depth, as expected; no leaf cap or normalization
was involved in these short traces. This closes the current finite-macro
characterization target, but it does not show that the history is traversable,
that `q_b` is a decoded counter, or that the resulting orbit simulates a
program. The zero-labelled outer archive and a reusable state/data invariant
remain open.

## Existing alternatives and their boundaries

- **Nested passive frames.** `S r (S label body)` is an injective syntactic
  storage shell. Lean proves reductions lift through it when stored fields
  are normal, and that any step remaining within this frame shape changes only
  `body`. It protects data but does not itself update either stored field.
- **Two-rail continuation frames.** The one-marker continuation grammar
  covered 351 candidates and 123,201 ordered pairs, with counters 0, 1, and 2
  under 64 head steps and 1,024 leaves. It found no fixed-arity,
  `S (p r) (q r)`, equal-rail, or reversed-field decoder. This is bounded
  evidence for that grammar only.
- **Church-like tower iterators.** Lean proves the positive predecessor
  iterator and the distinct zero residual for arbitrary indices and
  continuations. With the tested S continuation, the positive branch dispatches
  the predecessor to two continuation calls; the zero branch has a different
  residual and the current results give no common decoded machine state.

These routes establish exact primitives and limited data preservation, but
none yet supplies increment, a reusable zero/nonzero dispatch, or a
two-register invariant.

## Next discriminating candidate

During a positive countdown, `T_l` is retained both as the right active
tower and in each newly frozen `S T_l _` frame; on reset the active pair is
`(T_(l+1),T_(l+1))`. The injective decoder recovers old `l` and spent `k` from
the complete term. Positive frames now have exact activation and suffix
macros, including the positive outer-frame case after the zero boundary.
The positive iterator drain is now characterized through zero with all
generated suffixes retained. Next test whether the history list admits an
injective state/data decoder compatible with later strict-LO steps, including
the zero-labelled outer archive case. A failure of that proposed decoder must
be recorded as an encoding obstruction only; do not infer impossibility of
other counter representations or a general non-universality result.

## Fixed-body `A A` endpoint enters QQQ — 2026-12-03

The exact active core after the Lean-proved 14-step strict-LO prefix is
`(u2 w)((B u)w)`, with `B=SS`, `A=SBB`, `BA=B A`,
`u=(A(BA))B`, `p=BB`, `w=(B p)u`, `x=B(BA)`, and
`u2=(S x ((BA)x))B`. `zZeroActiveResidual_fourteen_core_qqq` proves its
syntactic membership in QQQ: each of the three left-associated factors
contains a `Q` subterm, a pre-redex subterm `(S a b)`. An isolated Lean file
containing an exact copy of the declaration and its term definitions passed
the pinned Lean 4.33.1 kernel and its axiom print was empty. The broader source
prefix did not reach this declaration before it was stopped after about ten
minutes.

Waldmann's QQQ criterion, recalled as Theorem 4 in *Dance of the Starlings*,
says every QQQ term has an infinite head-reduction sequence. Thus this exact
active core cannot reach a head normal form. With the saved suffix attached
outside the core, strict leftmost-outermost reduction remains inside the
active core and never consumes the suffix. The Rust trace independently
checked observations 12–64 for levels 0–8: all 53 active cores at each level
were QQQ under the pinned recognizer, all were classified non-normalizing,
and their complete syntax was identical across levels. The example passed in
the pinned local Rust shell.

This is a structural obstruction to the fixed-body `A A` dispatcher/calling
convention: its saved suffix cannot become an active counter or instruction
stream after this endpoint. It is not an impossibility result for other B02
encodings or for pure-S universality. The newly found external universality
claims are recorded in `A00_PRIOR_ART_RECONCILIATION.md`; they trigger the
portfolio's owner-review stop before further campaign work or public solution
submission.
