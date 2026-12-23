# B06 — archived tower increment and shared-continuation dispatch

Status: **verified restricted macro; machine closure open**.

## Latest readback: arbitrary finite cell ladder; concrete trace through step 364 — 2026-12-05

The uniform stored-cell rule peels the concrete nested sequence through step
268. The tower-one continuation then gives a uniform ten-contraction route to
step 278. At that endpoint, the active tag has the form `(T₀ q) tailCell`.
The new theorem `b06NestedTaggedDispatch_T0_tag_two_contractions` proves its
two-step readback for arbitrary payload, continuation, argument, and history.
Composing it with the Bq-tag recurrence gives step 282; the existing six-step
Bq-cell return rule then applies. The full theorem
`b06NestedTaggedDispatch_step278_to_step288` is uniform in the stored cell,
caller argument, and history, and audits `[propext, Quot.sound]`.

At step 288 the active tag is `q (B q) tailCell`, with
`q = B (B S)` and `tailCell = S (B q) cell`. The new generic
`b06NestedTaggedDispatch_step288_to_step292` composes two exact
two-contraction readbacks. The first exposes `B q` as the call tag, moves the
stored `tailCell` into the continuation, and prepends the completed
payload/argument terms to history. The second rotates `tailCell` into the tag
and restores the `q tailCell` payload. Their composition with the step-278
route is `b06NestedTaggedDispatch_step278_to_step292`, a uniform 14-step
theorem in the stored cell, caller argument, and history. Both new theorems
audit `[propext, Quot.sound]`.

From step 292, a four-contraction readback of the `S(Bq)cell` tag followed by
a four-contraction bare-S-tag split yields step 300. The first macro reaches
`C(S,S,Bq,tailCell;H_{296})` and prepends four history terms; the second
reaches `C(Bq,cell,(S(Bq))tailCell,(q tailCell)((S(Bq))tailCell);H_{296})`
without changing history. Lean proves both uniformly. Their composition with
the prior segment is the 22-contraction theorem
`b06NestedTaggedDispatch_step278_to_step300`, uniform in stored cell, caller
argument, and history; its audit is `[propext, Quot.sound]`.

At step 300, the Bq-tag dispatch and stored-cell tag split compose into four
more contractions. `b06NestedTaggedDispatch_step300_to_step304` is uniform in
stored cell and history, adds the exact terms `(q argument298)(cell
argument298)` and `argument300` to history, and returns to an S-tagged call.
Composing with the preceding segment gives
`b06NestedTaggedDispatch_step278_to_step304`, a uniform 26-contraction
theorem; both new declarations audit `[propext, Quot.sound]`.

The full pinned Lean module compiled without errors, `sorryAx`, or
`trustCompiler`. Rust asserts exact raw terms and complete decoded tuples at
steps 302 and 304. History is 140 at 302 and 142 at 304. Evidence:
`search/results/b06-300-304-bq-cell-return-2026-12-05.txt`.

The step-304 continuation has the exact spine `S (B q) b a298`. The new
uniform theorem `b06NestedTaggedDispatch_S_tag_stored_cell_tail_two_contractions`
reads that stored spine into the next fields and history. Composing it with
the preceding route gives `b06NestedTaggedDispatch_step278_to_step306`; the
existing Bq-tag and S(Bq)-cell rules then extend the route to step 310 in
`b06NestedTaggedDispatch_step278_to_step310`, for 32 contractions total.
The new composed theorem audits are `[propext, Quot.sound]`. Rust asserts
exact raw terms and decoded fields/history at steps 306, 308, and 310, with
history lengths 143, 143, and 145. Evidence:
`search/results/b06-304-310-stored-spine-dispatch-2026-12-05.txt`.

This remains a finite selected route plus uniform local rules, not an
inductive orbit, machine instruction, or universality result. Frontier15
remains closed.

The existing six-contraction cell return is now generalized to arbitrary
finite depth. `b06CellNest` defines `N_0(c)=c` and
`N_{n+1}(c)=S(Bq)N_n(c)`; `b06CellLadderRunData` recursively records each
argument and ordered-history update. The theorem
`b06NestedTaggedDispatch_cell_ladder_n_six_contractions` proves that a call
with continuation `N_n(c)(S(Bq)d)` reaches `c(S(Bq)d)` in exactly `6n`
strict-LO contractions. It audits `[propext, Quot.sound]`.

Composing the ladder with the existing seed-to-step-234 route proves
`b06NestedTaggedDispatch_cell_ladder_n_to_step234`, exactly `6n+24`
contractions, uniform in depth, tail, argument, and history. It also audits
`[propext, Quot.sound]`.
The intermediate `b06NestedTaggedDispatch_cell_ladder_n_then_seed_eight`
packages the seed return in exactly `6n+8` contractions.

The Rust trace from step 310 confirms that its continuation is a five-layer
nest over the tower-one seed and asserts exact raw terms and decoded states at
312, 314, 316, 340, 348, and 364. History sizes are 146, 146, 148, 160, 162,
and 171. The depth-five schema matches the trace; one Lean composition from
the original step-278 input through step 364 has not been added. Evidence:
`search/results/b06-finite-cell-ladder-n-and-step316-2026-12-05.txt`.
Arbitrary finite depth changes the starting term; it does not prove one fixed
term regenerates an unbounded stack or simulates computation. Frontier15
remains closed. Next inspect the step-364/base-cell continuation.

## Prior second readback ladder through step 234 — 2026-12-05

The six-step stored-cell ladder reaches its seed at step 210. From the exact
step-210 shape with continuation `T_1(q) inner`, existing tower-one, fixed
`B(BS)` control, stored `S(Bq)` continuation, and `Bq` tag rules compose into
the uniform theorem `b06NestedTaggedDispatch_step210_to_step218`. It proves
eight strict-LO contractions for arbitrary tail cell, caller argument, and
history. It audits `[propext, Quot.sound]`; the full pinned Lean module
compiled without errors, `sorryAx`, or `trustCompiler`.

The eight-step theorem to 218 composes with a uniform sixteen-step theorem
from 218 to 234, giving `b06NestedTaggedDispatch_step210_to_step234`, a single
Lean-verified 24-contraction route uniform in tail cell, caller argument, and
history. On the concrete route history grows from 101 to 112 entries. The
Rust probe prints widened S-headed parser fields at each intermediate
contraction; this parser accepts any S-headed spine with at least four
arguments, so those diagnostics do not establish a closed grammar. Evidence:
`search/results/b06-210-234-second-ladder-2026-12-05.txt`.

This extends only a finite selected path and a uniform local theorem. It is
not an inductive orbit, machine instruction, or universality proof. Next
derive a symbolic successor from step 234. Frontier15 remains closed.

## Prior cell-ladder replay through step 210 — 2026-12-05

From the exact step-186 S-seed state, Lean proves the reusable theorem
`b06NestedTaggedDispatch_S_Bq_cell_ladder_six_contractions`. For arbitrary
payload, history, and successive stored cells, it replaces continuation
`((S(Bq))cell)((S(Bq))tailCell)` with `cell((S(Bq))tailCell)` in six
leftmost-outermost contractions, updates the argument, and prepends three
history terms. The theorem audits `[propext, Quot.sound]`, and the full
pinned Lean module compiles without `sorryAx` or `trustCompiler`.

The focused Rust replay applies this shape four times with the concrete cells
`c94 -> b_term -> arg16 -> u -> seed`, holding `c178` fixed. Exact raw terms
and decoded tuples match at steps 192, 198, 204, and 210; history grows from
89 entries at 186 to 101 at 210. This is four empirical applications of the
generic six-step rule, not a single Lean 24-step composition theorem. Evidence:
`search/results/b06-186-210-cell-ladder-2026-12-05.txt`.

The result remains a finite route with a uniform local macro. It proves no
inductive orbit closure, machine instruction, or universality theorem. Next
inspect the step-210 continuation/cell for another successor macro or a
precise closure obstruction. Frontier15 remains closed.

## Prior wrapped-payload readbacks through step 186 — 2026-12-05

The concrete S-seed route now has Lean readbacks through contraction 186. From
step 170, a 16-contraction composition performs an active-tag spine split,
the `Bq` recurrence, an `S(Bq)c` cell readback, a four-argument continuation
readback, and the existing eight-step stored-spine macro. The composition
reaches its required stored-spine input at step 178 and ends at 186. Its new
Lean theorem audits `[propext, Quot.sound]`; the full pinned module compiles.
Focused Rust replay asserts exact raw terms and complete decoded tuples at
every even step 142–178 and the step-186 endpoint. History grows to 89 entries
at step 186. See
`search/results/b06-140-186-seed-spine-return-2026-12-05.txt`.

This is a finite route with local uniform macros, not an inductive orbit,
machine instruction, or universality proof. Next inspect the step-186
continuation and cell shapes for another composable return or a closure
obstruction.

## All-index tower-pair terminal return — 2026-12-04

`B06ArchiveDispatch.lean` now proves `archiveQueue_tower_pair_terminal_return_lo`
for every tower index. Starting at the generic queue dispatcher with the
tower-pair cell, seven strict leftmost-outermost contractions expose
`T_i a (T_1 a)`. Every positive layer lowers the index in eight contractions
and prepends three retained terms. The zero cell re-arms the dispatcher in
three contractions, with the generated history, previous dispatch records,
and caller suffix preserved. Thus the theorem path has `7 + 8i + 3 = 8i+10`
steps. The five new Lean theorem audits report `[propext, Quot.sound]` and the
module compiled locally with Lean 4.33.1.

The Rust probe independently checks the exact full endpoint and `8i+10`
first-return delay for 51 cases: `i=0..32` at outer B-depth 2, and depths 3
and 4 for `i<=8`. The largest sampled state has 43,257 leaves. This is one
deterministic queue orbit with retained garbage. It does not establish a
conditional gate, machine instruction, computation model, or universality.
The repeatable-cycle theorem below supersedes the previous next-step note.

## Arbitrarily repeatable B-depth cycle — 2026-12-04

Define the canonical queue cell for control `q` by
`X A Y`, where `X=B q`, `A=B X`, and `Y=T_1 X`. The all-index terminal
return composes with the generic arbitrary-base countdown: when
`q=B^m(S T_i T_1)`, the initial cell is `B q A Y`. The countdown peels its
`m+1` B layers, retaining every generated three-term block, until the cell is
`(S T_i T_1) A Y`. The terminal return then advances the control to `Bq` and
rebuilds the canonical cell.

Lean proves this one-cycle theorem for every `i,m` and caller suffix, then
inducts to any finite number of repetitions. It records the exact suffix
order across all cycles. The resulting control leaf count is its initial
count plus `2n` after `n` cycles. The one-cycle, iterated-cycle, and two
control-size audits use `[propext, Quot.sound]`.

The focused Rust trace starts from the first terminal return and scans 512
additional LO contractions for each `i=0..8`. Across 46 detected canonical
returns it checks `q -> Bq` and exact full-cell reset. Lean now proves that a
cycle from B-depth `m` costs `8m+8i+18` contractions and that `n` cycles cost
`4n^2+(8m+8i+14)n`, with all history and the caller suffix retained in the
path. The Rust trace starts at `m=3`, giving the observed instance
`4n^2+(38+8i)n`; all 46 cached returns agree. The maximum sampled state was
48,549 leaves. This is a repeatable counter-like growth orbit with retained
garbage; it still has no conditional data operation or universal-machine
simulation.

## Unrestricted contextual rewrite leaves the canonical cell family — 2026-12-04

For a canonical dispatcher state, write `X=Bq`, `A=BX`, and `Y=T_1 X`; its
active cell is `X A Y`. The subterm `X A` is itself an S-redex because
`X=(S S)q`. Contracting that redex in its context gives

```text
X A Y  ->  (S A) (q A) Y.
```

The full dispatcher has this redex at address `RL` when there is no caller
suffix: the outer `R` enters the cell and `L` selects `X A`. A suffix of
length `r` adds `r` left turns, giving address `L^r RL`. The rewrite leaves
the dispatcher's outer `S S X Y` prefix and caller suffix unchanged. Lean
proves the contextual step for arbitrary `q` and suffix, and proves the new cell is not
`archiveQueueCanonicalCell q'` for any `q'`: its left-spine arity is 3,
whereas every canonical cell has arity 4. The theorem audit is
`[propext, Quot.sound]`, with no `sorryAx`. A focused Rust replay checks six
control terms and suffix lengths zero through three (24 cases), including
the address shift, exact contractum, preserved control/suffix, and arity
change.

This is a precise non-closure result for the strict canonical-cell grammar
under arbitrary contextual reduction. It is not a disproof of the selected
leftmost-outermost orbit (which does not choose this redex at that state), of
a grammar that includes the escaped state, or of U1/U2 universality. Next
derive the selected-LO cycle-length recurrence, then test further
relayed-payload dispatch and zero-history alternate reductions.

## Construction

Let `B = S S`, `T_0 = S B B`, and `T_(n+1) = B T_n`. The exact root redex

```text
S S B T_n  ->  (S T_n) (B T_n)  =  S T_n T_(n+1)
```

creates a normal, under-applied S frame containing both adjacent tower
levels. `B06NativeCopy.lean` proves this one-step contraction, normality for
every level, the tower leaf formula `|T_n| = 5 + 2n`, and distinctness of the
two stored levels. `b06_archive_increment` independently checks the exact
tree and full leftmost-outermost normality for levels 0 through 32.

Apply the archived frame to `S x`:

```text
I_n(x) = (S T_n T_(n+1)) (S x)
       -> T_n (S x) (T_(n+1) (S x)).
```

This composes directly with the existing A02 zero/nonzero tower dispatcher.
Write `Y_j = T_j (S x)`.

- At zero, six leftmost-outermost contractions reach
  `Y_1 q ((S x) Y_1 q)`, where `q = (S x) (B (S x)) Y_1`.
- At positive level `k+1`, four contractions reach `x p (Y_(k+2) p)`,
  where `p = T_k (S x) Y_(k+2)`.
- The zero residual itself re-enters the positive selector with the retained
  suffix. Three more contractions reach `x p0 (q p0) w`, where
  `p0 = T_0 (S x) q` and `w = (S x) Y_1 q`.

Thus both branches reach the same continuation marker `x`; the zero case
retains an extra explicit suffix. Lean proves all three leftmost-outermost
paths for arbitrary `x` and every positive level. The path theorems audit to
`[propext]`; the zero-to-callback theorem also uses `[Classical.choice,
Quot.sound]` through the existing suffix-lifting result. No `sorryAx` occurs.
The Rust replay matched exact residual trees for zero through level eight; at
the zero callback, the marker occurs 17 times, and at positive checkpoints it
occurs six times.

## Residual decoder and passive suffix

The two post-dispatch forms admit a structural discriminator when they share
the same continuation `x`. `spineArgs` records arguments along the left
spine. The positive residual has
`spineArgs(x) ++ [p, Y p]`; the zero callback has
`spineArgs(x) ++ [p0, q p0, w]`. Thus their relative spine arities are two
and three, even when `x` is itself an applied term. Lean proves the exact
lists and syntactic inequality. This separates these two families only; it
is not a decoder for arbitrary reachable terms.

Lean also carries an arbitrary finite argument suffix unchanged through the
positive dispatch and the full zero callback. This includes a passive second
register outside the active counter prefix. The theorems audit to
`[propext, Classical.choice, Quot.sound]`, inherited from generic strict-LO
suffix lemmas. Rust independently checks a distinct register marker: it
remains present exactly once through levels zero through eight, and the
relative spine arities match. This is selected leftmost-outermost preservation
along the specified finite path; it does not prove protection under arbitrary
reductions or through repeated machine transitions.

## One continuation relay

Take the common continuation itself to be another archive frame
`F_m = S T_m T_(m+1)`. One more native contraction consumes the positive
callback's two active arguments and opens `T_m p (T_(m+1) p)`, retaining the
recursive argument and passive suffix. On the zero callback it opens the
same-shaped pair with payload `p0`, while retaining both `q p0` and the
zero-case suffix `w` as trailing arguments. Lean proves both one-step relay
theorems for every tower level. Rust matches 32 positive relays (outer level
1–8, next-frame level 0–3) and four zero relays (next-frame level 0–3); the
separate register marker remains exactly once in every case.

This establishes that the callback can open a second archived tower pair in
one selected step. It does not show that the resulting payload is a valid
continuation for another zero/nonzero dispatcher, that the configuration
grammar closes, or that arbitrary reductions preserve the intended readings.

## Payload countdown with retained history

Define `P_(k,q) = T_k (S F_q) seed`, where `F_q` is a fixed archive frame.
For any positive payload index `k+1`, the active positive dispatcher rebuilds
the same active pair with payload `P_(k,q)` and appends three history terms.
The exact selected trace takes six LO contractions: two for the outer tower
iterator, three for the payload's positive S dispatch, and one to reactivate
the archive frame. At the zero outer boundary, the payload index still
decreases and the pair is rebuilt, but the iterator retains an extra term;
the exact trace takes eleven contractions and appends four history terms.

Lean proves both arbitrary-suffix path theorems. They audit to
`[propext, Classical.choice, Quot.sound]`, with no `sorryAx` or
`trustCompiler`. Rust independently matches 12 positive cases (frame level
1--4, payload index 1--3) and four zero cases (payload index 1--4); in every
case a separate passive-register marker remains exactly once. These finite
checks corroborate the exact formulas, not universal machine closure.

The countdown is proved for positive payload indices. The positive-outer
payload-zero case has a frame-valued-seed handoff below; the outer-zero
boundary, a closed grammar/readout across repeated steps, and the behavior for
other seeds remain unresolved. The zero branch's accumulated history may also
activate under other reductions. The decrement lemma does not establish
arbitrary-reduction safety or universality.

## Zero-payload frame handoff and relay

For a positive outer counter, choose the zero payload seed to be another
archive frame `F_r`. After the outer iterator and the payload's zero iterator,
the seed is applied to the zero tail, pending callback, and outer history. Its
native frame contraction opens `archiveActive r tail`, so this selected path
changes the active level to the level stored in the seed. Lean proves the
eight-step handoff for every pair of tower levels and arbitrary passive
suffixes; it audits to `[propext, Quot.sound]`.

The handoff tail is itself a saturated S redex containing the previous frame
and the frame encoded in the seed. At any positive new active level, two
outer-iterator contractions followed by its two native contractions route to
`archiveActive frameLevel (archiveFrame nextLevel)`, retaining the copied tail
and both layers of iterator history. Lean proves this four-step relay, also
with arbitrary suffixes and the same axiom audit. Composing the handoff and
positive-level return gives a twelve-step theorem from a zero payload seeded
with `F_(r+1)` to `archiveActive frameLevel F_(r+1)`, retaining every generated
history term. For `r=0`, a separate nine-step zero handoff-tail relay returns
to `archiveActive frameLevel F_0`, retaining its copied tail, iterator tail,
predecessor and event. Composing it with the initial handoff gives a
seventeen-step zero-level cycle. These theorems audit to
`[propext, Quot.sound]`. Rust matches 64 handoffs (outer level 1--4, both
frame levels 0--3), then matches all 64 follow-ups: 16 zero-level nine-step
relays and 48 positive-level four-step relays. The passive register remains
exactly once throughout.

This is a two-frame selected-path transition, not yet a universal instruction
set. For both positive and zero `nextLevel`, a selected follow-up returns the
active frame to `frameLevel`; the zero case carries a longer history suffix.
We have not proved a closed grammar for these cases, a repeated transition
invariant, or sound/reflection properties for a machine decoder. Arbitrary
reductions can also select other redexes in retained history.

## Second dispatch from a relayed zero frame

The positive two-frame relay returns to `archiveActive q F_0`. For `q>0`,
another eight-step selected path is now formalized: two tower contractions
reach the archived frame, one frame contraction opens its zero-level pair,
and five contractions expose the next zero-iterator residual. With
`P = T_(q+1) F_0`, `z = T_1 P`, and `u = towerZeroIteratorTail P z`, the core
endpoint is `(z u) (P z u)`. The predecessor `T_(q-1) F_0 P` and every
arbitrary suffix remain to its right.

The core endpoint has five left-spine arguments; every exact archive frame
`F_n = S T_n T_(n+1)` has two. Lean proves both the endpoint arity and its
inequality with every `F_n` (`archiveActive_positive_frame_second_dispatch_*`,
axiom audit `[propext]`). Rust matches the exact residual for levels 1--9,
including the predecessor and a passive marker. This blocks immediate
re-entry through the existing archive-frame grammar. It does not exclude a
different decoder, a later path back into the frame family, or a machine
encoding using another configuration grammar.

## Repeated zero-endpoint shifts

The five-spine zero endpoint has another exact ten-step selected-LO path.
For `P = T_(level+2) F_0`, let `Z(P)` denote the zero endpoint with seed
`T_1 P`, its zero-iterator tail, and event `P seed tail`. The path from `Z(P)`
reaches `Z(tail(P))`, retaining the next predecessor, the intermediate
iterator result, and the prior event before any arbitrary suffix. The Lean
theorem `archiveActive_positive_frame_endpoint_shift_lo` proves this for all
levels and suffixes. Its nested variant
`archiveActive_positive_frame_nested_endpoint_shift_lo` starts with payload
`P a b` and shifts to `a`, retaining the predecessor, `b`, and the three
generated history terms. Both path audits are `[propext, Quot.sound]`.
Rust matched nine instances for levels 1–9, preserving the passive marker
exactly once.

For this `P`, the direct tail is
`U = P (B P) (T_1 P)`. It has the exact nested shape required by the second
theorem, with first argument `B P` and second argument `T_1 P`. Composing the
two Lean results gives a 20-step theorem from `Z(P)` to `Z(B P)`, retaining
the three first-shift history terms and the five nested-shift terms, all
before an arbitrary external suffix. The composition
`archiveActive_positive_frame_two_endpoint_shifts_lo` audits to
`[propext, Quot.sound]`; Rust matches it for four frame levels.

The `B P` endpoint then has a generic four-step LO path. With
`Q=B P`, `R` its zero-iterator tail, `M=T_0 Q R`, and `E=Q (T_1 Q) R`, the
core becomes `R M ((P R) M) E`, preserving any suffix. Lean proves
`archiveActive_zero_endpoint_BP_four_lo` for arbitrary `P`, with the same
axiom set. Rust matches this 24-step composite for four frame levels. A
separate 128-step strict-LO continuation from the level-zero instance grows
from 1,876 to 9,518 leaves and spine arity 16 to 66; the passive marker stays
once. All 128 selected redexes are on the left spine, with maximum address
depth 61. Exact tree equality finds no repeated whole term among the 129
sampled states, and the 250,000-leaf cap is not reached. Redex-argument
leaf-count triples at offsets 8--11 are `(1,7,13), (13,20,26), (5,7,26),
(2,2,26)`; at offsets 36--39 they are `(1,7,13), (13,20,28), (5,7,28),
(2,2,28)`. This numerical resemblance does not establish the same
tree-level macro or a recurrence, decoder, or machine grammar, and says
nothing about other reduction paths.

## Candidate queue-cell dispatcher

The repeated redex states suggest a queue-style interface: the local head
returns to an exact redex while its left-associated argument context grows.
Lean proves the six-step prefix theorem
`archiveQueue_cell_dispatch_prefix_lo`. For arbitrary `q`, cell `c`, and
finite suffix `σ`, let `X=B q`, `Y=T_1 X`, and `Z=T_0 X c`. Then

```text
S S X Y c σ  ->LO^6  c Z (q c Z) (X Y c) σ.
```

The arbitrary suffix is retained verbatim; the cell becomes the head of the
result and is applied to a derived argument twice. The theorem audits to
`[propext, Quot.sound]`. It identifies a general dispatch interface, while
the next selected path still depends on the cell's term structure.

Rust exactly replays this six-step equation for six terms: an inert variable
and the closed pure-S terms `S`, `B`, `T_0`, `T_1`, and `archiveFrame 0`.
Replacing the first context cell at the level-zero orbit state and tracing 64
more contractions produces distinct redex-address and spine profiles across
these probes. This is candidate symbol-sensitive dispatch, not a
formalized finite-state table. Across payload levels 0--3, the 128-step
orbits share the same seven repeated-redex offset groups, but their full
redex-size traces differ. No decoder, closed queue grammar, halt observation,
or universality result follows.

An exact-tree closure probe tests the canonical family
`D(q,c) = S S (B q) (T_1 (B q)) c`, with each of `q` and `c` chosen from
`{S,B,T_0,T_1}`. For all 16 starting inputs, Rust replays the six-step
generic prefix and checks each of the next 64 strict-LO states for the same
dispatcher spine with arbitrary `q`, cell, and trailing suffix. The exact
structural parser has positive controls for every constructor and for an
arbitrary suffix; there are no re-entries. This rejects closure for this
specific dispatcher spine along those sampled paths; it does not reject
other configuration grammars or reduction strategies. Reproduce with
`bounded_dispatch_closure_probe` in `search/examples/b06_archive_dispatch.rs`.

## Tower-cell countdown

Although the small fixed alphabet above does not close, a payload-derived
cell family has an exact countdown. For arbitrary `q`, put
`X=B q`, `Y=T_1 X`, and `A=B X`; define `C_j=T_j A Y`. The Lean theorem
`archiveQueue_tower_cell_decrement_lo` proves for every `k` and suffix
`σ`:

```text
S S X Y C_(k+1) σ
  ->LO^6 C_(k+1) Z W V σ
  ->LO^2 S S X Y C_k Z W V σ,
```

where `Z=T_0 X C_(k+1)`, `W=q C_(k+1) Z`, and
`V=X Y C_(k+1)`. Thus each macro transition keeps the dispatcher parameters,
lowers the cell's tower index by one, and prepends three history arguments.
The theorem accepts arbitrary `q` and arbitrary finite `σ`, and audits to
`[propext, Quot.sound]`. Induction in
`archiveQueue_tower_countdown_lo` composes the decrements from `C_(n+1)` to
`C_0`, preserving the complete ordered history and suffix.

Rust exactly replayed 54 one-step cases (`k=0..8`, six control terms, a
reducible three-term suffix). It also replayed 45 successive decrements for
`q=B T_n`, `n=0..8`, preserving a separate two-term suffix; each transition
took eight contractions and reached `C_0` after `n+1` transitions. After
those nine countdowns, the zero cell did not re-enter the parsed dispatcher
spine in the next 64 strict-LO contractions under a 250,000-leaf cap. The
positive countdown and its retained-history equation are formal; zero-cell
non-reentry remains bounded experimental evidence. This is a counter-like
building block, not a complete register machine or universality result.

## Boundary and next test

This supplies an archived increment macro, a zero/nonzero selected-path
signal, a decoder for the two exact callback families, passive-suffix
preservation, a positive-index countdown, a zero-payload frame-level handoff,
and two-frame relays for both zero and positive payload frames, plus the next
selected dispatch and its failure to return immediately to an archive frame.
It is not yet an instruction set: repeated transitions and their decoder are
not shown to form a closed configuration grammar, and retained history may
activate under other reductions. The first zero-cell contraction is formalized
below; next analyze its continuation for a stable readout and test whether the
countdown can be called or reset while retaining its history. Also probe
alternate reductions of retained history and spurious observations. No
universality claim follows yet.

## Bounded alternate contractions in retained history — 2026-12-04

The two measured item-0 history forks now have exact Lean-selected LO traces
through sixteen contractions after the fork. The generic lemmas
`b06Probe_seventh_resumed_lo` through `b06Probe_sixteenth_resumed_lo` preserve
an arbitrary history argument and remaining suffix, and fork-specific
wrappers instantiate both alternatives. At step 9 the relayed payload is
active; step 10 forms the call to `archiveFrame 0`; step 11 contracts that
stored frame; writing `n = B b06ProbeFirstArg`, step 12 contracts its
`T₀ n` prefix to `(B n)(B n)(T₁ n)`. Step 13 contracts the exposed
`S S n (B n)` prefix, and step 14 contracts the resulting three-argument S
prefix. Steps 15 and 16 continue the active tower-prefix computation.
Outputs for the two forks remain syntactically distinct through step 16 by
`b06Probe_history0_sixteenth_outputs_distinct`. The
module compiled in the pinned local Lean environment; step audits are
`[propext, Quot.sound]`, and output distinctness is axiom-free. This extends
the two Lean paths only; the Rust scan still covers all 75 history redexes
through 32 LO steps. The state retains a passive marker, so neither result
establishes a closed-term observer event, computation, or universality.
Next extend past step 16 and test a specified observer on closed instances.

The pinned Rust example `b06_archive_dispatch --retained-zero-history-alternates-only`
starts from the level-zero 24-step endpoint in the nested zero-endpoint
composition. Its root spine ends in an explicit eight-item retained-history
suffix followed by the passive marker `Var 1`. The probe enumerates all 75
redex occurrences in those eight history terms, contracts each once as an
unrestricted contextual step, and resumes the deterministic LO strategy for
32 contractions. All 75 continuations complete under the 250,000-leaf cap.

Two alternatives, at whole-term addresses `LLLLLLLLRL` and `LLLLLLLLRRR`,
lie in history item 0. All 75 alternatives preserve the baseline's first
resumed LO redex address `L^13`. After that contraction, zero-based component
6 of the pre-history root-spine prefix has 56 leaves in either altered path
versus 44 on the unaltered path. The
probe's fixed marker-root test (`head_var = Var 1` with positive
spine arity) reports no event on the baseline or any of these 75 windows.
Assertions pin the redex count, exact two address witnesses, full continuation
count, and marker result. Reproduce with:

```sh
nix develop .#search -c cargo run --offline --release \
  --manifest-path problems/wolfram-s-combinator/search/Cargo.toml \
  --example b06_archive_dispatch -- --retained-zero-history-alternates-only
```

This refutes non-interference of the saved history for this one state: a
history rewrite changes the subsequently selected active prefix. It is not a
spurious-marker witness, a closed-term test, or a statement about all
reachable configurations. The Rust term includes a passive marker hole. Lean
now proves both exact contextual forks, their syntactic distinctness, and
`b06Probe_endpoint_selected_path`, which composes the two ten-step endpoint
shifts with the four-step zero-boundary expansion to the exact probe endpoint.
The path theorem audits `[propext, Quot.sound]`; the three fork declarations
are axiom-free. Lean also proves that each fork has the same first resumed LO
redex, gives both exact contracta, proves the contracta distinct, and verifies
the reported root-spine component-6 sizes (44 baseline, 56 for either fork).
The exact LO step audits `[propext, Quot.sound]`, the output-distinctness proof
has no axioms, and the size proof audits `[propext]`. Lean now proves the
second through sixth resumed LO steps for both forks; outputs after steps two,
four, and six are syntactically distinct. These added LO audits are
`[propext, Quot.sound]`, and sixth-step output distinctness is axiom-free.
Rust's all-75, 32-step scan is still broader than these two exact Lean traces.
Next extend them toward that horizon or specify and test a regular detector on
closed terms. The initial probe's broader 106-redex count included active-
spine arguments and is discarded.

## Zero-cell continuation trace

The first zero endpoint was inspected directly after the formal countdown.
For `n=0`, with `q=B T_0` and suffix `[v8,T_0]`, the exact starting state
`S S X Y C_0` plus the three generated history arguments has 261 leaves and
left-spine arity 9. The pinned Rust probe records the next 16 strict-LO
contractions, their exact redex addresses, spine arities, leaf counts, and a
depth-limited labeled residual at every step. The trace begins with redex
addresses `LLLLLL`, `LLLLL`, `LLLLLLL`, `LLLLLL`, `LLLLLLL`, `LLLLLL`, then
continues entirely down the left spine through step 16. Across those steps,
the left-spine arity ranges from 8 to 15 and the tree grows from 261 to 664
leaves. It does not expose a bounded finite output symbol in this window; the
result is evidence about this one selected path, not a proof of nontermination
or absence of a later readout. Reproduce with the `zero_readout_trace` output
in `search/examples/b06_archive_dispatch.rs` under the pinned `.#search`
shell. Lean proves `archiveQueue_zero_cell_unfold_lo`: for arbitrary control
and suffix, six dispatch steps and the first `C_0` contraction give
`S S X Y C_0 σ ->LO^7 (B A)(B A) Y Z W V σ`, where
`Z=T_0 X C_0`, `W=q C_0 Z`, and `V=X Y C_0`. It also proves
`archiveQueue_zero_cell_control_handoff_lo`: eight further selected steps
give `E R (q E R) G Z W V σ`, where `E=(A (B A))Y`, `R=T_0 X E`, and
`G=(A Y)E`. Both audit to `[propext, Quot.sound]`; the full prior history
remains in `σ`. Rust asserts the exact 7- and 15-step endpoints, including
six controls (`S`, `B`, `B T_0`, `B T_1`, a variable, and `S S S S`) with a reducible
two-term suffix, before emitting the 16-step `q=B T_0` sample trace. Next
test whether the ensuing continuation admits a stable zero/readout decoder
and whether the countdown can be called or reset while retaining its history.

The first step after the handoff is now formalized as
`archiveQueue_zero_cell_control_handoff_next_lo`: one further LO contraction
replaces the leading `B X (B A)` in `E` by `S (B A) (X (B A))`. The control
call `q E R`, all archived terms, and every extra suffix argument remain in
place. Its audit is `[propext, Quot.sound]`. Rust checks the exact 16-step
residual for the same six controls and two-term suffix. This adds a verified
prefix only; it does not identify a zero/readout signal or show a machine
transition.

An additional Rust probe starts from the same zero-cell dispatcher input and
follows 16 contractions beyond the 16-step control handoff for 13 controls:
`S`, `B`, `B T_0`, `B T_1`, a variable, `S S S S`, `T_0`, `T_2`, `T_3`,
`S S B S`, `S B S B`, `S B B T_1`, and `B (B T_2)`. Their next 15 strict-LO
redex addresses agree:
`L^8,L^9,L^8,L^10,L^9,L^10,L^9,L^12,L^11,L^12,L^11,L^13,L^12,L^13,L^12`;
the 16th address differs across controls. All traces reach the 16-step horizon;
the largest sampled term has 1,292 leaves, below the 250,000 cap. This is
evidence about selected redex positions for these 13 inputs, not a proof that
the residual trees agree or that arbitrary controls share the prefix. The
next formal target is an arbitrary-control 15-step macro, followed by an exact account of its first
control-sensitive residual; counterexample search should challenge the
arbitrary-control hypothesis before investing in a full proof.

### Root-spine arity fingerprint (bounded)

The Rust probe compares the next 16 LO redex addresses against the `q=S`
trace, grouped by controls `q=S x_1 ... x_k` for `k=0,1,2,3,4`. Each `x_i` is
chosen from `{S,B,T_0,T_1,v}`, giving 1, 5, 25, 125, and 625 cases (781
total). Within each positive-arity group, all 16 addresses agree exactly.
Every group shares the first 15 addresses with `q=S`; at the 16th address the
redex depth is `13+k` (13 through 17). Every trace stayed below 250,000
leaves; the largest sampled term had 2,352 leaves.

This is a bounded, strict-LO redex-position fingerprint. Address depth is
metadata of the selected reduction, not a symbol written into the residual
term or a term-level branch. The pattern is not proved for arbitrary
arguments or controls and gives no machine readout or transition. The next
Lean target is the common 15-step residual with arbitrary control, followed
by a formal address relation showing how the root contraction of the control
call depends on its leading `S` spine. Challenge the claim outside these five
arities and five-atom argument alphabet first.

### Nested and non-`S`-rooted control challenge — 2026-12-04

The Rust probe now tests every ordered binary application tree with one to
four terminal grammar atoms chosen from `{S,B,T_0,T_1,v}` as `q`: 5, 25, 250,
and 3,125 controls, 3,405 total. Here the count is grammar atoms, not expanded
syntax leaves; `B` and `T_i` abbreviate their existing pure-S terms. The
inert `v` makes this an open-control grammar; its closed pure-S subfamily is
included. Each case starts from the same zero-cell dispatcher with suffix
`[T_0,v]`, takes the
already proved 16-step prefix, then records 16 additional strict-LO addresses.
Every case shares at least the first 15 additional addresses with `q=S`, and
each grammar-size group has minimum common-prefix length 15. The first
counterexample to a 16-address uniform prefix is `q=B`: the 16th additional
address is `L^14`, while `q=S` takes `L^13`. The largest sampled reduct has
2,299 expanded syntax leaves, under the 250,000 per-state cap. Reproduce with
`zero_cell_control_tree_probe` in
`search/examples/b06_archive_dispatch.rs` under pinned `.#search`; it reuses
`.workspace/b06-rust-target`.

Lean adds the local structural contrast: `archiveQueue_B_control_call_root_lo`
proves `B E R` contracts at its root without axioms, while
`archiveQueue_S_control_call_spine_arity` and
`archiveQueue_S_control_call_not_root_redex` show `S E R` has only two spine
arguments and is not a root redex (audits `[propext]`). These facts do not
prove that the control call is the selected redex at the observed point, nor
that the common 15-address prefix holds for arbitrary `q`.

That local criterion is now proved. `archiveQueue_s_spine_lo_step` says any
term whose head spine is `S` and has at least three arguments takes its LO
step at the first three arguments, retaining the rest of the spine suffix.
`archiveQueue_control_call_s_spine_step` specializes this: if `q` is
S-headed and has at least one spine argument, then `q E R` has this local LO
redex, with its location determined by the spine length. Both audit to
`[propext, Classical.choice, Quot.sound]` and contain no `sorryAx` or
`trustCompiler`. The theorem concerns the isolated call; establishing that
the whole archive residual reaches and selects it is still open. The next
formal target is the common post-handoff macro with arbitrary `q` and suffix,
followed by its global address theorem.

The exact `q=B` split redex at `L^14` is `B (B A) Y`, where `A=B X` and
`Y=T_1 X`; its redex arguments have `(1,8,11)` leaves, so it is not the
original `B E R` call. A parallel ancestry replay tags each input leaf by its
address and verifies after every one of the 32 steps that the tagged redex
address agrees with ordinary strict LO and erasing tags recovers the exact
ordinary term. The selected 21-leaf redex has 19 distinct input-leaf origins:
18 lie in nine distinct initial occurrences of the `q=B` subterm, and one is
the `Y`-constructor leaf at `LLRRLRLL`. One of those nine `B` occurrences,
at `LLRLRRR`, is duplicated, so its two source leaves each appear twice in
the selected redex. The source counts are 20 leaves under `q`, 10 under `X`,
8 under `A`, and 11 under `Y` (the latter component counts include duplicate
occurrences). Rust asserts the exact redex identity, duplicate origins,
nine contributing `q` occurrences, and sole non-`q` source leaf. This gives a
finite provenance account for the observed split, not a Lean theorem or a
general transition rule. For `q=S`, subtree matching still finds 44 `q`
occurrences and two each of `A` and `Y`, with no `E` or `R`; those overlapping
syntactic counts are not ancestry evidence. Next formalize the exact fixed
`q=B` LO segment and its redex identity in Lean, then return to the arbitrary
`q` 15-step macro. Neither result would by itself provide a term-level
observer or prove universality.

At the split, the full term has left-spine arity 17: the first three spine
arguments are `S`, `B A`, and `Y`, exposing `B (B A) Y`; the remaining 14
arguments are retained history and suffix. Their leaf counts are
`[30,53,38,32,57,40,34,61,42,31,55,37,5,1]`. The Rust trace prints their
component-labeled forms so the fixed Lean endpoint can be stated without
reconstructing it from the redex address alone.

The fixed `q=B` post-handoff segment is now formalized as
`archiveQueue_B_control_post_handoff_fifteen_lo`. For any trailing suffix,
Lean proves the exact 15-contraction strict-LO path ending at `B (B A) Y`,
with the six generated history arguments and caller suffix retained. The
theorem's explicit `#print axioms` audit is `[propext, Quot.sound]`; it has no
`sorryAx`, but is not axiom-free. The pinned local Lean compilation of
`A01Selector.lean` and `B06ArchiveDispatch.lean` succeeded. The pinned Rust
release replay of `b06_archive_dispatch` also exited successfully with the
new step-by-step component trace enabled; only pre-existing warnings from
`search/src/symbolic.rs` appeared. This fixed-control path still does not
establish the arbitrary-control macro, a decoded transition, or universality.
The arbitrary-control prefix is reported immediately below.

The path is now generalized for every control `q` and every trailing suffix.
Lean proves exact strict-LO prefixes of 5, 6, 7, 10, and 15 contractions
(`archiveQueue_control_post_handoff_{five,six,seven,ten,fifteen}_lo`), each
auditing to `[propext, Quot.sound]` without `sorryAx`. The sixth-step residual
exposes `q` as `S u (q u) v1`; later steps reduce the fixed outer wrappers
while carrying q-dependent data. At step 15 the residual is headed by
`q (B A) Y`, followed by the explicit arguments `v2` and `(q (B A) Y) v2`,
then the computed history and caller suffix. For `q=B`, this specializes to
the previously proved `B (B A) Y` redex and its exact history list. The
quantified theorem establishes the shared selected path and suffix retention
for arbitrary `q`; it does not prove that the residual's next action is a
universal machine transition or that a fixed observer decodes it. Next analyze
the LO contraction from this q-headed residual using the spine of `q`, and
look for a repeatable transition with a sound readout.

The generic spine split now also has an explicit form:
`archiveQueue_s_spine_lo_step_explicit` proves the exact contraction when the
first three spine arguments and retained suffix are supplied. Its application
corollary `archiveQueue_s_control_application_exact_lo` takes the stored
control arguments together with newly supplied arguments as one list and
returns the exact next residual. Both audit to `[propext, Quot.sound]`, with
no `Classical.choice` or `sorryAx`. This removes the witness-selection step
from the local transition rule; it does not close the B06 loop. Next
instantiate the rule at the arbitrary-control endpoint for control arities
zero, one, and two, and compare with controls having longer stored spines.

The local transition is split explicitly by small stored-spine arity in
`archiveQueue_s_control_arity_{zero,one,two}_lo`: zero stored arguments use
the first three incoming arguments; one stored argument uses that argument
and the next two incoming arguments; two stored arguments use both stored
arguments and the first incoming one. Each theorem audits to
`[propext, Quot.sound]` without `Classical.choice` or `sorryAx`.
`archiveQueue_control_post_handoff_fifteen_exact_next_lo` composes the exact
rule with the 15-step B06 prefix: when the combined spine list is explicitly
split into its first three arguments and rest, it proves the exact 16-step
path and residual, with the same axiom audit and no `sorryAx`. Next instantiate
this endpoint theorem for zero, one, and two stored control arguments, then
inspect whether any class returns to a stable dispatcher shape.

The cached Rust replay now builds the same endpoint spine for 781 controls
with leading `S` arities 0--4 and arguments from `{S,B,T0,T1,v}`. At the
16th post-handoff step it asserts the actual selected redex equals the first
three stored-plus-incoming spine arguments and that the exact contractum
retains the remaining spine. All assertions passed; maximum size was 2,352
leaves under a 250,000 cap. The first address split from `q=S` occurs at step
16 for each positive arity, at depth `13 + arity`; this bounded address
pattern is not an output decoder or recurrence. Targeted formatting and the
pinned release example passed. Next specialize the Lean endpoint theorem for
arities zero, one, and two and test the resulting residuals for re-entry.

## Reproduction

### Fixed-seed positive terminal macro — 2026-12-04

The current fixed-seed trace distinguishes runtime evolution from the
parameter-indexed snapshot comparison above. Write `B=S S`, `T_i=B^i S`,
`a=B x`, and `C_k=T_k a (T_1 a)`. The observed active spine core at positive
level `k` is `[C_k, x C_k, T_0 a C_k, x (T_1 a) C_k]`. One eight-step
leftmost-outermost block appears to replace this core by the corresponding
level-`k-1` core and append the three-term history record
`[T_0 a C_k, x C_k (T_0 a C_k), x (T_1 a) C_k]`, preserving the supplied
spine suffix. The Rust probe asserts the exact transition for fixed-seed
runtime samples (seeds 3–5, remaining levels 1–3) and for 40 synthetic cases
(remaining levels 1–5, two payloads satisfying `a=B x`, four suffixes).
The seed-5 trace also checks the record list at elapsed stages 3–6; at the
zero boundary the leading `T_0 a C_1` term is consumed, so that boundary needs
its own rule. The eight strict-LO redex addresses are also asserted. The
empty-suffix trace is `[L, LLLL, LLL, LLLL, LLL, LLLLL, LLLL, LLLLL]`; for
each tested suffix of length `m`, every address is prefixed by exactly `m`
left turns. Thus the observed address changes track suffix nesting and do not
vary with the tested payload or active level.

The positive transition is now kernel-proved as
`terminalPositiveMacro_step_lo`. With `a=B x` and
`C_k=T_k a (T_1 a)`, define
`M_k(σ)=S C_k (x C_k) (T_0 a C_k) (x (T_1 a) C_k) σ` and
`H_k=[T_0 a C_k, x C_k (T_0 a C_k), x (T_1 a) C_k]`. Lean proves
`M_(k+1)(σ) ->LO^8 M_k(H_(k+1) ++ σ)` for every `k≥0`, `x`, and finite
suffix `σ`. The proof factors into one outer S contraction, four inner-cell
steps, two tower-iterator steps, and one S contraction of the `B x` payload.
Its axiom audit is `[propext, Quot.sound]`, without `sorryAx` or
`Classical.choice`. The earlier synthetic probe with unrelated `a` and `x`
failed, so the `a=B x` calling convention remains an explicit hypothesis.
The latest pinned local run used
`nix develop .#search` with `--terminal-stage-only`; it passed along with
`rustfmt --check`. Its ignored output is
`.workspace/b06-positive-macro-final.log` in the active worktree. The next target
is an exact zero-boundary transition theorem, followed by a test of whether
the growing history supports a repeatable positive/zero instruction. The
proved decrement is a counter-like macro only; it is not a zero test, decoded
branch, universal dispatcher, or computational universality result.

The inner cell expansion is now formalized separately as
`terminalRuntimeCell_positive_expand_lo`. For every `k`, `x`, and retained
suffix, Lean proves four strict-LO contractions from
`T_(k+1) (B x) (T_1 (B x))` to
`(T_1 (B x) C_k) ((x (T_1 (B x))) C_k)`, where
`C_k=T_k (B x) (T_1 (B x))`. The proof composes the positive tower-iterator
and generic `B`-iterator lemmas. Pinned local Lean compilation passed; the
axiom audit is `[propext, Quot.sound]`, with no `Classical.choice` or
`sorryAx`. This sublemma is composed into `terminalPositiveMacro_step_lo`
above; the zero-boundary transition and any computation branch remain open.

From the Lemora worktree, with the pinned Nix shells and shared Mathlib
environment:

```sh
nix develop .#default -c bash -lc 'cd /home/sguzman/Code/Math/lemora/.workspace/formal-conjectures && lake env bash -c '\''export LEAN_PATH="/home/sguzman/Code/Math/lemora/.workspace/frontier14-proof-resume/problems/wolfram-s-combinator:$LEAN_PATH"; cd /home/sguzman/Code/Math/lemora/.workspace/frontier14-proof-resume/problems/wolfram-s-combinator; lean -o A01Selector.olean A01Selector.lean && lean -o B06ArchiveDispatch.olean B06ArchiveDispatch.lean'\'''
CARGO_TARGET_DIR=.workspace/b06-rust-target nix develop .#search -c cargo run --locked --release --example b06_archive_increment --manifest-path problems/wolfram-s-combinator/search/Cargo.toml
CARGO_TARGET_DIR=.workspace/b06-rust-target nix develop .#search -c cargo run --locked --release --example b06_archive_dispatch --manifest-path problems/wolfram-s-combinator/search/Cargo.toml
```

The local Lean source check emitted no `sorryAx`; the queue-cell countdown decrement, full countdown, and first zero-cell unfold audit to `[propext, Quot.sound]`. The handoff, its first post-handoff step, relay, and twelve- and
seventeen-step cycle theorems have the same audit; the second-dispatch path
also has it, while its arity and non-frame results audit to `[propext]`. Rust
matches 12 positive payload decrements, four zero-boundary decrements, 64
frame handoffs and follow-ups, nine second dispatches, nine first endpoint
shifts, and the exact 20- and 24-step composites for four frame levels. The
additional 12-step trace at level zero remains under the explicit 250,000-leaf
cap; its marker stays once. Both Rust examples pass, and targeted
`rustfmt --check` passes for the modified dispatch example. The updated LaTeX
note builds as two pages without overfull or underfull warnings and was
visually inspected; its final PDF is tracked next to the source. A package-wide
`cargo fmt --check` reports formatting differences in unrelated legacy
examples, so it is not used as the B06 formatting gate. Existing unrelated
compiler warnings in `search/src/symbolic.rs` remain.
# Small-arity endpoint returns — 2026-12-04

The exact 16th-contraction theorem after the zero-cell handoff is now
specialized to S-headed controls with zero, one, and two stored spine
arguments. The three declarations are
`archiveQueue_bare_S_control_post_handoff_sixteen_lo`,
`archiveQueue_one_argument_S_control_post_handoff_sixteen_lo`, and
`archiveQueue_two_argument_S_control_post_handoff_sixteen_lo`. The pinned
Lean compile succeeds; each explicit axiom audit is
`[propext, Quot.sound]`, with no `Classical.choice` or `sorryAx`. These
theorems expose the exact residual for the three small arities, but do not
prove that it returns to a useful dispatcher.

The cached Rust probe parses only the existing queue-dispatch residual shape.
Across the 81 controls `S T_i T_j`, `0 <= i,j <= 8`, initial re-entries within
128 strict-LO contractions occurred only for `j=1` (nine cases), with first
return times `8i+3` on `i=0..8`. Each observed return then showed bounded
q-preserving/cell-changing segments and q-changing returns; these shape
matches are not yet decoded as instructions. A separate prior extension
checked first-return delays for `i=9..32`. The final cached replay samples
`i=0,1,8,16,32` through up to 24 return searches per case. All probes cap
states at 250,000 leaves. The Rust example exited successfully in the pinned
Nix shell using the existing `.workspace/b06-rust-target` cache. The local
`search/target` symlink in this checkout is stale, so the successful command
sets `CARGO_TARGET_DIR=.workspace/b06-rust-target` explicitly. Existing
compiler warnings are in `search/src/symbolic.rs` and are unrelated.

The finite return-time fit is a hypothesis generator only. The candidate exact
tree identities for the returned control and cell still need assertions;
no repeated transition, closed state grammar, zero/nonzero Minsky dispatcher,
or computational universality follows. Next derive those exact identities,
check them across the sampled family, and formalize the first return only if
the formulas survive. Do not start Frontier15.

## Exact first-return shapes and second tower probe — 2026-12-04

The Rust probe now asserts exact trees at the first parsed return for
`q_i=S T_i T_1`. The return control is `q'=B(B q_i)` and the cell is exactly
`X' A' Y'`, where `X'=B q'`, `A'=B X'`, and `Y'=T_1 X'`. These identities
pass for each `i=0..8` and sampled indices 16, 32, 40, 48, 56, 64. The first
return time `8i+3` was observed for every `i=0..32` across the earlier full
extension and the current run, and also at 40, 48, 56, 64. Do not read this
finite fit as an all-index theorem.

For follow-up returns, exact Rust assertions check that if the parsed q is
unchanged it remains unchanged, and when it changes the next q is `B q` and
the cell is rebuilt to `X A Y` for that new q. On sampled initial indices
0, 1, 8, 16, and 32, the observed q-changing return positions (counting from
the first return as index zero) are 4, 9, 15, and 22; their intervening
selected-LO costs are respectively `8i+10` for each fixed initial `i`.
These timings are observations; the probe asserts tree identities, not the
timing formula or triangular spacing. The i=32 trajectory reaches the
250,000-leaf cap after 23 parsed returns.

A separate bounded screen extends the second tower argument: for 15 controls
`S T_i T_j` with `i=0..4`, `j=2..4`, no parsed dispatcher return occurs
through 512 additional strict-LO contractions after the common 32-step
prefix. State sizes are 35,165--45,199 leaves, below the 250,000 cap. This
does not establish non-return, a second-counter zero test, or impossibility
of other decoders.

The experiment's starting point is now formalized by
`archiveQueue_zero_cell_two_argument_control_endpoint_32_lo`. It composes the
15-step handoff, the exact 16th contraction, and the 16-step exact endpoint
specialization into one 32-step `LOSteps` theorem, for arbitrary stored
arguments `c,d` and arbitrary caller suffix. Its Lean audit is
`[propext, Quot.sound]`, with no `sorryAx`. Taking `c=T_i,d=T_1` gives the
term from which the Rust re-entry scan begins; this does not formalize any
subsequent return.

Reproduction: from the repository root run
`CARGO_TARGET_DIR=.workspace/b06-rust-target nix develop .#search -c cargo run --locked --release --example b06_archive_dispatch --manifest-path problems/wolfram-s-combinator/search/Cargo.toml`.
The targeted `rustfmt --check` passed. The pinned Lean compile command is
recorded in the prior sections of this dossier; the new theorem's audit is
in `/tmp/b06-32step-lean.log` for this local run.

The new focused literature search found no separate new project or public
adjudication. Forage409's November 26 post and November 28 v2 update are still
the relevant claims; the official challenge page still accepts submissions
until a satisfactory solution is achieved. These sources do not validate the
local candidate formulas or settle prize scope. See the dated watch entry for
the source links.

## Arbitrary-base cell countdown and terminal increment — 2026-12-04

The tower-specific queue-cell countdown is generalized in Lean. `bIter n u`
is the n-fold B-prefix on arbitrary base `u`. The theorem
`bIter_positive_iterator_suffix_lo` gives the exact two-step positive-layer
contraction while retaining any suffix. `archiveQueue_base_cell_decrement_lo`
combines it with the six-step queue interface to decrement a cell
`bIter (k+1) base A Y` to `bIter k base A Y` in eight strict-LO contractions;
`archiveQueue_base_cell_countdown_lo` composes every positive decrement and
retains all history. The specialization
`archiveQueue_tower_pair_cell_countdown_lo` starts at outer q `B(B q₀)` and
cell `B³ q₀ A Y`, where `q₀=S T_i T_1` and A,Y are formed from outer q. It
proves the three-level B-prefix drains to `q₀ A Y` while the outer q is fixed.
All four axiom audits are `[propext, Quot.sound]`, with no
`Classical.choice` or `sorryAx`; the pinned Lean compile passed.

The terminal state was isolated in a bounded Rust probe. For all `i=0..8`
and outer depths `m=2,3,4`, starting from queue control `B^m q₀` and cell
`q₀ A Y`, the first parser-matched return occurs after `8i+10` LO steps. The
probe asserts exact output control `Bq` and the rebuilt cell `X A Y`; all 27
cases pass below the 250,000-leaf cap. This is not a general theorem. The
combined pattern suggests a nested unary B-prefix clock that increments its
outer q after the cell drains. It has no demonstrated decrement branch,
input-dependent control flow, halting test, or universal readout.

Next record the internal terminal trace, prove the `8i+10` macro by induction
on i with arbitrary suffix, and compose it with the formal 32-step start
endpoint. Then test whether any other fixed cell reaches a contrasting
continuation. The full Rust reproduction command is the one in the preceding
section; its successful output for this run is `/tmp/b06-terminal-macro.log`.

## Terminal trace extension — 2026-12-04

The targeted Rust replay extends the terminal formula through `i=32`. For
outer control `B²q₀`, `q₀=S T_i T_1`, and the base cell `q₀ A Y`, every case
`0≤i≤32` returned at exactly `8i+10` strict-LO contractions, with exact tree
assertions for `q'=Bq` and the rebuilt active cell. The existing depth check
also covers `B³q₀` and `B⁴q₀` for `i≤8`; all 51 cases stayed below the
250,000-leaf cap, and the largest reported state had 43,257 leaves at `i=32`.
The experiment now asserts the full selected-redex address sequence for
`i=0` and `i=1` (10 and 18 contractions respectively); each address is on
the left spine. This supports a possible eight-contraction layer recurrence,
but the intermediate trees have not yet been related by a Lean induction.
It remains finite Rust evidence, not an all-index terminal theorem.

The command remains the pinned release example shown above. Its captured
output for this run is `/tmp/b06-terminal-extension.log`; targeted
`rustfmt --check` and the complete example replay passed locally.

## Candidate parameter-indexed snapshot schema — 2026-12-04

The targeted `--terminal-stage-only` Rust probe computes the state after
`6+8i` strict-LO contractions and canonicalizes the changing outer control,
active cell, dispatcher arguments, and adjacent tower levels. The simplest
idea that all canonical states agree is false already at `i=1`; their spine
arity grows. A sharper structural comparison passes for parameter values
`i=2,...,8`: the canonicalized left spine has a fixed seven-argument prefix,
a fixed six-argument suffix, and a middle list. Comparing parameter `i` to
`i+1` adds three terms to this list, preserving its previous prefix.

The parameter delta is
\[
 C_i=T_i a (T_1 a),\quad z_i=T_0 a C_i,\quad
 w_i=x C_i z_i,\quad v_i=x (T_1 a) C_i.
\]
The exact-tree probe asserts `[z_i,w_i,v_i]` for each parameter delta
`i=2,...,8`; explicit rendered terms are printed for `i=3,4`. Each sample
uses a different initial term: its tower seed is `i`, and it is observed after
`6+8i` contractions. The delta is therefore not a runtime history update.
This is a bounded canonicalized parameter-family observation, not an
all-index theorem or a computation trace invariant.

Reproduce with
`CARGO_TARGET_DIR=.workspace/b06-rust-target nix develop .#search -c cargo run --locked --release --example b06_archive_dispatch --manifest-path problems/wolfram-s-combinator/search/Cargo.toml -- --terminal-stage-only`.
The command also rechecks the fixed-prefix/suffix and middle-list equalities
through parameter 8.

### Lean schema and inert-marker obstruction — 2026-12-04

`B06ArchiveDispatch.lean` now defines the candidate
`terminalParameterSnapshot` spine: a seven-term prefix, records
`[z_i,w_i,v_i]` indexed from 2, and a six-term suffix. The kernel proves the
recursive record-list extension and resulting `spineArgs` equations. These
are structural lemmas about the definition; they do not claim an LO path.
The four new theorem audits use `[propext, Quot.sound]` and have no `sorryAx`
or `Classical.choice`.

To test whether the canonical terms alone provide the missing transition,
the Rust probe now instantiates the schema with inert marker holes and checks
its next eight strict-LO contractions for indices 2 through 7. All six
abstract terms fail to equal the next canonical snapshot. A separate check
also shows the raw snapshots at adjacent parameter values are not one
eight-step orbit; they start from different terms, so that comparison is not a
runtime test. The fixed-seed experiment instead samples a two-dimensional
seed/time grid (seed levels 1--5, elapsed stages 0--8). For seed 2, the spine
arities are `[5,10,13,15,18,21,24,27,32]`; nearby seeds have nonuniform
profiles. The diagonal parameter delta is therefore not established as a
within-run invariant. Next derive a raw runtime schema at fixed seed and test
which intervals have a stable record update before attempting a Lean LO
induction. No universality claim follows from these bounded experiments.

## Zero-boundary residual and bounded re-entry scan — 2026-12-04

`terminalZeroMacro_boundary_lo` proves the exact six-step boundary from the
active macro at level zero. The result is the zero-tower iterator expression
with the three history terms followed by any caller suffix. Lean also proves
that its left-spine arity is `|suffix|+8`, whereas an active terminal macro
with the same suffix has arity `|suffix|+4`. The two arity facts are external
syntactic signatures only; they do not define a term-level branch reader.
The zero-boundary theorem's axiom audit is `[propext, Quot.sound]`.

The Rust probe now independently constructs the Lean endpoint and asserts
exact equality after six selected LO steps. Starting from that endpoint with
`a=B x`, `x=v45`, and the level-1 three-term history record, an isolated
128-step trace sees no exact whole-state repeat and no active-macro prefix
for levels 0 through 32 with the same payload. After eight post-boundary
steps the spine arity remains 14 through the sampled horizon; leaf count
increases from 267 to 1,062. Redex addresses move from the far-left spine
into nested right arguments. This is one bounded orbit, not evidence of
infinite growth, nonperiodicity, or universal behavior. The immediate proof
target is a recurrence for this arity-14 path; first test whether its pattern
survives changing the payload and suffix, then formalize the exact step if a
stable schema emerges.

Reproduce only this probe (without rerunning the other terminal matrix) with
`CARGO_TARGET_DIR=.workspace/b06-rust-target nix develop .#search -c cargo run --locked --release --example b06_archive_dispatch --manifest-path problems/wolfram-s-combinator/search/Cargo.toml -- --zero-boundary-only`.

### First continuation after the zero boundary

The new theorem `terminalZeroMacro_boundary_positive_iterator_lo` formalizes
the next two LO contractions in the boundary residual. Its leading
`(T_1 a) tail` call becomes `(a tail) ((T_0 a) tail)` while the other active
argument and all history/caller suffix terms remain applied. Together with
`terminalZeroMacro_boundary_lo`, this fixes the first eight contractions
from the level-zero macro for every payload `x` and suffix. The composition
is also an explicit theorem, `terminalZeroMacro_eight_step_lo`. Both new
theorem audits are `[propext, Quot.sound]`; pinned local Lean compilation
succeeds without `sorryAx` or `Classical.choice`.

The Rust probe asserts these exact eight contractions in each of four 128-step
cases. For inert-variable payloads, suffix lengths 0, 1, and the three-term
history suffix produce identical per-step leaf increments and redex addresses
that differ only by `L` prefixes equal to the suffix lengths. The complete
128-increment vector for each such case has no period at most 32. This is an
exact finite comparison, not a proof of a nonperiodic infinite orbit. The
S-headed payload `S v49` has a different profile (spine arity range 8--13 and
final leaf count 1,073 versus 1,062 for the three-record inert case), showing
that the inert trace signature does not extend to arbitrary payloads. All four
traces stay active through 128 steps and avoid the tested positive-macro
prefixes at levels 0--32; that finite exclusion is route-specific.

The detailed cached output is ignored at
`.workspace/b06-zero-boundary-variants-128.log`. Reproduction command is the
isolated command above; it skips the broader terminal-stage matrix.

### Ten-step continuation through the next iterator peel

The exact zero-boundary path now continues two contractions past the
eight-step endpoint: applying `bIter_positive_iterator_suffix_lo` at index
zero changes `(a tail) predecessor` into
`(tail predecessor) ((x tail) predecessor)`. The resulting theorem,
`terminalZeroMacro_ten_step_lo`, retains the active argument, history and
caller suffix, and audits to `[propext, Quot.sound]` (no `sorryAx` or
`Classical.choice`). The local proof compiled in the pinned Lean environment
before a name-only correction from “twelve” to “ten”; the contraction count is
6 + 2 + 2.

The isolated Rust probe asserts the exact ten-step endpoint and passes its
four 128-step cases. An initial twelve-step endpoint expectation was two
steps too long; it was corrected before checkpointing. The subsequent 128
steps show the same conditional inert-payload suffix law as above and a
different S-headed payload profile. These finite traces establish neither an
infinite recurrence nor a branch test. Next derive a symbolic recurrence and
test it against a changing payload before attempting induction.

## Closed retained-history fork replay (2026-12-04)

The final passive hole in the level-zero probe suffix can be replaced by the
closed normal-form partial application `S S S`. The resulting baseline is a
closed pure-S term with 1,878 leaves. Lean proves two distinct contextual
history contractions, at `LLLLLLLLRL` and `LLLLLLLLRRR`, from that baseline.
Each fork then has an exact 16-step strict-LO path. The two endpoint terms are
closed, syntactically distinct, and each has 2,603 leaves. Closedness is
preserved by strict-LO steps. Axiom audits: path and closedness theorems use
`[propext, Quot.sound]`; the initial contextual steps and endpoint
inequality are axiom-free; no new theorem depends on `sorryAx`.

An independent local Rust replay is selected with:

```sh
nix develop .#search -c cargo run --release --locked \
  --manifest-path problems/wolfram-s-combinator/search/Cargo.toml \
  --example b06_archive_dispatch -- \
  --retained-zero-history-closed-replay-only
```

Observed output:

```text
retained_zero_history_closed_replay initial_leaves=1878 left_output_leaves=2603 right_output_leaves=2603 initial_spine_arity=16 left_output_spine_arity=22 right_output_spine_arity=22 initial_leaf_odd=false left_output_leaf_odd=true right_output_leaf_odd=true left_first_leaf_odd=Some(1) right_first_leaf_odd=Some(1) left_first_spine_odd=Some(1) right_first_spine_odd=Some(1) lo_steps_per_fork=16 outputs_distinct=true all_terms_closed=true left_fork_address=LLLLLLLLRL right_fork_address=LLLLLLLLRRR
retained_zero_history_all_redex_scan closed=true redexes=109 completed_32_lo=109 normal_stops=0 leaf_cap_stops=0 first_lo_address_mismatches=0 first_lo_address_mismatch=None left_target_hits=[("LLLLLLLLRL", 16)] right_target_hits=[("LLLLLLLLRRR", 16)] leaf_odd_at_fork=31 leaf_odd_seen_within_horizon=109 leaf_odd_never=0 leaf_odd_first_times=[31, 78, 0, ...] root_spine_odd_at_fork=1 root_spine_odd_seen_within_horizon=109 root_spine_odd_never=0 root_spine_odd_first_times=[1, 108, 0, ...] max_leaves=4149 leaf_cap=250000 baseline_first_address=Some("LLLLLLLLLLLLL")
```

The prior 75-redex scan was also rerun from the closed baseline, using the
same eight history arguments and excluding the final `S S S` suffix. All 75
alternatives remained closed and completed 32 resumed LO steps; none changed
the first resumed address `L^13` or stopped early. The largest sampled term
had 3,635 leaves. The two alternatives above still changed component 6 of the
active root-spine prefix after the first resumed step, from 44 to 56 leaves.
Run it with:

```sh
nix develop .#search -c cargo run --release --locked \
  --manifest-path problems/wolfram-s-combinator/search/Cargo.toml \
  --example b06_archive_dispatch -- \
  --retained-zero-history-closed-alternates-only
```

The run reported `closed=true`, `redexes=75`, `completed=75`,
`full_32_step_traces=75`, `first_resume_address_mismatches=0`,
`active_prefix_changes=2`, `early_stops=0`, and `max_leaves=3635`, with the
two component-6 changes listed above. This is bounded evidence for this
specific closed state and suffix grammar.

## Finite-state observer synthesis on the closed fork cone (2026-12-04)

Lean defines and evaluates two explicit bottom-up tree automata in
`b06Probe_closed_regular_observer_values`:

- Odd leaf count: S (and a hole, for the open-template extension) has state
  `true`; application combines child states by XOR.
- Odd root-spine application depth: a leaf has state `false`; application
  toggles the left child's state and ignores the right child.

On the closed baseline both observers reject. At both 16-step endpoints, leaf
parity accepts and root-spine parity rejects; neither distinguishes the two
forks. The full-state scan above records their values over all 109 one-step
redex alternatives and their subsequent LO trajectories: both observers
accept every case by the first resumed LO step. Leaf parity accepts 31 cases
already at the fork and the other 78 after one LO step. Root-spine parity
accepts one case at the fork and the other 108 after one LO step. No trajectory
normalizes in the 32-step horizon; the maximum sampled size is 4,149 leaves.
All 109 first resumed LO addresses match the corresponding baseline address;
when the forced contraction is itself the baseline's first LO step, compare
against the baseline's second address.
Within this 32-step scan, the exact left output occurs only on the left-fork
branch at resumed step 16, and the exact right output only on the right-fork
branch at resumed step 16.
This screens out these two coarse predicates as useful detectors for this
particular state; no source-machine halt semantics has been attached to the
state, so this is not a general false-positive result.

The two hand-picked predicates above fail to separate the endpoints. We then
exhausted the full 32-element class of deterministic two-state bottom-up
observers on the closed signature `{S, app}`: there are two choices for the
state of `S` and 16 binary transition tables. No table separates the two
outputs. Lean formalizes the complete finite assertion as
`b06Probe_no_two_state_observer_separates_fork_outputs`; its audit is
`[propext]`.

For three states, Rust enumerated all `3 * 3^9 = 59,049` deterministic
observers. Exactly 1,590 separate these endpoints. We ranked them by how many
of the 109 fork traces enter the left output's observer state at the fork or
after one resumed LO step. The minimum is one trace. One minimizing table
starts `S` in state 0 and has row-major application table
`[1,0,2,2,1,1,2,0,2]` (index `3*left+right`). Lean defines this observer as
`b06ProbeThreeStateObserver` and proves the two output states are 1 and 2 in
`b06Probe_three_state_observer_separates_fork_outputs`; its audit is
`[propext]`.

Running the selected observer over all 109 forced redex alternatives and
their 32-step LO continuations, state 1 occurs on exactly one of the 109
traces: the fork at `LLLLLLLLRL`, already at resumed time zero. The other 108
traces never enter state 1 within this horizon. All 109 continuations complete
32 steps, none normalizes or hits the 250,000-leaf cap, and the largest term
has 4,149 leaves. This gives a bounded branch-identity detector for this
specific closed baseline and cone. It is not a machine halting detector or a
global no-false-positive theorem. The exact endpoints are reached only at
step 16 along their respective selected fork paths.

The same `--retained-zero-history-closed-replay-only` command above runs the
closed baseline, enumerates both observer classes, ranks the 3-state
separators, and screens the selected table over the full cone. Lean audits
the two-state impossibility and three-state endpoint declarations with only
`[propext]`; the earlier odd-leaf and odd-spine values are axiom-free. The
full module compile exits 0 in the pinned Lean 4.33.1 environment.

The pinned Lean source is `B06ArchiveDispatch.lean`; the new declarations are
`b06Probe_closed_baseline_closed`,
`b06Probe_closed_baseline_reaches_left_fork`,
`b06Probe_closed_baseline_reaches_right_fork`,
`b06Probe_closed_fork_left_sixteen_resumed_lo`,
`b06Probe_closed_fork_right_sixteen_resumed_lo`,
`b06Probe_closed_fork_outputs_closed`,
`b06Probe_closed_fork_outputs_distinct`,
`b06Probe_no_two_state_observer_separates_fork_outputs`, and
`b06Probe_three_state_observer_separates_fork_outputs`. This is finite
closed-term history-sensitive divergence plus a bounded branch detector,
not a machine or universality proof. The precise source comparison is in
`LITERATURE_WATCH_2026-12-03.md`.

## Synthesized stable zero-positive readout — 2026-12-04

The fork observer does not transfer to the archive dispatcher. A second
exhaustive search covered all 59,049 three-state tables on the exact `F0`
continuation and `F0` suffix, using the zero callback and positive levels
`0..4` and all 33 states of each 32-step LO trace. It found 906 tables whose
state is constant along each branch and different between zero and every
tested positive level. The first table has `S` state 0 and row-major table
`[2,0,1,1,0,1,0,0,0]`; call it the stable table below.

The selected table passed an expanded Rust replay for positive levels
`0..128`, each with 32 LO steps, for each suffix list `[]`, `[F0]`, `[F1]`,
`[S]`, and `[F0,F1]`, always with continuation `F0`: 645 branch traces all
preserved distinct constant states. The values vary with suffix. For those
five suffixes, respectively, zero states are `2,0,0,0,2` and positive states
are `0,1,2,2,1`. Thus this table does not define one accepting-state set that
works uniformly across arbitrary caller suffixes. A broader finite check at
continuations `S`, `B`, and `F0..F8`, the same five suffixes, and levels
`0..4` found stable separation on 25/275 branch traces, all at continuation
`F0`. This is a context-specific selector primitive, not a uniform zero
test, machine instruction, or universality result.

Lean formalizes the table as `b06StableDispatchObserver`. The theorem
`b06StableDispatchObserver_boundary_samples` verifies the exact boundary
states through level 128 for all five suffix lists, with axiom audit
`[propext, Classical.choice, Quot.sound]`. Theorems
`b06StablePositiveResume_first_lo` and `b06StableZeroResume_first_lo` prove
the first LO contraction of each branch; the suffix-lifted versions prove
these remain LO steps for every finite caller suffix. The two core-step
audits are `[propext]`; both suffix-lifted audits are
`[propext, Quot.sound]`. The finite theorem
`b06StableDispatchObserver_first_step_suffix_samples` verifies exact observer
values after that step for levels through 128 and the five suffix lists; its
audit is `[propext, Classical.choice, Quot.sound]`. The full 32-step stability
extension remains Rust evidence, not a Lean theorem.

Reproduce the release probes with:

```sh
nix develop .#search -c cargo run --release --locked --manifest-path problems/wolfram-s-combinator/search/Cargo.toml --example b06_archive_dispatch -- --full-trace-zero-positive-observer-synthesis-only
nix develop .#search -c cargo run --release --locked --manifest-path problems/wolfram-s-combinator/search/Cargo.toml --example b06_archive_dispatch -- --stable-candidate-trace-only
nix develop .#search -c cargo run --release --locked --manifest-path problems/wolfram-s-combinator/search/Cargo.toml --example b06_archive_dispatch -- --dispatch-candidate-positive-growth-only
```

Next prove observer stability over the full selected macro for arbitrary
payload levels and quantify the carried suffix; then check whether the output
returns to a representable next dispatcher configuration. Do not extrapolate
from the fixed `F0` continuation. No Frontier15.

Recompile the Lean module in the pinned local environment (the existing pinned
Mathlib checkout is reused):

```sh
nix develop -c bash -c 'cd /home/sguzman/Code/Math/lemora/.workspace/formal-conjectures && lake_path="$(lake env printenv LEAN_PATH)" && LEAN_PATH="/home/sguzman/Code/Math/lemora/.workspace/frontier14-proof-resume/problems/wolfram-s-combinator:$lake_path" elan run leanprover/lean4:v4.33.1 lean -o /home/sguzman/Code/Math/lemora/.workspace/frontier14-proof-resume/problems/wolfram-s-combinator/B06ArchiveDispatch.olean /home/sguzman/Code/Math/lemora/.workspace/frontier14-proof-resume/problems/wolfram-s-combinator/B06ArchiveDispatch.lean'
```

## Caller-suffix counterexample and observer-family refinement — 2026-12-04

The selected table `[2,0,1,1,0,1,0,0,0]` has a direct suffix collision.
For `A = S B B`, its observer state is 1, so both prior boundary states 2
(zero) and 0 (positive) map to 0 after appending `A`. Lean theorem
`b06StableObserver_A_suffix_collision` proves both values for every positive
level `k`; its audit is `[propext, Classical.choice, Quot.sound]`. The pinned
Lean 4.33.1 module compile exits 0, and the compile log has no `sorryAx` or
`trustCompiler`. Rust reports 0/129 stable separators under this suffix for
the 32-step traces.

A bounded replacement synthesis over all 59,049 three-state bottom-up
observers found 90 tables stable and separating on the 33 snapshots for zero
and positive levels `0..4` across six suffixes: empty, `[F0]`, `[F1]`, `[S]`,
`[F0,F1]`, and `[A]`. The first table
`[1,0,0,1,2,2,0,0,0]` extended to levels `0..128` and retained stable
separation on all 129 positive levels for each of those six suffixes. It
collides stably at all 129 levels with `[S,S]`. Including `[S,S]` in the
bounded synthesis leaves 60 candidates; this does not show that the wider
three-state class is exhausted.

We also tested a structural sufficient condition for arbitrary finite suffix
preservation. Compute reachable observer states from the S-state and hole
state 0 under the table, then require each reachable right-argument action to
be injective on that reachable set. Exhausting all 59,049 tables yields 9,981
tables satisfying suffix injectivity, of which 7,653 keep constant states on
all six bare 32-step traces (zero and levels `0..4`); none separates zero from
all five positive traces. This is an exact finite Rust classification, not a
Lean theorem or an obstruction beyond the stated three-state observer class
and trace family. The old and replacement tables are not S-algebra models.

Reproduce the new searches with:

```sh
nix develop .#search -c cargo run --release --locked --manifest-path problems/wolfram-s-combinator/search/Cargo.toml --example b06_archive_dispatch -- --cross-suffix-stable-observer-synthesis-only
nix develop .#search -c cargo run --release --locked --manifest-path problems/wolfram-s-combinator/search/Cargo.toml --example b06_archive_dispatch -- --cross-suffix-candidate-growth-only
nix develop .#search -c cargo run --release --locked --manifest-path problems/wolfram-s-combinator/search/Cargo.toml --example b06_archive_dispatch -- --injective-context-observer-synthesis-only
```

Park this finite observer subroute. The next B06 task is to track two distinct
relayed payloads through a second active tower-pair dispatch, with arbitrary
caller suffixes retained, and check whether control and payload return to a
representable dispatcher configuration. None of these observer results
establishes a machine or universality. No Frontier15.

## Payload-injective second dispatch — 2026-12-04

The observer subroute did not yield a suffix-uniform 3-state readout, so B06
returned to its data-preservation objective. Named the positive endpoint as
`archiveActivePositiveIteratorNext k payload` and the zero endpoint as
`archiveActiveZeroIteratorNext payload`. These match the endpoints in
`archiveActive_positive_iterator_suffix_lo` and
`archiveActive_zero_iterator_suffix_lo`, which give the selected LO paths for
arbitrary payloads and arbitrary finite suffixes.

The endpoints are injective in the payload. In particular,
`applyLOArguments_suffix_left_injective` strips a common caller suffix by
constructor injectivity, and the zero and positive endpoint maps each have
explicit injectivity theorems. All five new declarations audit with no axioms.
Therefore two distinct payload terms cannot become the same endpoint after a
second dispatch, even with a common arbitrary suffix. This proves data
retention at this macro boundary; it does not show that a payload controls the
next branch or that the result belongs to a closed machine configuration
grammar.

The focused Rust replay used payloads `S` and `B`, controls 0 through 3, and
suffixes `[Var 7]`, `[Var 7, Var 8]`, and `[F1, Var 9]`. Its 12 paired cases
matched the exact 5-step zero or 2-step positive endpoints, remained distinct
between payloads, and retained each marker once. Reproduce with:

```sh
nix develop .#search -c cargo run --release --locked --manifest-path problems/wolfram-s-combinator/search/Cargo.toml --example b06_archive_dispatch -- --archive-relay-distinct-payloads-only
```

The relay-generated payload is already covered by
`archiveActive_positive_frame_second_dispatch_lo`; the selected path continues
for 20 more steps in `archiveActive_positive_frame_two_endpoint_shifts_lo`,
retaining its generated history, and `archiveActive_zero_endpoint_BP_four_lo`
continues the `B P` endpoint. The next task is to define a
history-expanded configuration grammar containing these exact terms, then
test its closure and control/payload decoder under the following dispatch
with arbitrary suffixes. No Frontier15.

## Zero-history endpoint follow-on — bounded strict-LO probe — 2026-12-04

The exact endpoint of `archiveActive_zero_endpoint_BP_four_lo` is
`(((tail middle) copiedMiddle) event)` before the caller suffix. A new focused
Rust probe appends one inert marker `Var 77` and follows the next 32 strict-LO
steps for payloads `S` and `B`. Both traces remain reducible at step 32; every
selected redex address begins with `L`, so the marker remains exactly once.
The initial outer spine arity is 8 and the final arity is 18 (maximum 19).
Leaf counts go from 121 to 711 for `S` and 141 to 692 for `B`.

This is a bounded replay, not a theorem of divergence, an unbounded-growth
claim, or a machine transition. In particular, the experiment supplies no
decoder that turns any later term into `(control, payload, history)`. It shows
why simply treating the retained zero endpoint as a fresh `archiveActive`
configuration is not justified: its next activity must first be parsed and
proved to re-enter a specified grammar.

Reproduce the probe in the pinned local environment:

```sh
nix develop .#search -c cargo run --locked --manifest-path problems/wolfram-s-combinator/search/Cargo.toml --example b06_archive_dispatch -- --archive-zero-history-follow-on-only
```

Next formalize the exact first LO successor of this endpoint and test a
history-expanded grammar with an explicit decoder. No Frontier15.

## Retained zero-history call interface — 2026-12-04

Theorems `archiveActive_zero_endpoint_BP_first_step_lo` through
`archiveActive_zero_endpoint_BP_sixth_step_lo` prove the first six exact
strict-LO contractions after `archiveActive_zero_endpoint_BP_four_lo`, for
arbitrary payload and finite caller suffix. With `q = B payload`, the path
contracts the saturated prefix `S S payload (B q)` inside
`tail = q (B q) (T_1 q)`, then peels the exposed S redexes and the embedded
seed `T_1 q = S S T_0 q`. The sixth step exposes the next active prefix
`B payload payloadCall payloadArg`, leaving the earlier right call, middle,
copied middle, event, and caller suffix in place.

Theorem `archiveActive_zero_endpoint_BP_payload_call_exact` identifies the
next two native contractions: the generic B iterator applies the original
arbitrary payload to `payloadCall` and `payloadArg`, yielding
`payloadCall payloadArg (payload payloadCall payloadArg)`. The theorem retains
the earlier call and all accumulated history as a passive suffix. The pinned
Lean 4.33.1 module compile exits 0; all seven new path/call declarations audit
to `[propext, Quot.sound]`.

The focused Rust replay checks exact equality with the fourth, fifth, and
eighth residual formulas for payloads `S` and `B`; all assertions pass before
each trace continues to 32 steps. This is a data-bearing call interface, not
yet source-machine semantics: there is no control decoder, transition
invariant, or demonstrated re-entry into the dispatcher. Next define a
history-expanded call/return grammar and test whether it can decode the
control and payload.

## Two-frame handoff state decoder — 2026-12-06

The exact two-frame zero-payload handoff now has a named generated history
`archiveTwoFrameCycleHistory`. Its endpoint is
`archiveActive frameLevel (archiveFrame (nextLevel + 1))`, after prepending
six data-bearing terms and preserving the arbitrary caller suffix. Lean proves
`archiveActive_injective` and `archiveFrame_injective`; consequently equality
of two such endpoints forces equality of both `frameLevel` and `nextLevel`.
The composed theorem `archiveActive_positive_zero_two_frame_cycle_reaches_decoded_state`
packages the exact selected path with that named history.

Pinned local Lean 4.33.1 compiled the complete `B06ArchiveDispatch.lean`
module. All three injectivity theorems audit to `[propext, Quot.sound]`; the
composed path has the same dependencies. The log is
`/tmp/lemora-b06-two-frame-decoder-lean.log`; it contains no errors,
`sorryAx`, or `Lean.trustCompiler`.

This is a concrete syntax decoder for the output of one zero-payload handoff.
It does not prove the next LO transition stays in this representation, nor
that either decoded level controls a reusable instruction. Next prove or
refute closure of this named configuration after a second dispatch, retaining
the exact history list and arbitrary suffix.

## Positive re-entry after the two-frame handoff — 2026-12-06

The positive returned-frame branch now has an exact next transition. For
`frameLevel > 0`, the decoder endpoint
`archiveActive frameLevel (archiveFrame (nextLevel + 1))` takes one positive
frame dispatch and reaches
`archiveActive (nextLevel + 1)
(tower (frameLevel + 1) (archiveFrame (nextLevel + 1)))`. Its generated
argument is prepended to the prior six-entry cycle history; that history and
the arbitrary caller suffix remain intact and ordered. The output syntax
uniquely determines both `frameLevel` and `nextLevel` by
`archiveTwoFramePositiveReentryState_injective`.

Pinned local Lean 4.33.1 full-module compilation exited 0. The helper,
injectivity lemma and composed transition audit to `[propext, Quot.sound]`;
the log is `/tmp/lemora-b06-night-final-lean.log`, with no errors, `sorryAx`,
or `Lean.trustCompiler`. This establishes a second selected transition only
under the positive-level premise. It says nothing about the zero branch or a
recurrent instruction, and is not a universality result.

## Positive tower-stack closure — 2026-12-07

The positive payload route generalizes from one stored tower level to any
finite list `levels` of positive levels over `archiveFrame n`. Define
`archiveTowerStack levels frame` by nesting each `tower level` around the
remaining stack. The helper `archiveTowerStack_frame_activate_suffix_lo`
proves that selected-LO reduction exposes the inner frames first, retaining
each predecessor in that order before the supplied activation argument and
arbitrary suffix.

For `n > 0`,
`archiveActive_positive_tower_stack_reentry_lo` then returns
`archiveActive n (tower (n+1) payload)`. Since this new payload is exactly the
old stack with level `n+1` prepended, the positive stack grammar is closed
under one macro and the active index stays fixed. Each pass also prepends its
readback history and generated argument. Both new declarations audit to
`[propext, Quot.sound]` in a successful full Lean 4.33.1 module compile; see
`search/results/b06-positive-stack-reentry-2026-12-07.txt`.

The positive macro is now composed for any finite number of rounds. After
`k` rounds the level list is `n+1` prepended `k` times to the initial list;
the exact history satisfies `H_0=[]` and
`H_(k+1)=roundHistory(levels_k) ++ H_k`. The full-module audit for
`archiveActive_positive_tower_stack_iterated_lo` is also
`[propext, Quot.sound]`.

The progress count is syntactically decodable for a fixed starting stack.
`archiveTowerStack_iterated_leaves` gives payload size
`leaves(initialPayload) + k*(7+2*n)`, and
`archiveActive_positive_tower_stack_rounds_injective` proves equal active
payloads force equal round counts. Thus the route carries a recoverable unary
progress counter while its active index stays fixed. There is no demonstrated
decrement or zero test in this grammar; the result narrows the machine-building
question rather than answering it. Full Lean evidence is in
`search/results/b06-positive-stack-count-decoder-2026-12-07.txt`.

Two bounded Rust runs replayed the 15-step handoff and then 96 more strict-LO
steps. They retained a marker and reached spine arity 56, but finite traces do
not prove an infinite run or a computation encoding. The zero-index branch,
mutable control state, machine simulation, and universality remain open.
Frontier15 stays closed.

## Direct zero-index frame probe — 2026-12-07

To test the zero side from the same raw syntax family, the bounded Rust
reducer started at `archiveActive 0 (archiveFrame r)` for `r=0,1,2`, with one
passive marker. In every case the first five contractions matched the Lean
formula `archiveActiveZeroIteratorNext (archiveFrame r)` from
`archiveActive_zero_iterator_suffix_lo`. The reducer then took 75 more steps.
All three traces retained the marker, grew from 39/47/55 leaves to
3303/3605/4226 leaves, and remained below the 500,000-leaf guard. Exact
snapshots and command are in
`search/results/b06-zero-frame-self-trace-2026-12-07.txt`.

Lean also proves `archiveActiveZeroIteratorNext_frame_injective`: with any
common caller suffix, equal immediate zero-iterator results force equal
archived frame labels. The full-module audit is `[propext, Quot.sound]`.
Thus the frame label is syntactically decoded at the first zero-iterator
endpoint.

The bridge continues exactly three contractions beyond that endpoint.
`archiveActive_zero_archiveFrame_reentry_lo` composes the zero iterator, the
positive tower iterator at level one, and frame activation. For any `r` and
caller suffix it returns to `archiveActive r tail`, with the generated
predecessor and event prepended to that suffix. The theorem audits to
`[propext, Quot.sound]`. Rust now asserts the complete eight-step endpoint for
`r=0,1,2`; the existing run continues each case through 80 strict-LO steps,
retaining the marker and reaching 3303, 3605, and 4226 leaves respectively.
The full-module Lean log and Rust run are recorded in
`search/results/b06-zero-frame-self-trace-2026-12-07.txt`.

For `r=0`, the returned active index is again zero, but its payload `tail` is
not shown to belong to the prior archive-frame payload grammar. This is one
exact bridge, not a repeatable zero macro, zero-test instruction, infinite
orbit proof, or computation encoding. Next characterize `tail` and test a
second active-zero dispatch for closure in a broader named grammar.

## Two consecutive zero-boundary dispatches — 2026-12-06

For the frame-zero seed, the next dispatch from the first returned `tail` is
also exact. `archiveActive_zero_archiveTail_reentry_lo` proves that it
activates the frame nested in `tail` and returns to active index zero with
payload `B (archiveFrame 0)`. The first seed from the earlier dispatch, the
second tail, its generated predecessor and event, and all previous history
are retained in exact order. Composing the first and second bridges gives
`archiveActive_zero_archiveFrame_two_rounds_lo`, a 16-contraction theorem
under any caller suffix. Both declarations audit to `[propext, Quot.sound]`.
The Rust probe checks the exact endpoint and continues the trace to step 80;
see `search/results/b06-zero-frame-two-rounds-2026-12-06.txt`.

This gives a two-round route only. The output payload is `B (archiveFrame 0)`,
which is not one of the existing `archiveTowerStack` forms, and it remains at
active index zero. Determine whether another mixed-family decoder can
repeatedly update this state. Do not infer universality or an unbounded
machine from the two checked rounds.

The nonmembership claim is now kernel-checked as
`archiveBFrame_not_tower_stack`. The proof uses leaf counts: the base frame
has 13 leaves, `B (archiveFrame 0)` has 15, and a nonempty stack adds at least
the 5 leaves of its outer tower to a payload of at least 13 leaves. The
supporting monotonicity lemma and nonmembership theorem audit to
`[propext, Quot.sound]` in the full B06 module.

## Exact continuation to step 25 — 2026-12-06

The generic theorem `B_application_suffix_lo` expands a saturated `B = S S`
call in two selected contractions and preserves arbitrary caller arguments.
Composing it with the two tower iterators gives
`archiveActive_zero_BFrame_nine_lo`. From the two-round payload, define
`tail = payload (B payload) seed`, `generated = T_0 payload tail`, and
`frame = archiveFrame 0`; the exact result is `tail generated ((frame tail)
generated)` followed by the new event and all earlier history. Rust asserts
this syntax at step 25 of the original strict-LO trace. Both Lean declarations
audit to `[propext, Quot.sound]`; the assertion passed in the pinned local
Rust shell. This names the next residual but does not show it belongs to a
closed grammar or returns to a previous state. See
`search/results/b06-zero-frame-two-rounds-2026-12-06.txt`.

The next four contractions expand the nested B calls once more. The
13-contraction composite theorem `archiveActive_zero_BFrame_thirteen_lo`
reaches `u r ((payload u) r)`, where `u=T_1 payload` and
`r=(frame (B payload))u`, followed by the newly generated argument, callback,
event, and prior history. Rust asserts this exact state at total step 29 from
the original frame-zero input. The audit remains `[propext, Quot.sound]` and
the bounded assertion passes. This reveals another finite layer only; no
inductively closed grammar or computation is proved. The step-29 evidence and
the next decoder question are recorded in the result file.

Applying the positive tower iterator to the step-29 leading term and then
expanding its next B frame gives the 17-contraction theorem
`archiveActive_zero_BFrame_seventeen_lo`. Its endpoint is
`relay nextGenerated ((frame relay) nextGenerated)`, followed by the next
dispatch argument and retained history. Rust asserts this at total step 33 of
the raw frame-zero trace. The longer prefix is still a finite transition, not
a closed grammar or computation encoding.

The 18-step theorem `archiveActive_zero_BFrame_eighteen_lo` appends the frame
activation and returns to `archiveActive 0 (B (B (archiveFrame 0)))` with all
intermediate arguments retained. In the bounded raw trace, exact active
prefixes `archiveActive 0 (B^n (archiveFrame 0))` appear for `n=1..6` at steps
`16,34,60,94,136,186`; a follow-up 500-step probe extends the observations
through `n=10`, at steps `244,310,384,466` for the additional four depths.
Their retained suffix lengths are `7,14,24,37,53,72,94,119,147,178`.
Both sequences match the candidate quadratic formulas on all ten checked
cases. The Rust probe asserts these finite observations, but no general
recurrence theorem is yet proved. The next task is a depth-indexed transition
with exact history update, or a counterexample to this candidate family.

A further pinned run checks the actual suffix vectors at consecutive active
checkpoints. For each B-depth `n=1..9`, the depth-`n+1` suffix ends in the
entire depth-`n` suffix, with a new leading block of `3n+4` arguments. This is
stronger than a length comparison but remains a bounded observation. The
candidate Lean statement is `H_(n+1) = P_n ++ H_n` with the active transition
costing `8n+10` contractions; the `n=1` transition is the existing 18-step
theorem and has a distinct base block.
For `n>=2`, the current candidate definition is now in `B06ArchiveDispatch.lean`:
`P_n` starts with `s=T1 q`, where `q=B^n(frame0)`, then for `j=0..n` appends
`[T0 q r_j, (B^(n-1) frame0) r_j (T0 q r_j), q s r_j]`, with
`r_0=frame0 (B^(n+1)frame0) s` and
`r_j=(B^j frame0) (B^(n+1)frame0) s` for `j>0`. The exact term blocks were
checked in the Rust run for `n=2..9`; Lean proves only the block length
`3n+4`, not the LO transition itself.

The path-length accounting is now exact in Lean. A generic
`archiveActive_zero_BPower_nine_lo` proves `LOStepsExact 9` for each payload
`B (B^k frame0)` with event and caller suffix retained. The `n=1` base
transition `archiveActive_zero_BFrame_eighteen_lo_exact` proves the return
from `B frame0` to `B^2 frame0` in `LOStepsExact 18`, preserving its seven
history entries. These exact counts do not establish the indexed transition
or history recurrence for `n>=2`; that remains the next proof obligation.
The local pinned compile and axiom outputs are in
`/tmp/lemora-b06-exact-transition-base-2026-12-07.log`.

## Queue-cycle correspondence — 2026-12-06

Lean proves
`archiveBPowerHistoryBlock (m+1) = archiveQueueTowerPairCycleBlock 0 m`.
The matching terms are direct: with `base=archiveFrame 0`, `q=B^m base`,
`x=B q`, and `y=T1 x`, the queue macro's base cell `base (B x) y` is `r_0`;
its three-record countdown for levels `1..m+1` is exactly the candidate
history entries `j=1..m+1`, while its leading `[y,z,qCell,g]` is the seed and
the `j=0` triplet. Thus the existing queue-cycle path theorem at `i=0,m`
proves the same exact duration `8m+18 = 8(m+1)+10` and emits `P_(m+1)`.

The active-state bridge is now closed. `archiveActive_zero_queue_dispatch_source_lo_exact`
proves that three selected LO contractions turn `archiveActive 0 x` into the
matching queue dispatcher with its canonical initial cell. For `x=B^(m+1)
frame0`, the generic countdown drains `8*(m+1)` contractions, and the
terminal-seed lemma returns to `archiveActive 0 (B^(m+2) frame0)` in seven
more. The history block is exactly `P_(m+1)` and any caller suffix is
preserved. Thus `archiveActive_zero_BPower_indexed_transition_lo_exact` proves
the full indexed transition for every `m : Nat` (equivalently every depth
`n=m+1>=1`) at exact cost `8n+10`, with block length `3n+4`.

The focused Rust replay independently checked the bridge and final active
endpoint for depths 1 through 4, including two suffix variants at every
depth. Each source reached queue dispatch at offset 3; active endpoints were
at offsets 15, 23, 31, and 39 from that queue source, matching the formal
countdown-plus-seed path. Command:
`nix develop .#search -c cargo run --release --locked --manifest-path
problems/wolfram-s-combinator/search/Cargo.toml --example
b06_archive_dispatch -- --archive-bpower-queue-bridge-only`. See
`search/results/b06-indexed-active-transition-2026-12-06.txt`.

The B-power family is now an indexed unary increment with retained history;
this alone is not a conditional update or computation result. The adjacent
`archivePayload` family already has a Lean-proved positive counter decrement
(`archiveActive_positive_payload_decrement_lo`) and a separate zero-boundary
handoff. Next determine whether the increment family and payload countdown
can be joined into one closed state grammar, including a repeatable zero
branch. Do not infer machine universality from either macro in isolation.

The boundary composition is now explicit in
`archiveActive_positive_payload_decrement_to_zero_handoff_lo`: for the
payload encoding, one decrement from count 1 to count 0 composes with the
zero iterator's unfold, preserving its three decrement records, two outer
iterator records, and arbitrary suffix. The result is the raw residual
`(seed tail) ((S (archiveFrame (m+1)) seed) tail)`. The Lean audit is
`[propext, Classical.choice, Quot.sound]`.

`archiveActive_positive_payload_one_zero_branch_reentry_lo` composes the same
count-1 decrement directly with the stored two-frame zero branch. From
`archiveActive (m+1) (archivePayload 1 (m+1) (archiveFrame (nextLevel+1)))`,
it returns to an active state at `nextLevel+1` with payload
`T_(m+2) (archiveFrame (nextLevel+1))`. It retains the generated branch
record, two-frame cycle history, three decrement records, and arbitrary
caller suffix. Its audit is also `[propext, Classical.choice, Quot.sound]`.
Together with the positive decrement theorem, this gives a
conditional decrement-and-branch macro for the archivePayload convention.
The destination uses the two-frame re-entry encoding rather than
`archivePayload`, so repeated counter execution in one state grammar, a common
increment/decrement architecture, two writable registers, and universality
remain open.

## Closed mixed countdown and stack-growth grammar — 2026-12-06

`ArchiveMixedControlState` packages the payload counter and its zero target
into two modes. `payloadCounter outerLevel countMinusOne target` represents the
active term with positive payload count `countMinusOne+1` and seed
`archiveFrame (target+1)`. At counts above one, the selected macro decrements
the count and preserves the target. At count one, the composed zero branch
switches to `stackGrowth` at `target+1`, initialized with positive tower stack
`[outerLevel+2]` over that target frame. Each later stack macro prepends another
`target+2` tower layer. Both modes retain generated history before the
arbitrary caller suffix.

Lean proves `archiveMixedControlState_next` for every state in this grammar
and `archiveMixedControlState_finite_run` for any finite number of macros.
The latter composes one strict-LO path and preserves all history. Both audit
to `[propext, Classical.choice, Quot.sound]` in the fresh pinned check.
The focused Rust command
`nix develop .#search -c cargo run --release --locked --manifest-path
problems/wolfram-s-combinator/search/Cargo.toml --example
b06_archive_dispatch -- --archive-mixed-control-only` passed 27 positive
decrement cases (outer levels and targets 0..2; predecessor counts 1..3),
then three count-one zero-branch re-entries and one stack-growth step for each
case. The positive paths took 6 contractions; the sampled branch paths took
21 and stack-growth paths 5, with two caller markers retained. Full details
are in `search/results/b06-indexed-active-transition-2026-12-06.txt`.

This is a closed two-mode macro grammar with a one-way switch from countdown
to stack growth. It has no path back from stack growth to the payload-counter
mode, no second writable register, and no program composition or halting
reflection. Next search for a return/reset macro from the stack mode into a
fresh payload counter, or prove a precise obstruction for this family.

## Zero-index counter to B-power reset lead — 2026-12-06

A focused Rust trace from `archiveActive 0 (archivePayload 1 0 frame0)`
confirms the Lean-proved 11-step decrement to count zero. From that endpoint,
the selected LO trace contains an active `frame0` prefix at +22 and active
`B frame0` at +38, with the caller marker retained. The latter is consistent
with composing the first observed prefix with the existing 16-step
`archiveActive_zero_archiveFrame_two_rounds_lo`. See
`search/results/b06-zero-counter-reset-2026-12-06.txt` for command and bounds.

This is bounded replay evidence: the exact 22-step payload-zero to active-frame
bridge remains unproved, so it cannot yet be composed with the indexed B-power
theorem as a formal reset macro. The new Lean syntactic disjointness results
also show that the current positive stack-growth mode is not a payload-counter
endpoint, and neither mixed mode is a zero-index B-power state. Continue by
proving the 22-step reset with arbitrary suffix or by tracing a different
counter encoding. The prefix through the +7 residual is now an exact theorem,
`archiveActive_zero_payload_stage7_lo_exact`, with its selected event and
caller suffix retained. Its audit is `[propext, Quot.sound]`; the remaining
15-contraction corridor is still open. A separate lemma,
`archiveFrame_s_continuation_activate_lo`, proves the final two-step
frame-headed relay for any payload and suffix. The +20 Rust checkpoint has
the corresponding frame-headed shape, but the preceding 13 contractions
have not yet been connected to it in Lean. The two frame re-entries are now
also proved at exact cost 8 each, and
`archiveFrame_s_continuation_to_BPower_one_lo_exact` composes both rounds
after the relay: exactly 18 contractions from the +20 shape reach active
`B frame0`, preserving the complete generated history and arbitrary caller
suffix. The focused Rust probe asserts the observed +20 spine prefix matches
the theorem's full `S frame0 (B (S frame0)) frame0` source shape, including
the root head. The 13 earlier
contractions remain the outstanding bridge.
At +7 the root is also headed by `S`, but overapplication blocks contraction
there; the selected redex lies lower on the left spine. The probe records the
root-redex check to keep the spine display distinct from the actual redex.

## Exact zero-payload reset to the B-power family — 2026-12-07

The previously open 13-step corridor from the +7 payload residual to the +20
relay source is now factored into five zero-iterator contractions, one frame
activation, and seven generic active-zero contractions. The theorem
`archiveActive_zero_payload_stage7_to_stage20_lo_exact` preserves the full
history prefix and arbitrary caller suffix. Composing it with the seven-step
payload prefix and the 18-step frame relay/cycle yields
`archiveActive_zero_payload_to_BPower_one_lo_exact`: exactly 38 contractions
from `archiveActive 0 (archivePayload 0 0 frame0)` to
`archiveActive 0 (B frame0)`, with 14 generated entries before the caller
suffix. Its fresh Lean axiom audit is `[propext, Quot.sound]`; targeted
`bash scripts/check-lean.sh A01Selector B06ArchiveDispatch` completed without
errors or forbidden axioms.

The count-one decrement is now separately formalized as
`archiveActive_zero_payload_decrement_lo_exact`, with exact cost 11 from
`archivePayload 1 0 frame0` to `archivePayload 0 0 frame0`. Its four phases
cost 5+2+3+1 and preserve the four-entry decrement history plus arbitrary
caller suffix. Composing it with the 38-step reset gives
`archiveActive_positive_payload_to_BPower_one_lo_exact`: exactly 49
contractions from count one to active `B frame0`, retaining all 18 generated
entries and the caller suffix. Both new results audit to `[propext,
Quot.sound]`.

The focused Rust reset replay passed again. It found the frame prefix at
offset 22 and B-power depth 1 at offset 38 after the zero state, hence at
total offset 49 from count one. It stopped below its 250,000-leaf guard
(2,394 leaves) and retained the marker once.

The reset joins the payload countdown to the indexed B-power increment
family, producing a countdown-then-grow path. It still has no return from the
B-power family to a payload counter and supplies no repeatable conditional
update architecture, second writable register, or program composition. Next
test whether an encoded branch/control field can select a different macro;
otherwise retain this as a one-way construction.

## Control-state closure test — 2026-12-07

The zero-index B-power family does not return to the `archivePayload`
counter grammar at indexed macro boundaries. `bIter_positive_spineArgs_length`
shows every positive B-iterate has two left-spine arguments, whereas
`archivePayload_spineArgs_length` gives four. Consequently
`archiveZeroBPower_ne_archivePayload` proves disjointness for every positive
B-depth, every payload counter, frame label, and seed. The Lean audit is
`[propext, Quot.sound]`.

The focused Rust bridge probe also varied the caller suffix between a single
marker and two distinct markers at depths 1 through 4. In all eight cases the
same next B-power payload was reached at exact cost `8n+10`, with the same
history block before the untouched suffix. Command:
`nix develop .#search -c cargo run --release --locked --manifest-path
problems/wolfram-s-combinator/search/Cargo.toml --example b06_archive_dispatch
-- --archive-bpower-queue-bridge-only`.

This disposes of the simple proposal to use a carried suffix as the controller
for the B-power increment: the transition preserves it and ignores it, while
the next active payload is syntactically outside the payload-counter family.
It is an obstruction only for these indexed boundary states and this suffix
calling convention. Other payload grammars or a control tag placed inside the
active data remain open. Next test whether a tag inside the counter payload can
select distinct verified next macros without losing the tag or caller data.

## Target-labelled zero branch — 2026-12-07

The theorem `archiveMixedControl_zero_branch_distinct_targets` formalizes the
count-one branch at the mixed-mode boundary. For any fixed outer level, two
distinct target labels, and the same arbitrary caller suffix, each
target-labelled count-one state has a selected strict-LO path into its
corresponding target-labelled stack-growth state. The two destination active
terms are proved distinct. The theorem audits to
`[propext, Classical.choice, Quot.sound]` in a fresh
`bash scripts/check-lean.sh A01Selector B06ArchiveDispatch` run; the log has
no errors, `sorryAx`, `Lean.ofReduceBool`, or `trustCompiler`.

The focused `--archive-mixed-control-only` Rust replay independently passed
sampled branches for three target labels, with 21 contractions per branch,
followed by five-step stack growth and two suffix markers retained. This is
bounded replay evidence. The formal statement establishes distinct
target-selected endpoints under one suffix, but the target is already part of
the input state. It does not show a branch chosen from a shared state by a
runtime condition, a return to counter mode, or a repeatable instruction
cycle. Next investigate whether an internal condition can select between
these target-labelled macros while preserving the rest of the encoded state.

The follow-up theorem `archiveMixedControl_counter_selects_phase` makes the
zero/nonzero test explicit for a fixed target: encoded count one branches to
that target's stack-growth mode, while every larger count decrements and
stays in counter mode. Both paths preserve an arbitrary caller suffix. A
fresh targeted Lean check passed; its audit is `[propext, Classical.choice,
Quot.sound]`. This is a condition-dependent one-way phase selector. It still
does not choose between two target labels from a common source state or return
to counter mode after switching.

## Stack return boundary — 2026-12-07

`archiveMixedControl_stackGrowth_iterated_no_counter` now connects the
positive-stack iterator to the mixed state grammar. For any legal stack,
finite round count, and caller suffix, the macro path ends in stack mode with
the same target and exactly one `target + 2` tower level prepended per round.
At every such endpoint the mixed-state term is syntactically distinct from
every `payloadCounter` state. Its fresh axiom audit is `[propext,
Quot.sound]`, with no errors or forbidden axioms in the B06 log. This rules
out a counter reset within the existing positive-stack macro grammar.

The focused Rust control replay now checks six successive stack rounds for
each of three sampled target/outer-level pairs. Exact contraction counts are
`[5, 7, 9, 11, 13, 15]` for every sample, and the two caller suffix markers
remain in place. The zero-sentinel experiment additionally checked 15
leftmost-outermost traces with level lists `[0]`, `[1,0]`, `[0,1]`, `[2,0]`,
and `[0,2]` at active indices 1–3. It found no sampled `archivePayload`
counter endpoint in the first 2,048 contractions (candidate counter/frame/
seed labels 0–3 and active indices 1–4); the marker remained and all traces
were still reducible at the bound. The maximum observed leaf count was
244,334. This bounded miss is not a general obstruction.
The current stack grammar is closed and one-way; the next candidate needs a
different active-data encoding that can return to counter mode.

## Same-frame conditional update — 2026-12-07

Two suffix-preserving theorems now package the archived selector through its
continuation activation. For a common `archiveFrame n`, positive tower index
`k+1` reaches the next active pair with the positive predecessor/successor
record as one explicit callback argument. Index zero reaches that same active
pair with the zero-iterator recursive argument and duplicated tail as two
explicit arguments. Any caller suffix remains after these callback values.
The branches therefore update the active continuation and leave
distinguishable retained data; they are not the earlier stack-growth-only
macro. Fresh `bash scripts/check-lean.sh B06ArchiveDispatch` passes, and both
new declarations are included in the printed axiom audit.

The focused Rust replay at the common `frame2` continuation matches both
complete endpoints: 5 contractions for positive input and 10 for zero input,
with two suffix markers preserved on each route. This supplies a conditional
branch/update primitive in the restricted archive encoding. It does not yet
provide a consumer that inspects the different callback arities, a repeatable
instruction grammar, recursive calls, or halting reflection. The common
follow-on result below retains these registers passively.

That common-consumer test now has a first positive result. Theorems
`archiveInvoke_positive_common_followup_suffix_lo` and
`archiveInvoke_zero_common_followup_suffix_lo` compose both branch endpoints
with the same positive active iterator at any outer index `n+1`. The iterator
updates the active payload and carries the one or two callback arguments
ahead of any caller suffix. The focused Rust replay confirms the common
follow-on takes two contractions on either branch and preserves callback
arguments plus both caller markers. This is composition with passive register
retention: the follow-on does not inspect the callback data, so a shared
conditional instruction grammar, recursion, and halting reflection remain
open.

## Branch-selected seed handoff — 2026-12-07

The branch endpoints also admit a common seed-call residual. From the
positive index-two branch, the unit payload counter decrements once and then
hands control to its stored seed. From the zero branch, the zero payload
unfolds directly to its selected seed. Theorems
`archiveInvoke_positive_seed_handoff_suffix_lo` and
`archiveInvoke_zero_seed_handoff_suffix_lo` state these paths for every outer
frame index and arbitrary caller suffix. Their audits are
`[propext, Classical.choice, Quot.sound]`.

The focused Rust replay at `frame2` matched the complete seed-call endpoints
after 18 contractions from the positive input and 17 from zero, preserving
both caller markers and all branch callback entries. These are branch-selected
finite handoffs; the seeds differ, and the result does not call a shared
program state or prove recursion. The next obligation is to see whether these
residuals can normalize to one active instruction grammar without losing the
selected seed or pending callback.

## Seed-handoff active-prefix probe — 2026-12-07

After the exact handoff endpoints, the focused Rust replay scanned at most 64
additional leftmost-outermost contractions and retained both caller markers.
On the sampled positive index-two route at `frame2`, candidate decoding found
payload-counter prefixes `(count, frame) = (2,2), (1,2), (0,2)` at offsets
`+4`, `+10`, and `+16`. The seed was the same arbitrary term at all three
prefixes (79 leaves). This matches the shape expected from two applications of
the already-proved positive decrement macro, but the residual-to-prefix
normalization is not yet formalized.

The zero route reached some count-zero/frame-two payload prefixes in the same
bounded scan, interleaved with arity-three prefixes and changing seeds; the
current candidate grammar does not identify one uniform state sequence. These
readbacks are exploratory syntactic evidence only. They establish neither a
shared recursive call state nor a return edge.

## Positive seed counter cycle — 2026-12-07

The handoff residual now has a formal exact normalization into the active
counter grammar. The new suffix-preserving results include a 4-step
seed-call-to-active normalization, two 6-step positive counter decrements, a
7-step zero-payload unfold, a 15-step zero-seed-tail reentry, and a 16-step
seed counter round. Composing the 18-step positive handoff with the 31-step
counter/reset cycle proves
`archiveInvoke_positive_next_counter_lo_exact`: the positive index-two input
reaches the next active count-two counter after exactly 49 LO contractions.
The generated history remains ahead of an arbitrary caller suffix. A fresh
`bash scripts/check-lean.sh B06ArchiveDispatch` run passed; the new exact
results audit to `[propext, Quot.sound]`.

The Rust scan through 64 contractions found the first `(count, frame)` sequence
`(2,2)`, `(1,2)`, `(0,2)` at offsets `+4`, `+10`, `+16`, preserving a 79-leaf
seed, and another `(2,2)` at `+31` with seed size 44. A further candidate at
`+56` has seed size 90. A proposed repeated-`tower 3` formula for that second
reset failed and was removed. Thus the first counter/reset cycle is proved, but
the bounded second-cycle readback does not establish a uniform recurrence; its
seed formula remains open. The zero-route scan still alternates arity-three
prefixes with changing seeds and has no identified common state sequence.

The literature boundary remains important. Vatan's “On Universality of the S
Combinator” ([arXiv:2210.12893](https://arxiv.org/abs/2210.12893)) obstructs
ordinary `CL(S)` identity-like/K expressibility. The present theorem concerns a
finite, instrumented, selected-path macro, so it makes no ordinary S-only
universality claim. The B06 compiler target still needs a repeatable shared
instruction grammar, composition for arbitrary calls, recursive-call
semantics, and halting reflection.

## Two-phase positive seed orbit probe — 2026-12-07

The focused Rust scan now runs 300 contractions after the positive seed-call
residual. Let `base = archiveSeed 2 frame2`, let `A_k` be `tower 3` applied
`k+1` times to `base`, and let `B_k = (step (B step)) A_k`, with `step = S
frame2`. Structural Rust assertions identify active count-two endpoints
`A_0, B_0, A_1, B_1, A_2, B_2, A_3, B_3, A_4` at offsets
`31, 56, 85, 112, 143, 172, 205, 236, 271`. Between endpoints, the payload
count reads one and zero six and twelve contractions after each count-two
state. The sampled phase delays are `25+2k` from `A_k` to `B_k` and `29+2k`
from `B_k` to `A_(k+1)`, for `k=0..3`.

These are bounded exact-term readbacks under the pinned Rust leftmost-outermost
reducer, with both caller markers retained. The maximum sampled positive state
has 25,850 leaves and the 250,000-leaf guard did not trigger. Arity-three
intermediates appear at offsets 77, 133, 193, and 257; offset 81 has no active
prefix parse. This corrects the earlier mistaken interpretation of the +56
candidate as a simple reset. The two-phase pattern is a stronger target, not a
Lean recurrence proof. Next prove the two exact suffix-preserving phase macros
and their history blocks, then establish or refute induction in `k`. Even a
proved orbit would remain short of the B06 compiler fragment and halting
reflection.


The Rust probe now also asserts the complete count-two/count-one/count-zero
sequence at every sampled A/B endpoint through offset +283; the focused replay
passed with both caller markers retained. The first A0-to-B0 composition is
now in Lean source, combining two six-step decrements with the proved 13-step
nested-seed return. Its first history item was corrected to `tail` applied to
the returned payload. The fresh Lean check remains queued behind the shared
cache lock, so this composition is pending compilation and axiom audit. Next
derive the distinct B0-to-A1 phase and exact history block. Do not claim an
indexed orbit until both base phases and their induction are proved.


The corrected A0-to-B0 composition has now passed a fresh B06 Lean module check and audits to `[propext, Quot.sound]`. The final focused Rust run also asserts the observed B0-to-A1 route: count-zero B0 at +68, a non-mode active-index-two intermediate at +77, no active-prefix parse at +81, then A1 at +85. The 17-step return after the two counter decrements remains bounded evidence; its Lean history-preserving macro is the next target.

## Indexed positive orbit and zero-route scan — 2026-12-07

Lean now proves the arbitrary positive tower-stack phases and their induction:
for `k` cycles from the positive invocation handoff, the exact cost is
`2k^2 + 52k + 49`; the generated histories and arbitrary caller suffix remain
in order. The generalized stack unroll and zero reentry also accept any
archived counter level, while the positive orbit instantiates level two. The
fresh pinned `bash scripts/check-lean.sh B06ArchiveDispatch` run exited 0;
the invocation orbit audit is `[propext, Classical.choice, Quot.sound]`, with
no compile errors or forbidden axioms.

The focused Rust command
`nix develop .#search -c cargo run --release --locked --manifest-path
problems/wolfram-s-combinator/search/Cargo.toml --example b06_archive_dispatch
-- --archive-conditional-update-only` also exited 0 after extending the zero
branch scan to 600 contractions. It retained both caller markers and ended at
65,134 leaves, below the 250,000 guard. Candidate count-zero/frame-two
readbacks alternate at A offsets `8,38,72,110,152,198,248,302,360,422,488,558`
and B offsets `21,53,89,129,173,221,273,329,389,453,521,593`. Their seed
leaf counts rise by 11 per family round (A: 40 through 161; B: 86 through
207). The sampled offsets fit `A_j = 8+2j^2+28j` and
`B_j = 21+2j^2+30j` for `j=0..11`. These are bounded readbacks only: the zero
branch recurrence and its exact history blocks remain unproved, and the scan
found no positive-count candidate. The Rust build retains the existing
`unused n` and dead `frontier_side` warnings.

Next, formalize the zero-counter A-to-B and B-to-next-A phases with exact
histories and arbitrary suffixes, then try to connect them to the invocation
residual. The full compiler fragment, arbitrary program composition,
recursive-call semantics, and halting reflection remain open.

## Zero-seed indexed stack orbit — 2026-12-07

Lean source now contains exact zero-counter tower-stack phase lemmas. At stack
length `r`, A→B costs `2r+11`, B→next-A costs `2r+15`, and each cycle costs
`4r+26`; their generated records precede and preserve every caller suffix.
Induction over the tower-three seed layers gives
`archiveActive_zero_seed_two_phase_orbit_lo_exact`, with cumulative cost
`2k^2+28k` after `k` cycles from the first count-zero A state.

The zero invocation seed-call residual is also stated to normalize in eight
selected contractions to that first A state, preserving the prior handoff
records and suffix, then composed with the indexed orbit as
`archiveInvoke_zero_seed_two_phase_orbit_lo`. A focused Rust replay now checks
full-term equality after exactly eight contractions; it passes with all 15
history/suffix arguments intact. The 600-step scan also retains the bounded
A/B endpoint readbacks. The general compiler, arbitrary program composition,
recursive-call semantics, and halting-reflection obligations remain open.

## Counter-restoring tower-stack update — 2026-12-07

The zero and positive two-phase cycles now share a parameterized proof. For
any counter level `c` and positive stack of length `r` rooted at
`archiveSeed c (archiveFrame 2)`, the A phase counts down to zero and moves to
the zero-tail stack state in `6c+2r+11` contractions. The B phase runs the
restored counter down, advances the stack, and restores `c` in
`6c+2r+15`. Each full cycle therefore costs `12c+4r+26`, with full history
blocks preceding an arbitrary suffix. The exact indexed orbit from a one-layer
stack costs `2k^2+(12c+28)k` after `k` updates. All new Lean declarations
compile; countdown, phase, and cycle audits are `[propext, Quot.sound]`, and
the indexed orbit audit is `[propext, Classical.choice, Quot.sound]`.

The focused Rust replay checked one complete cycle for `c=0..3` at 30, 42,
54, and 66 contractions. Each endpoint had the same active counter and one
additional tower-three stack layer; both caller markers remained exactly
once. This verifies sample endpoints, while Lean proves the all-`c`, all-stack
history-preserving recurrence. The stack base is tied to `c`, so this remains
a paired encoding with a fixed update schema. It does not supply independent
register writes, arbitrary instruction composition, program labels or
backward jumps, or halting/output preservation and reflection. Next try to
decouple the seed-stack base from `c`, or construct a formal bridge to a
data-dependent backward transition.

## Counter reset from archived seed — 2026-12-07

The input payload count can now differ from the archived level encoded in its
seed. Starting with `archivePayload c 2 (towerStack levels (archiveSeed d
(archiveFrame 2)))`, the A phase runs `c` down to zero and dispatches through
the archived stack, entering payload count `d`. The B phase runs that restored
counter down and returns it to `d` while adding a tower-three wrapper. The
composed reset-and-stack update costs `6c+6d+4r+26`, where `r` is the current
stack length; histories are exact and caller-suffix preserving. It is a
restricted set/copy from the archived level, not arbitrary two-register
writing: the seed base remains tied to `d`.

Lean audits for the reset A phase and composed cycle are `[propext,
Quot.sound]`; the fresh pinned check passed with no forbidden axioms/errors.
Rust's focused probe checked all 16 `(c,d)` pairs in `{0,1,2,3}²`, with one
stack layer and two markers. It confirms the exact predicted payload count,
stack update, step count, and marker preservation for those bounded samples.
Next compose this reset with a generalized arbitrary-initial-stack orbit and
seek a route that changes `d` itself.

## Arbitrary initial stack orbit and reset composition — 2026-12-07

The counter-restoring orbit now accepts any positive initial stack-level list
of length `r`, rather than requiring the one-layer base. At counter `c`, `k`
updates cost `2k^2 + (12c+4r+24)k`, preserving generated phase histories and
the caller suffix. The theorem
`archiveActive_archivedCounter_towerStack_orbit_from_levels_lo_exact` audits
to `[propext, Quot.sound]`.

The reset `c -> d` composes with this orbit while holding `d` fixed. Starting
with `r` levels, its exact total cost is
`6c+6d+4r+26 + 2k^2+(12d+4r+28)k`; the endpoint has payload count `d` and the
initial levels with `k+1` new tower-three wrappers. Full reset and orbit
histories precede the arbitrary suffix. The composed theorem audits to
`[propext, Quot.sound]`. Fresh pinned Lean verification passed with no errors
or forbidden axioms.

Focused Rust checks exercise `(c,d,k)=(0,3,2),(2,0,1),(3,2,3)`, asserting
cost, final count, stack levels, and both caller markers. These are bounded
endpoint checks; Lean supplies the induction. Next seek a route that changes
the archived level `d` itself. This still does not establish arbitrary
register writes, program-label control, general instruction composition,
recursive-call semantics, or halting reflection.

## Explicit two-phase counter/stack state machine — 2026-12-07

The reset cycle is now exposed as a closed state grammar with two phases. An
A state stores a working counter `c`, fixed archived reset level `d`, and a
positive stack `levels` over `archiveSeed d (archiveFrame 2)`. A B state uses
the same data with the zero-tail seed produced from the A seed.

Every positive count decrements in exactly six selected-LO contractions,
within the current phase, with its history block retained. At the A zero
boundary, `archiveActive_zero_towerStack_archived_seed_reentry_lo_exact`
enters B at count `d` in `2r+11` contractions. At the B zero boundary,
`archiveActive_archivedCounter_towerStack_B_zero_boundary_lo_exact` returns to
A at count `d` and stack `3 :: levels` in `2r+15` contractions. The latter
boundary is generalized to every archived level, not just zero.

`ArchiveCounterStackState` packages these cases, and
`archiveCounterStackState_step_lo_exact` proves the state transition theorem.
`archiveCounterStackState_finite_run_lo_exact` composes any finite sequence
of such transitions and carries the complete generated history before an
arbitrary caller suffix. Audits are `[propext, Quot.sound]` for one step and
`[propext, Classical.choice, Quot.sound]` for finite runs. Fresh pinned B06
verification exited 0 with no errors or forbidden axioms.

Rust's focused phase replay exited 0 over 48 positive-decrement cases, eight
A-zero and eight B-zero boundary cases, and 32 complete cycles. It varied
`d=0..3`, initial `c=0..3`, and stack shapes `[3]` and `[1,2]`; exact endpoint
terms and both caller markers matched. This is bounded corroboration, while
Lean proves the parameterized steps and finite composition.

The closed grammar still holds `d` fixed and has only the prescribed
countdown, A-to-B zero dispatch, B-to-A reset, and stack push. It does not
provide arbitrary register writes, a changing program label, general
instruction composition, recursive-call semantics, or halting reflection.
Next seek a transition that changes `d` or chooses among branch destinations
within one state grammar.

## State-machine cycle closure — 2026-12-07

The explicit state-transition presentation now has a closed cycle theorem,
not only a one-step and finite-run theorem. `archiveCounterStackState_countdown`
proves that either phase drains its counter in exactly that many transition
macros. `archiveCounterStackState_cycle_endpoint` then shows that from A with
counter and archived level both `d`, exactly `2d+2` phase transitions return
to A at count `d` and push one `3` onto the positive stack. The saved level
and all older stack levels are unchanged.

`archiveCounterStackState_cycle_lo_exact` lifts the state endpoint through
`archiveCounterStackState_finite_run_lo_exact` to the concrete combinator
term. It preserves the complete reverse-chronological history before an
arbitrary caller suffix. Audits: countdown `[no axioms]`, cycle endpoint
`[propext, Quot.sound]`, exact LO cycle `[propext, Classical.choice,
Quot.sound]`. A fresh pinned `bash scripts/check-lean.sh B06ArchiveDispatch`
exited 0 with no `sorryAx`, `Lean.ofReduceBool`, or `trustCompiler`.

The focused offline Rust replay
`nix develop .#search -c cargo run --offline --release --locked --manifest-path
problems/wolfram-s-combinator/search/Cargo.toml --example b06_archive_dispatch
-- --archive-two-phase-state-only` exited 0. It checked 48 positive
decrements, eight each of the A-zero and B-zero boundaries, and 32 full cycles
for `d=0..3`, initial counts `0..3`, stack shapes `[3]` and `[1,2]`, and two
caller markers. This is bounded corroboration of the generic Lean result.

This closes the exact cycle of the explicit A/B state machine; it does not
change `d`, pop or inspect a stack level, select a new instruction label, or
establish a general program compiler or halting reflection. The next target
remains a real transition that changes the archived level or connects this
cycle to a distinct target branch in the same encoded grammar.

## Invocation entry into the common state grammar — 2026-12-07

The zero callback branch now has exact local costs:
`archiveInvoke_zero_callback_suffix_lo_exact` gives nine contractions through
the zero dispatch, and `archiveInvoke_zero_update_suffix_lo_exact` gives ten
through activation of the common continuation. This sharpens the earlier
path-only zero update theorem while preserving both callback records and an
arbitrary suffix.

Both checked invocation cases enter `ArchiveCounterStackState` with exact
costs. Selector zero enters A with `(counter, resetLevel, levels) =
(0,0,[3])` in 25 contractions: 10 for the update, 7 for seed-call exposure,
and 8 for normalization. Selector two enters A with `(2,2,[3])` in 49
contractions. `archiveInvoke_counterStack_entry_lo_exact` packages these
cases; `archiveInvoke_counterStack_finite_run_lo_exact` composes either entry
with any finite number of exact state transitions, adding the entry cost to
the state-run cost and retaining all generated history and caller suffix.
Audits are `[propext, Quot.sound]` for the zero callback/update and zero
entry, and `[propext, Classical.choice, Quot.sound]` for the combined entry
and finite-run theorems. Fresh pinned B06 verification passed without errors
or forbidden axioms.

The focused Rust readback
`--archive-counter-stack-entry-only` independently found the exact expected
active payload after 25 and 49 contractions, respectively, and retained both
caller markers. The experiment checks these two selected inputs only. The
branch chooses its initial reset level, but that level remains fixed during
the state-machine run; arbitrary register updates, general program-label
control, recursive-call semantics, and halting reflection remain open.

## Archived-level rigidity of the state grammar — 2026-12-07

`archiveCounterStackStateIterate_resetLevel` proves that every finite
transition run retains its starting reset level. In addition,
`archiveCounterStackStateTerm_resetLevel_injective` proves that for fixed
phase, working counter, and stack, the concrete active term uniquely
determines that level. The combined theorem
`archiveCounterStackState_run_no_reset_recode` rules out reaching another
reset-level encoding while keeping the decoded phase, counter, and stack.
Audits use `[propext, Classical.choice, Quot.sound]`; fresh B06 compilation
passed with no errors or forbidden axioms.

This is an exact limitation of the present state grammar, not a general
impossibility result for other S-combinator encodings. The next test is whether
the existing target-labelled stack-growth branch has any syntactic bridge into
this counter/stack grammar; if not, the two control routes remain separate.

## Stack-growth to counter-machine endpoint separation — 2026-12-07

`archiveMixedControl_stackGrowth_ne_counterStackState` proves that no
target-labelled stack-growth term equals a term in the explicit A/B
counter/stack grammar, even with an arbitrary common caller suffix. After
removing the outer active pair, the stack payload spine has arity two or
three, while every counter payload has arity four. The result is uniform in
the target label, stack levels, machine phase, working counter, reset level,
and stack. `archiveCounterStackState_run_not_stackGrowth` applies this to all
finite-run endpoints with their complete generated history. Audits are
`[propext, Quot.sound]`; fresh pinned B06 Lean verification passes with no
errors or forbidden axioms.

This rules out a direct join between the existing target-labelled stack
branch and this counter machine at their encoded endpoints. It does not rule
out a different normalization macro or another state grammar. Next seek a
formal bridge through a distinct active representation; if no candidate
survives, the direct-join route is precisely parked.

The bounded intermediate-state screen used the only matching active label
(target `1`, hence active index `2`) and stack `[3]`. It scanned 600 strict-LO
contractions against 64 counter-machine candidates: reset levels and counts
0–3, stack shapes `[3]` and `[1,2]`, and both A/B phases. No intermediate
candidate matched; the trace ended at 91,164 leaves below the 250,000-leaf
guard with its marker retained. This narrows the tested normalization route
but is not an unbounded no-return proof.

## Selector-qualified counter increment — 2026-12-07

`ArchiveCounterStackInput` packages both invocation branches in one state
grammar. The zero selector enters A `(counter=0, resetLevel=0, levels=[3])`
in 25 contractions. Every positive selector `c+1` enters A
`(counter=c, resetLevel=c+1, levels=[])` in five contractions. The generic
entry and arbitrary finite-run composition preserve the complete generated
history and caller suffix. `archiveCounterStackState_reset_cycle_endpoint`
shows that from A `(counter=c, resetLevel=d, levels=L)`, `c+d+2` macro
transitions return to A `(counter=d, resetLevel=d, levels=3::L)`. Therefore
positive selector `c+1` followed by its cycle gives a proved one-cycle
`c -> c+1` update and pushes the first stack layer. Its exact contraction
cost is retained as `5 + archiveCounterStackStateRunCost ...`; no closed
arithmetic simplification of that recursive cost is claimed here.

Fresh `bash scripts/check-lean.sh B06ArchiveDispatch` passed. New entry and
cycle-endpoint audits are `[propext, Quot.sound]`; finite-run and term-level
cycle audits are `[propext, Classical.choice, Quot.sound]`. The focused Rust
`--archive-counter-stack-entry-only` replay passed for zero and positive
selectors 1 through 4: the zero entry took 25 contractions, each positive
entry took 5, and both caller markers were retained. Existing Rust warnings
are an unused `n` and dead `frontier_side` in `symbolic.rs`.

This is controller-qualified initialization plus one selected update; the
saved reset level stays fixed during subsequent runs. It does not establish
arbitrary repeated increments, writable archived levels, general program
composition, recursive-call semantics, or halting reflection. Continue by
looking for a reusable selector/controller bridge or a stronger formal
obstruction, while keeping the fixed-level boundary explicit.

## Closed cost and full selector-to-increment replay — 2026-12-07

Added the cost decomposition theorem
`archiveCounterStackStateRunCost_add`, its six-contractions-per-unit
countdown corollary, and the closed reset-cycle cost
`archiveCounterStackState_reset_cycle_cost`. From A `(c,d,L)` with stack
length `r`, the `c+d+2` state macros cost exactly
`6c+6d+4r+26` strict-LO contractions. The corollary
`archiveInvoke_positive_counterStack_increment_closed_cost_lo_exact` states
the complete selector path with exact cost `12c+37`, ending at A
`(c+1,c+1,[3])`; its Lean history contains the full state-run trace, callback,
and arbitrary caller suffix.

Fresh pinned B06 verification passed. The cost decomposition, countdown,
reset-cycle cost, and closed selector theorem audit to `[propext, Quot.sound]`
except the term-level selector theorem, which also uses
`Classical.choice`; there are no forbidden axioms or errors. The Rust probe
now accepts `--archive-counter-stack-increment-only` (the previous
entry-only flag remains an alias) and follows positive selectors 1–4 through
the whole cycle. Endpoints and total costs matched: 37, 49, 61, and 73
contractions; each endpoint had the incremented count, stack `[3]`, and both
caller markers. The zero branch still entered in 25 steps. The existing two
Rust library warnings remain unrelated (`unused n`, dead `frontier_side`).

The closed formula makes this one-cycle controller result quantitatively
exact, but does not make the saved level writable. A further cycle leaves
that level and working count fixed while growing the stack. Continue testing
whether a term-level controller can initialize a new saved level from the
previous endpoint; if no representation bridge works, formalize that scope
boundary and seek a different encoding.

## Joint stack and reset-level decoding — 2026-12-07

The seed syntax now has a joint injectivity theorem:
`archiveTowerStack_archivedSeed_injective` proves that equality of
`archiveTowerStack levels (archiveSeed reset frame)` forces equality of both
the level list and reset level. The proof separates the empty-stack base
from a nonempty wrapper by leaf count, then decodes matching wrappers and
uses seed-level injectivity at the base. Consequently,
`archiveCounterStackStateTerm_stack_reset_injective` proves that, for fixed
phase and working count, one concrete active term uniquely determines its
stack and reset level, even when both are varied. The stronger theorem
`archiveCounterStackStateTerm_fields_injective` also decodes phase and working
counter, and `archiveCounterStackState_run_endpoint_decode` rules out any
alternative state parse at a finite-run endpoint while retaining the
initialized reset level.

As a concrete instance,
`archiveCounterStack_selector_increment_endpoint_ne_next_entry` proves that
the selector-1 endpoint A `(1,1,[3])` is not the next selector's entry A
`(1,2,[])`. All new declarations audit to `[propext, Classical.choice,
Quot.sound]`; fresh pinned B06 verification passed with no forbidden axioms
or errors.

This closes ambiguity within the explicit state grammar: the grown stack
cannot be reinterpreted as a changed archived level at a fixed phase/count.
It does not rule out a different intermediate LO representation or a longer
path outside this grammar. Continue looking for such a representation, using
the 600-step post-increment miss only as bounded guidance.

## Bounded post-increment relevel screen — 2026-12-07

To test whether the proved selector-1 increment can directly reinitialize the
machine at another saved level, the Rust probe verifies its exact 37-step
endpoint A `(1,1,[3])`, then searches for any valid machine-state candidate
with reset level 0, 2, 3, or 4; working count 0–4; either A/B phase; and stack
shape `[]`, `[3]`, or `[1,2]` (120 candidates). No candidate appeared in the
next 600 strict-LO contractions. The scan ended at 65,196 leaves, below its
250,000 guard, with the caller marker retained.

This is a bounded screen of one endpoint and a finite candidate set; it is
not a no-return theorem. A separate Lean theorem now proves full state-term
injectivity: equality of explicit endpoint terms forces equality of phase,
working count, stack, and reset level. Together with reset preservation, no
finite run of the A/B macro grammar can reach a differently decoded state.
This obstruction is limited to macro endpoints; the 600-step scan only samples
intermediate terms. Next search for a controller representation outside this
grammar that can initialize another saved level.

## Counter-encoded stack pop — 2026-12-07

## Source-level-parametric foreign-frame branch — 2026-12-08

The branch now separates source level from destination label. The new exact
count-one theorem `archiveActive_counter_one_foreignTowerStack_branch_atLevel_lo_exact`
starts at active `outerLevel+1`, decrements a unit payload at that source
level, and routes through a tower stack over `archiveFrame (target+1)`. Its
destination is active `target+1` with `tower (outerLevel+2)` prepended. The
selected path costs `21+4*r` for input stack length `r`; its complete generated
history and arbitrary caller suffix are preserved.

Induction over the positive payload count gives
`archiveActive_foreignTowerStack_branch_atLevel_lo_exact`, with cost
`6*k+21+4*r` for count `k+1`. The fresh pinned B06 check completed; both new
declarations audit to `[propext, Quot.sound]`, with no errors or forbidden
axioms.

The pinned offline Rust replay `--archive-counter-stack-branch-at-level-only`
passed 640 cases across counts 1..5, source levels 0..3, targets 0..3, and
eight positive tails. It checks exact endpoint, cost, and suffix retention;
maximum endpoint size was 3,976 leaves. This is exact finite corroboration of
the Lean schemas.

The result gives the branch a source-level-derived pushed symbol and an
independently selected target. It still drains the input count and does not
retain a working counter, return to counter mode, or establish a repeatable
programmable instruction set. The next research step is a structurally
motivated residual-state grammar connecting the new branch family back to a
counter state; larger blind horizon scans are not a substitute.

## Arbitrary-frame first-zero re-entry — 2026-12-08

Generalized `archiveActive_zeroTowerStack_tail_reentry_lo_exact` to
`archiveActive_zeroTowerStack_tail_reentry_atLevel_lo_exact`, allowing the
stored stack frame and source active frame to differ. This supports
`archiveActive_counter_one_towerStack_firstZero_atLevel_reentry_lo_exact` for
any source index and target-frame label, and
`archiveActive_counter_towerStack_firstZero_atLevel_reentry_lo_exact` for any
positive starting count. For a stack whose first zero layer is at index `j`,
the path restores the identical stack at the source active index after exactly
`6*k+20+2*j` contractions for input count `k+1`. All path history and an
arbitrary caller suffix are retained. Each new declaration audits to
`[propext, Quot.sound]` in the fresh pinned B06 check.

The focused pinned offline replay
`--archive-counter-stack-first-zero-at-level-only` passed 5,680 cases across
source indices 1..4, independent target labels 1..4, counts 1..5, and every
stack of length at most three over levels 0..4 containing zero. It checked the
same-stack endpoint, exact cost, and caller suffix; maximum endpoint size was
4,157 leaves.

Paired with the source-level-parametric positive branch, this establishes a
conditional stack operation in the selected strict-LO grammar: a positive
stack grows by a source-derived tower layer and routes to its archived target;
a zero-containing stack returns to the source index with its stack intact.
Both routes consume the positive counter payload. No reusable counter,
arbitrary repeated call, or complete controller follows yet. Next package the
two input cases under one explicit stack selector theorem, then test whether a
return can preserve separately writable program state.

## Exhaustive stack-shape selector — 2026-12-08

`archiveTowerStackBranchCases` classifies a finite stack as either all
positive or as `positivePrefix ++ (0 :: rest)`. The theorem
`archiveTowerStackBranchCases_complete` proves this split for every list.
`archiveActive_counter_towerStack_branch_selector_lo_exact` then packages the
two exact transitions into one disjunction. An all-positive stack dispatches
to its archived target and pushes `outerLevel+2`, costing
`6*k+21+4*r`. A first-zero stack re-enters the source index with the identical
stack, costing `6*k+20+2*j`, where `j` is the zero's index. Each transition
retains the full generated history and caller suffix. Fresh pinned Lean audit
reports `[propext, Quot.sound]` for both declarations, with no errors or
forbidden axioms.

The unified pinned offline Rust replay `--archive-counter-stack-selector-only`
used the same list classifier and passed 12,480 cases: 6,800 growth routes
and 5,680 first-zero routes across counts 1..5, source levels 0..3, target
parameters 0..3, and every stack shape of length at most three over levels
0..4. It checked endpoint, exact cost, and marker suffix; maximum endpoint
size was 5,139 leaves.

The bounded follow-on mode `--archive-counter-stack-selector-follow-on-only`
started from 112 exact first-zero re-entry endpoints. In all 112 traces the
first active state at the stored target label arrived after
`15+4*j+2*|rest|` further contractions, where `j` is the first-zero position
and `rest` is the stack suffix after it. The next 512 steps were screened
against the same-stack endpoint and 256 A/B counter candidates per target:
there were no hits, all traces reached the horizon, no leaf cap was reached,
and the marker suffix remained (maximum state size 51,487 leaves). This is
bounded evidence only.

Refining the probe showed that the first target-active payload is exactly
`B (archiveTowerStack rest frame)`, where `rest` follows the first zero and
`frame` contains the stored target. This held in all 112 cases at offset
`15+4*j+2*rest.length`. Extending the bounded grammar through B-iterate
depth 8 found 868 target-active states and 756 consecutive increments. Every
observed increment gap matched
`8*(depth+index)+10+2*rest.length`, where `index=target+1`. The tested
remainders were `[]`, `[1]`, and `[2]`; the search retained its 512-step cap,
250,000-leaf guard, and caller marker. This suggests a target-labelled
B-counter over the untouched remainder, but remains bounded Rust evidence.
A Lean transition and exact history list are still needed before treating it
as a reusable update.

Across all 756 observed consecutive target-active increments, the newly
generated prefix had `3*(depth+index)+4+rest.length` arguments, and each
previous history was an exact suffix of the next. The Rust replay asserts the
cost and history-length formulas. At index zero and an empty remainder, these
expressions reduce to the inherited B-depth recurrence `8*depth+10` and
`3*depth+4`; the positive-index stack result remains an unproved
generalization.

This is an exhaustive finite stack-shape selector over the two proved
selected-path macros. Both cases drain the encoded count; the selector does
not establish return to counter mode, reusable arbitrary calls, or program
composition. The next target is a counter-state return that also preserves the
archived target field.
The `archivePayload` countdown can use its positive count as a stack head and
its seed as the residual stack. New theorem
`archiveActive_zero_seed_tail_reentry_lo_exact` proves the generic nine-step
tail callback. Composing it with the exact countdown and archived-stack zero
boundary gives `archiveActive_counterStack_pop_lo_exact`: a head `head`, reset
level `reset`, and positive residual stack `levels` return to the active
residual stack in exactly
`6*head + 6*reset + 2*levels.length + 20` strict-LO contractions. The full
generated history and an arbitrary caller suffix are retained. Both new
theorems audit to `[propext, Quot.sound]` in the fresh B06 check.

The focused Rust replay checked 28 exact endpoints over reset levels 0..3,
heads 1..4 with empty tails, and three one-layer tails `[1]`, `[2]`, `[3]`
with head 3. It compared the parsed active payload by exact equality with the
residual stack, checked the closed cost and both retained suffix arguments,
and reached at most 4,697 leaves. Command and evidence are recorded in
`search/results/b06-counter-stack-pop-2026-12-07.txt`.

This is a pop macro, not a closed stack machine: no reusable transition yet
loads the next stack head into the active counter without restoring the popped
layer. The reset count is consumed, and this result supplies no general
program-label update or halting reflection. Next test exact pop-to-next-head
re-entry; if that fails, carry this pop as a useful but incomplete primitive
and pursue another controller representation.

The follow-up factorization theorem
`archiveCounterStackState_reset_cycle_pop_unroll_lo_exact` makes the limit
explicit. Every legal A-state reset cycle factors through the bare residual
stack: the pop costs `6*head + 6*reset + 2*r + 20`, then the archived-stack
unroll costs `2*r+6` and reloads the saved reset while pushing one `3` layer.
Their sum is the existing `6*head + 6*reset + 4*r + 26` cycle cost. Thus the
pop is a proved intermediate of the old reset-and-push cycle; it does not by
itself add a second instruction choice to strict LO.

Zero-layer extension proof
--------------------------

The target-1 first-zero formula is now proved. The helper
`archiveActive_zeroTowerStack_tail_reentry_lo_exact` formalizes the seven-step
zero-layer continuation: five contractions expose the zero iterator, then
two more use its S continuation to activate the original seed. The helper
accepts an arbitrary suffix, allowing it to compose after positive stack
peeling.

`archiveActive_counter_one_towerStack_firstZero_reentry_lo_exact` covers every
positive prefix before the first zero, every remaining stack after it, and
every caller suffix. For seed
`archiveTowerStack (positivePrefix ++ (0 :: rest)) (archiveFrame 2)`, the
count-one active term returns to that same stack in exactly
`20 + 2*positivePrefix.length` strict-LO contractions. Generated history and
caller suffix are preserved. The theorem audits to `[propext, Quot.sound]`;
fresh `bash scripts/check-lean.sh B06ArchiveDispatch` exited 0 with no errors
or forbidden axioms.

The focused Rust mode `--archive-counter-stack-first-zero-only` replayed all
156 stack lists over levels 0..4 of length at most three. It checked exact
same-stack endpoints and costs: `20+2j` when the first zero is at index `j`,
otherwise `18+2*length`. All 156 assertions passed, the two caller arguments
remained in place, and maximum endpoint size was 1,947 leaves. This is finite
corroboration; Lean proves the arbitrary-list result.

The earlier 56-case screen still has only bounded misses for the zero-layer
routes at targets 0, 2, and 3. Next trace those residuals for a distinct
active-state or controller representation; the 800-step miss is not a
no-return theorem.

Delayed other-target screen
---------------------------

The bounded follow-up `--archive-counter-stack-zero-target-delayed-only`
checked five zero-containing tails (`[0]`, `[1,0]`, `[3,0]`, `[0,3]`,
`[1,0,2]`) at targets 0, 2, and 3 against active stack candidates over
levels 0..4 with length at most three. It searched up to 2,000 contractions
and retained the 250,000-leaf guard. No parsed active stack endpoint appeared
in 15 cases. Fourteen reached the step cap; target 3 with `[0,3]` reached the
leaf guard at step 1,958 (250,008 leaves). Every branch retained the marker.
These are bounded misses, not no-return results; continue with alternate
intermediate-state grammars or a better-motivated controller hypothesis.

Indexed terminal-relay countdown
----------------------------------

The positive-index B-power history has a distinct terminal suffix. The Lean
lemma `archiveTerminalSeedCell_positive_expand_lo_exact` gives a four-step
expansion for an arbitrary seed. Composing it with the indexed positive
iterator and one B-iterator exposure proves
`archiveIndexedBPowerTerminalEntry_layer_lo_exact`: for active index `i`,
B-depth `d+1`, terminal level `k>0`, and any caller suffix, the term
`T_k current (T_(i+1) current)` reaches the `T_(k-1)` relay in exactly eight
strict-LO steps and emits the exact three terms in
`archiveIndexedBPowerTerminalEntry i (d+1) k`.

The countdown theorem
`archiveIndexedBPowerTerminalCountdown_lo_exact` composes terminal levels
`i,...,1` in `8*i` contractions and proves the candidate terminal block's
exact order. Both theorems audit to `[propext, Classical.choice, Quot.sound]`.
Fresh `bash scripts/check-lean.sh A01Selector B06ArchiveDispatch` passed with
no errors or forbidden axioms.

The pinned Rust command
`nix develop --offline .#search -c cargo run --release --locked --manifest-path
problems/wolfram-s-combinator/search/Cargo.toml --example b06_archive_dispatch
-- --archive-target-indexed-history-screen-only` still passes all 25 indexed
endpoint/history/cost/suffix cases. Its residual diagnostic checked 1,200
subterm candidates in the smallest 26-step transition. The only match for
the terminal-cell source was the next active endpoint at offset 41, not an
interior state. Thus the terminal countdown is an exact proved submacro for
the candidate history schema, but a contextual prelude connecting it to the
active transition remains open.

Evening residual refinement (2026-12-08)
----------------------------------------

The indexed-history screen was rerun in the resumed session: all 25 cases for
indices and depths 1..5 again matched the exact endpoint, candidate history,
step count, and suffix. A new subterm scan still found the terminal-cell
source only at the endpoint (offset 41) in the smallest transition.

The labeled local trace clarifies the contextual mismatch. At offset 23, the
terminal level-one triple is already present in the history suffix:
`generated = T_1 current relay`, `frame relay generated`, and
`frame indexed_seed relay`, with `relay = T_0 current indexed_seed`. It
persists at offsets 31 and 39. This is a candidate eight-step contextual
prelude plus the existing terminal countdown, not yet a Lean theorem. The
remaining ordinary residual must still be factored before asserting the full
`8*(d+i)+10` transition.

Positive-index transition proof (2026-12-08)
--------------------------------------------

The contextual prelude has now been proved. For every positive index `i`, it
emits terminal level `i` in eight contractions, leaves the `T_(i-1)` relay,
and composes with the terminal countdown for a complete `8*i` terminal
suffix. The indexed dispatcher, arbitrary-base indexed cell countdown, and
seven-step terminal seed return then emit all ordinary records and reach the
next active B-depth. The theorem
`archiveActive_positive_BPower_indexed_transition_lo_exact` proves the full
transition for every `n>=1`, with exact cost `8*(n+i)+10`, history block
length `3*n+3*i+4`, and preservation of arbitrary caller suffixes. Its B06
axiom audit is `[propext, Classical.choice, Quot.sound]` with no forbidden
axioms or errors.

The offline Rust indexed-history screen was rerun and passed all 25 cases for
indices and depths 1..5, matching endpoint, exact history terms, cost, and
suffix. The increment is now formally closed for this family. It still has no
proved decrement or return to counter mode, so this result is not a
controllable register or a machine update.

Positive stack-tail increment refinement (2026-12-08)
-----------------------------------------------------

The indexed transition now generalizes to a preserved nonempty tower-stack
tail. `archiveActive_positive_BPower_stack_transition_lo_exact` advances
`B^n (archiveFrame i)` to the next B-depth over
`archiveTowerStack levels (archiveFrame i)`, retaining `levels` and an
arbitrary caller suffix. Its exact cost is `8*n + 8*i + 10 + 2*levels.length`;
the emitted history length is `3*n + 3*i + 4 + levels.length`. The focused
B06 Lean check passed; the composed theorem audits to
`[propext, Classical.choice, Quot.sound]` with no forbidden axioms or errors.

The theorem still describes an increment phase over a fixed stack. It proves
no stack decrement or return to the payload counter phase. The selector and
counter routes must still be composed into a repeatable state update before
claiming controllability.

The target-active stack-selector replay exited 0 on 224 cases, finding 1,512
stack transitions and 224 target hits, with no leaf caps and no counter-bridge
hits. The observed cost gap was
`8*(depth+target+1)+10+2*active_rest.length`, and the history delta was
`3*depth+3*target+7+active_rest.length`. This is bounded corroboration of the
stack-tail recurrence; it also leaves the counter-mode boundary unresolved.

Finite stack-tail orbit and counter boundary (2026-12-09)
----------------------------------------------------------

`archiveActive_positive_BPower_stack_orbit_lo_exact` composes the one-depth
theorem for any finite number of rounds. From depth `m+1`, `r` rounds reach
depth `m+r+1` at exact cost
`4*r^2 + (8*m + 8*i + 14 + 2*levels.length)*r`, preserving the stack and
prepending each depth's full history block. Its audit is
`[propext, Classical.choice, Quot.sound]`.

The endpoint audit `archiveActive_positive_BPower_stack_ne_archivePayload`
proves that every positive-depth stack-tail B-power state differs from every
`archivePayload` counter state: payload spine arities are respectively two
and four. This rules out direct composition at those endpoints; it does not
rule out a multi-step conversion or another state encoding. The theorem
audits to `[propext, Quot.sound]`.

The offline 224-case target-active replay was rerun. It checked 1,512
consecutive B-stack transitions, with exact cost gap
`8*(depth+target+1)+10+2*active_rest.length` and history delta
`3*depth+3*target+7+active_rest.length`; all target hits, suffix markers, and
resource caps passed. It recorded zero counter-bridge hits through the
512-step horizon. Next search for an exact conversion/handoff macro; the
bounded misses are not a no-return proof.

First-zero handoff corridor refinement (2026-12-09)
---------------------------------------------------

Expanded the focused Rust trace to show offsets 1..41 and the complete
first-target state at offset 15 in the smallest first-zero case. The offline
`--archive-target-indexed-history-screen-only` replay exited 0 and retained
all 25 indexed-history assertions. From the raw re-entry state
`archiveActive 1 (archiveTowerStack [0] (archiveFrame 1))`, 15 strict-LO
steps reach the target-active depth-one B-power state; every redex address is
on the left spine. The run proceeds to depth two at offset 41, where the
existing exact indexed increment theorem applies at the endpoint pattern.

This identifies a concrete selector-to-growth handoff, but no Lean theorem
yet proves the 15-step segment or its history. Its hybrid history candidate
matches the subsequent depth-one-to-two increment, while the standalone
indexed-history schema first differs at entry eight. The next proof target is the exact smallest-case
handoff, then a generalization over the final positive stack tail. It still
does not establish a return to counter mode.

Contextual `[0,0]` first-zero handoff (2026-12-10)
-------------------------------------------------

The first-zero queue return now includes the smallest zero-valued post-zero
suffix. Let `x = tower 0 frame`. After the five-step queue prefix, the
residual continues through the five-step zero iterator on `frame (B x)`, two
S-continuation steps, and a frame activation. The exact queue-return theorem
`archiveActive_firstZero_zeroTail_queue_return_lo_exact` proves 17 steps and
prepends the explicit history block

```text
[B x, zeroCall, zeroBranch, seed, nextCell, branch, middle, other, queueTail]
```

with every term defined in the theorem and any caller suffix preserved.
`archiveActive_firstZero_zeroTail_stack_handoff_lo_exact` composes the
five-step prefix for an exact 22-step handoff. Both audit to
`[propext, Quot.sound]`.

`archiveActive_counter_one_zeroTail_to_BPower_two_lo_exact` composes the
existing count-one entry for stack `[0,0]` (20 steps), this handoff (22), and
one indexed B-depth increment (26). It reaches B-depth two in 68 steps with
entry, handoff, and growth history in LO order; its audit is
`[propext, Classical.choice, Quot.sound]`.

The focused offline Rust mode `--archive-two-zero-handoff-only` checks the
exact nine-entry history, the offset-five residual, total 68-step route, and
indexed growth block for the isolated case. It scans a bounded 512-step
continuation; this is corroboration, not a proof of arbitrary post-zero
suffixes. A second later zero, mixed positive/zero tails, and a return to
counter mode remain open.

Second post-zero zero trace (2026-12-10)
----------------------------------------

The single-case `--archive-three-zero-trace-only` replay reaches the same
target-active B state after 29 follow-on contractions for stack `[0,0,0]`.
The entry history and caller marker remain intact, and the handoff adds 12
records, matching the observed `6 + 3*2` count. The 512-step continuation
contains eight target-stack hits and seven consecutive B-depth transitions,
with no leaf cap and a maximum state of 32,830 leaves. These are bounded
trace facts. The exact 12-term history list and a generic nested-zero Lean
handoff theorem remain the next formalization target.
## Mixed zero/positive first-zero handoff — 2026-12-10

A focused Rust follow-on mode enumerates all mixed level lists of length at
most three over `{0,1,2}`. Across 22 cases it confirms the candidate handoff
offset `15 + 4*j + sum(rest_cost)`, with zero levels costing seven and
positive levels costing two after the first zero at position `j`. The first
target-active payload is `B` applied to the trailing positive suffix after
the last zero. The generated-history length is
`6 + 3*z + p + 2*j`, where `z` and `p` count zero and positive levels after
the first zero. All exact endpoint, offset, history-length, suffix, and marker
assertions passed. The probe then found 154 consecutive B-depth transitions
across the cases; no payload-counter bridge or same-stack return appeared in
the bounded 512-step horizon. See
`search/results/b06-mixed-zero-handoff-2026-12-10.txt` for the command and
limits. This narrows the next Lean task to a parameterized mixed callback
history; it is bounded evidence, not a proof or an impossibility result.

Formal zero-prefix/positive-suffix case (2026-12-10)
-----------------------------------------------------

The callback proof now composes over any finite zero prefix followed by any
positive level list. `archiveZeroPrefix_positiveStack_callback_lo_exact`
costs `7*n + 2*r + 1`; the queue return and handoff cost `10 + 7*n + 2*r`
and `15 + 7*n + 2*r`. Each theorem preserves the explicit generated history
and arbitrary caller suffix. The count-one composite
`archiveActive_counter_one_zeroPrefix_positiveStack_to_BPower_two_lo_exact`
reaches B-depth two in `61 + 8*target + 7*n + 4*r` contractions, with entry,
handoff, and indexed-growth history in LO order. Fresh
`bash scripts/check-lean.sh B06ArchiveDispatch` exited 0. The callback and
handoff theorems audit to `[propext, Quot.sound]`; the composite audits to
`[propext, Classical.choice, Quot.sound]`. The audit log has no errors or
forbidden axioms.

This unifies the all-zero suffix and all-positive suffix cases when the zero
layers form one prefix. Longer arbitrary interleavings (for example
`[0,1,0,1]`) are not covered by this Lean statement, even though the Rust
probe checks them through length three. Return from B-growth to counter mode
and reusable program control remain open.

Parameterized positive run followed by zero (2026-12-10)
---------------------------------------------------------

The `[0,1,0]` trace isolated an eight-step callback below the positive
wrapper. `archiveZeroContext_Bouter_frame_activate_lo_exact` proves this
callback for any outer term and caller suffix: the zero iterator is followed
by the two contractions of the outer B seed and frame activation. The theorem
retains its three generated records in order.

`archiveActive_firstZero_positiveZero_queue_return_lo_exact` now accepts any
finite all-positive list `levels` immediately above the zero. For
`r = levels.length`, queue return costs `17 + 2*r` and the first-zero handoff
costs `22 + 2*r`. The count-one composite
`archiveActive_counter_one_positiveZero_to_BPower_two_lo_exact` proves
B-depth two for full stack `[0] ++ levels ++ [0]` at cost
`68 + 8*target + 2*r`, with entry, callback/queue, and indexed-growth
histories preserved. Fresh `bash scripts/check-lean.sh B06ArchiveDispatch`
exited 0; callback, queue, and handoff audits are `[propext, Quot.sound]`, and
the composite audit is `[propext, Classical.choice, Quot.sound]`, with no
forbidden axioms. The focused Rust replay passed all 23 cases, including
`[0,1,2,0]`, with 161 indexed transitions, no caps, max 48,562 leaves, and
caller marker retained. Longer alternating segments remain unproved, as do
return from B-growth and reusable program control.

Arbitrary mixed callback and count-one composition (2026-12-10)
----------------------------------------------------------------

`archiveMixedStack_callback_lo_exact` now handles every finite list of zero
and positive tower levels. It preserves the recursive LO history and any
caller suffix; each positive wrapper costs two contractions, each zero layer
costs seven, and the terminal frame activation costs one. Its destination is
`B` applied to the suffix after the last zero (or the original list if there
is no zero). The positivity lemma for this destination allows the existing
indexed B-growth theorem to apply.

`archiveActive_firstZero_mixedStack_queue_return_lo_exact` and
`archiveActive_firstZero_mixedStack_handoff_lo_exact` compose this callback
with the nine-step queue return and five-step first-zero prefix. The new
`archiveActive_counter_one_mixedStack_to_BPower_two_lo_exact` further composes
the count-one entry and indexed growth: for an outer zero sentinel followed
by any finite mixed `levels`, the payload reaches B-depth two over the
positive suffix after the last zero. The exact cost is `60 + 8*target +
archiveMixedStackCallbackCost levels + 2*length(baseLevels)`, where
`baseLevels = archiveMixedStackCallbackBase levels levels`. Entry, callback,
queue, indexed-growth histories, and arbitrary caller suffix are retained.

Fresh pinned `bash scripts/check-lean.sh B06ArchiveDispatch` passed. The mixed
callback and first-zero handoff audit to `[propext, Quot.sound]`; the composed
count-one theorem audits to `[propext, Classical.choice, Quot.sound]`. No
errors or forbidden axioms appear. The focused Rust replay passed all 86
mixed lists of lengths 1–4 over `{0,1,2}`: 86 first-target hits, 688 B-stack
hits, 602 indexed transitions, no caps, maximum 55,749 leaves, and caller
markers retained. Rust coverage is bounded; the Lean callback/composition
quantify over arbitrary finite lists.

This closes the mixed callback-to-growth boundary, not a counter return. The
growth grammar still has no proved transition back to payload-counter mode;
no reusable two-way update, second writable register, or programmable
controller follows. Bounded absence of such a bridge remains non-evidence of
impossibility for arbitrary intermediate LO states. Cross-lane review and a
specific invariant question are registered at
`coordination/exchange/constructive.md` (C-R001/C-Q001); the peer checkpoint
reviewed is `agent/negative` at `0dbffdc`.

The stronger finite-run composition
`archiveActive_counter_one_mixedStack_BPower_run_lo_exact` starts at the same
count-one state and reaches depth `rounds + 2` over the returned positive
suffix after any additional `rounds : Nat`. Its cost is the initial
count-one-to-depth-two cost plus the existing quadratic indexed-orbit cost
`4*rounds^2 + (8 + 8*(target+1) + 14 + 2*baseLevels.length)*rounds`. It
preserves the full run history and caller suffix. The fresh pinned Lean B06
check passes; its audit is `[propext, Classical.choice, Quot.sound]`, with no
errors or forbidden axioms. This proves closure of the mixed entry into the
unbounded B-depth orbit schema, not an interactive controller or return path.

Cross-lane F3 boundary calculation (2026-12-10)
-----------------------------------------------

To answer negative-lane request N-Q001, evaluated the F3 operation table in
the shared `Foundation.lean` source at peer commit
`33484367f47d43c46f830dab4d100437b4120141`, whose blob matches this branch's
`Foundation.lean` (`d9ce91fa537f8fa5c2a702f65ed968d8ef0b4186`). The recurrence
for `tower n` has F3 state preperiod zero and period one. For the concrete
`i=1`, `m=0`, empty-stack increment pair
`archiveActive 1 (bIter 1 (archiveFrame 1))` to
`archiveActive 1 (bIter 2 (archiveFrame 1))`, the states are `3 -> 3`; both
are outside `f3Core={16,19,20}`. Exhausting representative tower labels and
all 23 possible abstract seed states also gives F3 image `{3}` for every
`archiveActive j (archivePayload k frameLevel seed)` state, for all counters,
frame labels, active indices, and seeds. The calculation ran read-only under
128 MiB virtual memory and a five-second CPU limit. This is exact finite-table
evidence, not a Lean theorem. It establishes that this F3 state map cannot
separate the chosen B-growth boundary from the entire payload-counter
endpoint grammar; it says nothing about an intermediate LO path or another
refined invariant. See the exchange reply to N-Q001 in
`coordination/exchange/constructive.md`.

Counter-branch to B-power handoff probe (2026-12-10)
----------------------------------------------------

To test whether the target-selected count-one branch can enter the B-power
increment family directly, added
`archiveCounterStack_branch_stack_ne_BPower`. For every source level, target,
depth, and finite stack tail, the branch endpoint payload is a nonempty
`archiveTowerStack` with `spineArgs` length 3, whereas every positive
`bIter` payload has spine length 2. The active-indexed endpoints therefore
differ by a simple exact arity invariant. The theorem passed the fresh pinned
B06 Lean check with audit `[propext, Quot.sound]` and no errors or forbidden
axioms.

The focused offline Rust mode
`--archive-counter-stack-bpower-handoff-only` began at the exact 21-step
branch endpoint for each of 16 `(source,target)` pairs in `{0,1,2,3}²`. It
then followed strict LO for up to 120 more contractions, checking same-target
active B-depths 1 through 5. It found no hits, reached no 200,000-leaf cap,
and retained the caller marker in every case; maximum observed term size was
14,147 leaves. The bounded miss is only guidance. The theorem excludes
direct endpoint composition, not a bridge through intermediate states or a
different shared state encoding. Existing Rust warnings in
`search/src/symbolic.rs` are unrelated.

## Uniform selector-increment re-entry obstruction — 2026-12-10

The one-cycle selector increment is now compared with the next selector entry
for every input. `archiveCounterStack_positive_increment_endpoint_ne_next_entry`
uses the exact state decoder to prove that the increment endpoint
`A(counter+1, reset=counter+1, levels=[3])` is not the next selector's
`A(counter+1, reset=counter+2, levels=[])` encoding.

The stronger
`archiveCounterStack_positive_increment_run_ne_next_entry_any_suffix` proves
that no finite run of the existing `ArchiveCounterStackState` macro grammar
can land on that next selector state, even with different history/suffix
lists on the two terms. All state cores have a four-argument active spine;
term equality forces the suffix lengths and then suffix contents to match.
The state grammar preserves its original reset level, while the next input
requires `counter+2`. The field-decoding lemma and finite-run obstruction
audit to `[propext, Classical.choice, Quot.sound]`. Fresh pinned Lean
verification passed without forbidden axioms or errors.

The offline pinned Rust probe
`--archive-counter-stack-increment-only` also passed its bounded cases:
selector values 1–4 reach counts 1–4 in 37, 49, 61, and 73 contractions,
respectively, with stack `[3]` and both suffix markers retained. This
corroborates the positive one-cycle update; it does not test all counter
values or intermediate re-entry. The Lean run theorem excludes re-entry only
inside the explicit A/B macro grammar, even allowing the histories to differ.
It does not rule out a native strict-LO bridge through configurations outside
that state grammar.

Thus the present grammar supports one exact selector-qualified increment,
but cannot consume the next selector as a repeated call without first
changing its saved-level representation. The open target is a concrete LO
bridge into a new entry grammar or a different state encoding; bounded misses
remain guidance rather than impossibility evidence.

### Bounded native re-entry scan for the next two selectors

Added Rust mode `--archive-counter-stack-repeat-entry-scan-only`. For positive
selector inputs 2 and 3, it verifies the exact five-step state entry and
one-cycle increment, then follows native strict LO for 600 further
contractions from the resulting active term. At each point it checks for the
exact next selector's active state (`counter+1`, `reset=counter+2`, empty
stack) with the caller marker still at the suffix boundary. Neither scan
found a hit or reached the 250,000-leaf guard; final sizes were 65,558 and
65,621 leaves, respectively, with the marker retained. The pinned offline
release run passed. This is a finite miss on two representatives, not a
no-return theorem and not evidence about other entry encodings. It complements
the existing selector-1 scan without changing its limits. The remaining
research target is a structurally specified intermediate grammar or a new
state encoding that can pass the saved level to a repeatable instruction.

### Same-history re-entry is impossible even outside the macro grammar

The new `tplLeaves_le_of_LOStep` and `tplLeaves_le_of_LOSteps` lemmas prove
that every finite native strict-LO path is nondecreasing in total S-leaf
count. At a root contraction the change is exactly the number of leaves in
the third argument minus one; contextual LO steps preserve that inequality.
For every counter, `archiveCounterStack_positive_increment_leaf_gap` proves
that the selector increment endpoint
`A(counter+1, reset=counter+1, levels=[3])` has 18 more leaves than the next
selector's initialized state
`A(counter+1, reset=counter+2, levels=[])`. Equal caller/history suffixes
contribute the same amount on both sides. Therefore
`archiveCounterStack_positive_increment_no_LO_reentry_same_suffix` rules out
every finite strict-LO bridge between those exact endpoints, even if it
passes through configurations outside `ArchiveCounterStackState`.

The suffix condition matters: this result does not cover re-entry that
changes or extends the history, including the next selector's own generated
entry record. It is not a general impossibility result for B06 control. The
proof is Lean-kernel checked in the pinned module; its declarations audit to
`[propext, Classical.choice, Quot.sound]`, with no forbidden axioms. No new
Rust run was needed for this structural endpoint theorem.

The same count distinguishes the raw next-selector call from a completed
increment state. With the same suffix, the call
`archiveInvoke (counter+2) (archiveFrame 2)` has `119 + 4*counter` fewer
leaves, so `archiveCounterStack_positive_increment_no_raw_invocation_same_suffix`
rules out every finite strict-LO path back to that exact invocation syntax.
However, the five-step positive-entry adapter appends a fresh callback record
of `95 + 6*counter` leaves. Its initialized active state is therefore
`77 + 6*counter` leaves larger than the preceding increment endpoint:
`archiveCounterStack_positive_increment_fresh_entry_leaf_gain`. Leaf
monotonicity is compatible with reaching this history-extended state and
cannot decide whether such a path exists. Both exact formulas are Lean
checked; they sharpen the obstruction boundary but do not establish a
reusable update.

### Indexed stack-push cycle: exact replay and branch handoff screen

The indexed cycle `archiveActive_positive_towerStack_two_phase_cycle_push_level_lo_exact`
was independently replayed with exact readback terms for push levels 2–4,
counter levels 0–2, and positive stack lists `[]`, `[1]`, and `[2,3]`. All 27
strict-LO traces matched the complete generated B/A history, the predicted
`12*c + 4*|levels| + 26` cost, and the caller suffix `[Var 97, Var 98]` in its
original final position. Generated history length was checked as
`11 + 2*|levels| + 6*c`; the largest endpoint had 5,230 leaves. The pinned
offline Rust replay is finite corroboration, not a proof beyond the Lean
theorem. Command:

```text
nix develop --offline .#search -c cargo run --offline --release --locked --manifest-path problems/wolfram-s-combinator/search/Cargo.toml --example b06_archive_dispatch -- --archive-indexed-tower-stack-push-cycle-only
```

To test a concrete route toward changing the selected instruction level, a
second probe began at the source-indexed positive branch endpoint and searched
for the exact input grammar of the indexed push cycle: same destination frame,
payload counter `0..2`, and the branch-pushed tower stack over the matching
`archiveSeed`. Across 16 combinations of source/target levels `0..1`, count
delays `0..1`, and tails `[]`/`[1]`, there were no hits within 600 additional
strict-LO contractions. No trace reached the existing 250,000-leaf guard;
maximum observed size was 92,287 leaves and both caller markers persisted.
This is a bounded miss for that specific re-entry grammar, not an unbounded
return obstruction or evidence against other encodings. The exact command and
candidate are recorded as C-R026/C-R027 in the constructive exchange. Next,
seek a source-checked shared state grammar with a genuine selector update, or
derive an invariant that classifies this history-bearing bridge; do not infer
impossibility from this horizon. Command:

```text
nix develop --offline .#search -c cargo run --offline --release --locked --manifest-path problems/wolfram-s-combinator/search/Cargo.toml --example b06_archive_dispatch -- --archive-branch-to-indexed-push-reentry-only
```

The direct branch endpoint cannot itself equal an indexed-push input. The
Lean theorem `archiveCounterStack_branch_stack_ne_indexedPushInput` proves
this for every source level, target level, counter and stack tail by a spine
arity mismatch: the branch stores its pushed stack directly at arity three,
whereas the cycle input wraps a stack over `archiveSeed` in `archivePayload`
at arity four. The fresh B06 module check passed; the theorem audits to
`[propext, Quot.sound]` without forbidden axioms. This only rules out an
immediate zero-step handoff. The nonempty LO bridge is still unresolved.

Cross-lane review at negative tip `02d1c1a` found no current B10 separator
for the closed B06 bridge candidate. The direct term embedding into B10's
symbolic rewrite relation is sound but non-discriminating because its G
acceptance theorem accepts every pure S term. A D02.5 transfer still needs
origin labels protected through each intermediate LO step. The negative
lane's N-R043 event recurrence is a source-event enumeration whose current
signature is not transition-closed; the witness `S (h Q)` versus
`S (h (Q S))` differs after `Q -> P` because only the latter leaves `P S`
saturated. This review does not yield a B06 invariant.

The strict-LO obstruction also tolerates distinct source and target suffixes:
`archiveCounterStack_positive_increment_no_LO_reentry_small_suffix_gain`
rules out the same active-state pair whenever the target suffix has at most
17 more leaves than the source suffix. The 18-leaf active-core decrease then
still forces total leaf decrease. The positive-entry callback adds
`95 + 6*counter` suffix leaves, so this theorem does not cover that
history-extended candidate. This is an exact size-budget criterion, not a
classification of paths when the suffix budget exceeds 17.

### Bounded scan for a fresh-history re-entry

The repeat-entry probe also checks the exact initialized target after the
next positive selector's five-step adapter, with its prescribed callback
history record as the first suffix item ahead of the retained prior history
and caller markers. Under the same 600-step horizon and 250,000-leaf guard,
selectors 2 and 3 produced no hit either for the next active core or for this
fresh-callback form. Both scans completed 600 contractions, retained the
marker, and ended at 65,558 and 65,621 leaves without hitting the cap. This
bounded miss tests the size-compatible target from
`archiveCounterStack_positive_increment_fresh_entry_leaf_gain`; it neither
proves impossibility nor excludes a later or differently encoded return.

## Exact first-redex profile of the pop-to-next-head pair — 2026-12-11

The initial strict-LO step of `archiveActive 2 payload` is now proved by
`archiveActive_two_first_LOStep`: it contracts the left `tower 2` application
with arguments `(S, tower 1, payload)`. The corresponding suffix theorem
`archiveActive_two_first_LOStep_suffix` proves this same contraction remains
the first LO step after any finite argument suffix is appended, preserving
that suffix verbatim.

For the source payload
`archiveTowerStack (nextHead :: tail) (archiveSeed reset (archiveFrame 2))`
and target payload
`archivePayload nextHead 2 (archiveTowerStack tail
  (archiveSeed reset (archiveFrame 2)))`, theorem
`archiveCounterStack_pop_first_redex_payload_gap` proves that the target's
third redex argument has exactly 22 more S leaves than the source's for all
natural reset/head values and every tail list. This is stronger than the
bounded all-one-tail formula: the gap follows from inserting the fixed
subtree `S (archiveFrame 2)` above the same residual tail.

The source-side argument itself has the general formula
`34 + 2*nextHead + 2*reset + sum_{level in tail}(5 + 2*level)`, proved by
`archiveTowerStack_leaves_sum` and
`archiveCounterStack_pop_source_redex_payload_leaves_general`. Thus the
bounded Rust expression `34 + 2*nextHead + 2*reset + 7*tail.length` is its
all-one-tail specialization, while the exact +22 comparison holds for
arbitrary tail contents.

Fresh `bash scripts/check-lean.sh B06ArchiveDispatch` passed. All four new
theorems audit to `[propext, Quot.sound]`; the module log reports no errors or
forbidden axioms. This is a local first-step theorem only. The observed exact
address `L^(16 + 3*reset + tail.length)` remains bounded Rust evidence, and
neither the local +22 gap nor the address pattern excludes a later return.

## Exact generated-history address — 2026-12-11

The address formula is now proved for the pop-macro family rather than only
sampled on the 12-case Rust grid. `archiveCounterStackPopHistory` names the
history list assembled by the exact pop proof, and
`archiveActive_counterStack_pop_lo_exact_named_history` proves that this list
is exactly the generated endpoint history. Its length is
`9 + 3*head + 3*resetLevel + levels.length` for every stack list. The generic
`archiveActive_two_first_LOStep_left_depth` places the fixed first active
redex one level below the active core plus one level per appended argument.
Together they show that when `head=1`, the post-pop levels are
`nextHead :: tail`, and there are two caller arguments, the first LO redex is
at `L^(16 + 3*resetLevel + tail.length)` for arbitrary natural tail entries.
The separate theorem `archiveActive_two_first_LOStep_suffix` establishes that
the located redex is the legal strict-LO step; the depth predicate itself
records position only.

Fresh pinned `bash scripts/check-lean.sh B06ArchiveDispatch` passed. The two
length helpers audit to `[propext]`; the named endpoint and depth results
audit to `[propext, Quot.sound]`. No forbidden axioms or compile errors were
reported. This upgrades C-R032's bounded address observation to this exact
family, but it says nothing about reachability after the first step.

## Same-suffix next-head recoding is unreachable — 2026-12-11

The exact candidate tested by the earlier 600-step scan is now ruled out for
all parameters, without a horizon bound. For any `head`, `resetLevel`, tail
list, and caller suffix, there is no strict-LO path from the bare exposed
stack `archiveActive 2 (archiveTowerStack (head :: tail) seed)` to the
same-suffix reformatting `archiveActive 2 (archivePayload head 2
(archiveTowerStack tail seed))`, where `seed = archiveSeed resetLevel
(archiveFrame 2)`.

The target is exactly 44 leaves larger than the source. The first two source
steps are forced: `archiveActive_two_first_two_LOSteps` gives them, and
`loStep_functional` proves they are the only possible LO successors. The
first successor has one fewer left-spine argument than the target, excluding
a one-step hit. After two steps the exact leaf gain is
`2 * tplLeaves (archiveTowerStack (head :: tail) seed) + 9`. The source
payload has at least 34 leaves, so this gain is at least 77. Since every later
LO contraction is leaf-nondecreasing, no continuation can reach a target only
44 leaves above the source.

Fresh pinned B06 Lean check passed. `noRedex_elim_LOStep`, `loStep_functional`,
and `loSteps_inv_first` have no axioms; the obstruction audits to `[propext,
Classical.choice, Quot.sound]`. No forbidden axioms or errors were reported.
The existing Rust next-head probe, with unchanged 600-step and 250,000-leaf
caps, passed 12 cases with new assertions for the exact two-step gain and
overshoot. This is a same-history, same-active-index obstruction only. It
does not cover a target carrying additional callback history or another
state encoding, so a programmable B06 update remains open.

## Callback-prefixed positive-entry target — 2026-12-11

The previous leaf-count obstruction did not cover the next selector's fresh
callback record: that entry target is `77 + 6*counter` leaves larger than the
completed positive increment. The source's first two strict-LO contractions
now close this exact case. `archiveCounterStack_positive_increment_no_fresh_entry_reentry`
proves for every `counter` and every caller suffix that the completed
increment cannot reach the next positive input state with its prescribed
callback prepended. The forced first successor has a different left-spine
arity from the target. By the second forced step, the source has gained
`2*|payload|+9 = 151 + 8*counter` leaves, strictly more than the target's
`77 + 6*counter` gap. Strict-LO successor uniqueness fixes both steps and
leaf count cannot decrease afterward.

Fresh pinned `bash scripts/check-lean.sh B06ArchiveDispatch` passed. The
obstruction audits to `[propext, Classical.choice, Quot.sound]`; generic LO
uniqueness and path decomposition helpers have no axioms. No forbidden axioms
or compile errors were reported.

The existing Rust `--archive-counter-stack-repeat-entry-scan-only` probe was
extended without changing its two selectors, 600-step horizon, or
250,000-leaf guard. For both selectors 2 and 3, exact assertions verified the
callback target's `77 + 6*counter` size gap, the first successor's arity
mismatch, and the exact two-step leaf gain and overshoot. The bounded scans
still found no active-core or callback target within 600 steps; no leaf cap
was hit, markers were retained, and final sizes were 65,558 and 65,621
leaves. Command:

```text
nix develop --offline .#search -c cargo run --offline --release --locked --manifest-path problems/wolfram-s-combinator/search/Cargo.toml --example b06_archive_dispatch -- --archive-counter-stack-repeat-entry-scan-only
```

The all-counter/all-suffix path obstruction comes from Lean; the Rust run is
finite corroboration. This excludes the exact callback-prefixed re-entry
grammar only. Other callback records, active indexes, intermediate encodings,
or a genuinely programmable state remain open.

## Budget for re-encoded histories — 2026-12-11

The exact callback obstruction extends to arbitrary history contents and
lengths under a size budget.
`archiveCounterStack_positive_increment_no_bounded_reencoded_history_reentry`
states that for every counter, source suffix and target suffix, no strict-LO
path reaches the next positive selector state with its callback prepended
when the target suffix adds at most `73 + 2*counter` leaves. There is no
restriction on suffix length, contents, or whether entries contain variables.

With the original suffix retained, the callback-prefixed target is
`77 + 6*counter` leaves above the completed increment. The budget therefore
places any candidate target at most `150 + 8*counter` leaves above the source.
The first two forced source contractions add exactly `151 + 8*counter`.
For zero steps, the third source and target spine arguments have respectively
`71 + 4*counter` and `62 + 4*counter` leaves. After one step, the first
source spine argument is the full source payload while the target's first
argument is `S`; their leaf counts differ. These positional checks rule out
zero- and one-step hits even if the spine arities coincide. Deterministic LO
path decomposition and leaf monotonicity rule out every longer path.

Fresh pinned `bash scripts/check-lean.sh B06ArchiveDispatch` passed. The
theorem audits to `[propext, Classical.choice, Quot.sound]`; no forbidden
axioms or compile errors were reported. This is a general parameterized proof,
not a finite scan. It leaves history growth above the budget, alternate
active indexes, and alternate state grammars open. No separate Rust test was
needed for this strengthened size-budget theorem; the existing repeat-entry
Rust probe separately corroborates the exact callback case for selectors 2
and 3 under its unchanged bounds.

## Direct-state finite selector adapter — 2026-12-11

The finite binary selector from the combinator-duality handoff composes with B06 when each encoded leaf is itself a B06 state term. Define the left node by `S X Y S` and the right node by `(S S) X Y S`, using checkpoint-04 native selector reductions. The left node contracts once to `X [S, Y S, H]`; the right contracts twice to `Y [S, (X Y) S, H]`. If the selected child is `archiveCounterStackStateTerm state []`, these residual arguments are ordinary B06 suffix entries, and `archiveCounterStackState_step_lo_exact` immediately gives the next prescribed state transition. The new Lean lemmas cover arbitrary `X`, `Y`, and caller suffix, and both state-transition compositions require a positive B06 head.

Fresh pinned B06 module check passed; macro and composition audits are `[propext, Quot.sound]`. This proves a finite pre-encoded choice can feed directly into the existing state grammar, unlike the tagged checkpoint-04 leaf wrapper. It does not provide dynamic branch selection or a loop: flags and selected B06 states are encoded in the initial tree, which shrinks. The checkpoint-05 supplied-bit dispatcher still needs its own endpoint adapter proof.

## Shared bit-dispatcher zero branch — 2026-12-11

For `G(z)=S S C z`, where `B=S S`, `C=S B`, and supplied zero `z=S`, put `D=C S`. The shared dispatcher has a strict-LO three-step prefix for arbitrary continuations `x`,`y` and suffix `H`:

```text
G(S) x y H -> S S D x y H
            -> S x (D x) y H
            -> x y ((D x) y) H
```

The exact Lean theorem is `archiveCounterStackBitDispatcher_zero_lo_exact`, whose endpoint suffix list is `[y, (D x) y] ++ H`. If `x` is a positive B06 state term, `archiveCounterStackState_step_lo_exact` accepts this generated list as its arbitrary suffix. The composition theorem `archiveCounterStackBitDispatcher_zero_then_state_step` therefore gives the state transition after exactly three dispatcher steps, preserving the selector records and old suffix.

Fresh pinned B06 check passed; both zero-branch declarations audit to `[propext, Quot.sound]`. The focused offline Rust zero-mode replayed one concrete phase-A positive-count state, checked exact dispatch redex addresses, then matched the 6-step B06 transition endpoint and history with its caller marker retained. This verifies one concrete instance only. At that checkpoint the supplied bit was not generated by the state, and the complementary branch remained to formalize.

The supplied-one branch is now formalized as well. With `D=C B`, `V=(x (B x)) y`, and `W=(x (D x)) y`, its nine-step endpoint is `y [V, (x y) V, W, H]`. If `y` is a B06 state, the ordinary state transition consumes those three generated entries plus the caller suffix. `archiveCounterStackBitDispatcher_one_lo_exact` and `archiveCounterStackBitDispatcher_one_then_state_step` audit to `[propext, Quot.sound]`.

The focused offline Rust mode `--archive-counter-stack-bit-dispatcher-one-only` passed the concrete phase-A positive-count case: all nine dispatcher redex addresses, six B06 contractions, exact endpoint/history, and caller marker retention. Together the zero and one theorems prove both finite supplied-bit branches enter the B06 transition grammar. Neither theorem synthesizes the bit from the current state or gives a loop/re-entry, so the control objective remains open.

## Whole-state literal-bit obstruction — 2026-12-11

`archiveCounterStackStateTerm_at_least_twenty_leaves` proves every B06 active state, with arbitrary suffix, has at least 20 leaves. The fixed active prefix alone contains `tower 2` and `tower 3`, contributing nine and eleven leaves; payloads and suffixes add nonnegative weight. Since `tplLeaves_le_of_LOSteps` proves leaf count never decreases, `archiveCounterStackStateTerm_cannot_reduce_to_dispatcher_bit` rules out reducing the entire active state to literal `S` or `B=S S` for use as the checkpoint-05 dispatcher bit. Both declarations audit to `[propext, Quot.sound]`.

This excludes only the whole-state-to-literal-bit strategy. A context may inspect or extract a smaller state tag, and an alternate representation may supply a bit without reducing the entire state. The theorem narrows the missing runtime-bit bridge; it does not prove that no controller can generate one.

## Marker-preserving phase-return candidate — 2026-12-11

For the N-Q007 cross-review, instantiate the exact state step at `⟨.phaseB,0,1,[]⟩` with caller suffix `[hole 0,hole 1]`. In 15 strict-LO steps it reaches phase-A state `⟨.phaseA,1,1,[3]⟩`, with `archiveArchivedCounterTowerStackBZeroBoundaryHistory 1 []` before the unchanged marker suffix. The proof decomposes into 7 steps for zero-payload unfolding, one continuation push, one frame activation, and six archived-stack unroll steps. Each component carries the complete suffix through its LO lifts; generated history entries are closed S terms. Thus the marker word of each intermediate is `01`, and every contraction projects to the identity (the reflexive case) of D02.5's left-copy closure.

This is a valid inert-origin discipline for one B06 phase return, but it is vacuous as a separator: both endpoints and every intermediate have the same marker word. It does not concern the selector-increment re-entry target or obstruct other return paths. The marker projection argument is a source-level reading of the existing Lean-checked suffix-preserving path, not a new Lean projection theorem.

## State-selected stack branch replay — 2026-12-11

The `archiveActive_counter_towerStack_branch_selector_lo_exact` theorem is a genuine one-step data-dependent update at the current macro boundary. Its input stores `levels` in the active tower-stack term. If every level is positive, the exact LO path routes from active index `outerLevel+1` to archived index `target+1` and prepends tower level `outerLevel+2`. If there is a first zero after a positive prefix, it returns to active index `outerLevel+1` with the original stack. The two alternatives retain exact history and any caller suffix. This is a state-selected branch and source-dependent stack update; it does not provide a repeated transition because the first-zero endpoint has a bare `archiveTowerStack` payload, whereas the selector's counter input uses `archivePayload`.

In the resumed session, `--archive-counter-stack-selector-only` passed its existing 12,480 cases: 6,800 all-positive growth routes and 5,680 first-zero routes, counts 1–5, outer levels and targets 0–3, maximum 5,139 leaves, and the marker retained. `--archive-two-phase-state-only` also passed: 48 positive decrements, eight boundaries for each phase, 32 cycles, and two markers retained. No case range or leaf limit changed. Fresh pinned `bash scripts/check-lean.sh B06ArchiveDispatch` passed; the log confirms the indexed B-power recurrence and branch-selector theorem audits, with no forbidden axioms or compile errors.

This meets the campaign's test of a controllable state update beyond pure growth at the single-macro level. The stronger reusable-instruction question remains open: establish a suffix-preserving bridge from a bare-stack branch endpoint to a fresh counter grammar, or prove a scoped obstruction for that specific endpoint. Neither this finite selector nor the fixed-cycle controller establishes a general programmable machine.

The exact zero-step boundary for that bridge is now formalized by `archiveActive_towerStack_ne_payloadCounter`. For every active index, frame label, level list (including zeros), and candidate payload-counter parameters, a bare stack over an archived frame is not already a counter state: its payload spine arity is two or three, versus four for `archivePayload`. Fresh B06 Lean verification passed; the audit is `[propext, Quot.sound]`. This applies to both selector endpoints, but excludes only direct equality, not a path through intermediate terms or a history-changing re-encoding.

The forced-prefix theorem `archiveActive_towerStack_short_counter_suffix_lengths` sharpens the same-suffix case. From a nonempty stack at active index 2, the first two strict-LO contractions are fixed. Comparing terminal left-spine arities shows that a one-step hit on any payload counter at index 2 requires its suffix to be one entry shorter than the source suffix; a two-step hit requires it to be one entry longer. Thus same-suffix re-entry is impossible in zero, one, or two contractions, using this lemma and the preceding zero-step separation. `loStepsExact_functional` audits to `[propext]`; the suffix-length theorem to `[propext, Quot.sound]`. Fresh pinned B06 Lean verification passed without forbidden axiom hits or compile errors. This leaves all paths of length at least three and history-changing targets open.

## Arbitrary-suffix one/two-step re-entry obstruction — 2026-12-11

`archiveActive_towerStack_no_counter_reentry_one_two` removes the suffix-length restrictions for one- and two-step paths. From any nonempty bare tower stack over an archived frame at active index 2, no exact path of length one or two reaches an `archivePayload` counter state at that index, for arbitrary and independently chosen source and target suffixes.

The argument compares the candidate path with the forced one/two-step LO prefix, using uniqueness of exact-length LO endpoints. At one step, the first spine argument of the forced residual is the entire stack payload; the target begins with `S`. Leaf monotonicity of the tower-stack constructor gives the payload at least the archived frame's leaf count, which is greater than that of `S`. At two steps, the first three spine arguments expose the stack decomposition. A zero head would require `B=S`; a positive head would require the remaining stack to equal the payload counter, contradicting the stack/payload spine arities (two or three versus four).

Fresh pinned `bash scripts/check-lean.sh B06ArchiveDispatch` passed; audit `[propext, Quot.sound]`, no forbidden axioms or compile errors. No Rust replay was needed for this exact forced-prefix argument. Along with `archiveActive_towerStack_ne_payloadCounter`, this excludes 0/1/2 steps for this specific source and target grammar. Paths of at least three contractions, other active indexes, and alternate state grammars remain open.

## Three-step arbitrary-suffix re-entry obstruction — 2026-12-11

`archiveActive_towerStack_three_forced_LOStep` gives the exact next reduction after the first two forced contractions for an active-index-2 bare stack. If the first stack level is zero, the third step contracts `S B B tailStack`, giving a reduct whose first two spine arguments are `[S, tailStack]`. If it is positive, the third step contracts `S S (tower n) tailStack`, giving first arguments `[tailStack, tower n tailStack]`.

`archiveActive_towerStack_no_counter_reentry_three` compares these prefixes with every `archivePayload` counter target's fixed `[S, tower 1]` prefix. Every `tailStack = archiveTowerStack tail (archiveFrame frameLabel)` contains at least the 13 leaves of its archived frame; `S` has one leaf and `tower 1` has seven. Exact-path functionality then rules out any independently chosen target suffix. The theorem is uniformly quantified over the frame label, counter, frame level, seed, stack and both suffixes.

Fresh pinned `bash scripts/check-lean.sh B06ArchiveDispatch` passed; the theorem audit is `[propext, Quot.sound]`, with no forbidden axioms or compile errors. No Rust replay was needed. Combining the zero-step spine-arity theorem with C-R048 and this result excludes lengths zero through three for the specified active-index-2 stack-to-counter grammar; lengths four and above, other active indexes and alternate encodings remain open.


## Four-step arbitrary-suffix re-entry obstruction — 2026-12-11

The fourth forced residual yields a uniform exact-length obstruction. The no-four theorem proves that no nonempty active-index-2 tower stack over an archived frame reaches any payload-counter state at that index in exactly four strict-LO contractions, for arbitrary independent source and target suffixes.

For a zero outer head, the fourth residual starts with B tailStack, not S. A positive outer head with empty tail exposes the archived frame, which has at least 13 leaves. A zero tail head starts with B. For a positive tail head, matching four spine arguments forces restStack = targetPayload and tower 3 payload = tower 3 targetPayload; strict leaf growth contradicts this.

Fresh pinned B06 check passed. Axioms: forced fourth step [propext, Quot.sound], stack spine form [propext], no-four theorem [propext, Classical.choice, Quot.sound]. No forbidden axioms or compile errors were reported. No Rust replay was needed. Along with previous exact obstructions, this covers lengths zero through four only; length five or more, other active indexes, and alternate state grammars remain open.


## Fifth forced stack contraction — 2026-12-11

The exact fifth LO transition is now proved by archiveActive_towerStack_fifth_forced_LOStep, uniformly in frame label, stack levels, and arbitrary caller suffix. It distinguishes four redex shapes: a zero outer head contracts the residual S node; a positive outer head with empty tail contracts the archived frame; a zero tail contracts the A-frame redex; and a positive tail contracts inside the leading B wrapper.

The new declaration audits to [propext, Quot.sound] in a fresh pinned B06 check, with no forbidden axioms or errors. In the first-zero outer case its endpoint begins with spine arguments [S, tailStack]. The target counter begins [S, tower 1]; leaf counts 13 versus 7 exclude equality at exact length five for all suffixes. This last exclusion is a source-level consequence of the checked endpoint theorem, not a separate Lean declaration. Paths longer than five remain open.


## General exact five-step stack-to-counter obstruction — 2026-12-12

The theorem archiveActive_towerStack_no_counter_reentry_five extends the arbitrary-suffix no-reentry result to every nonempty stack at active index 2. No exact five-step strict-LO path reaches any archivePayload counter target at that index, regardless of independent source and target suffix contents or lengths.

The proof uses the fifth forced residual. For a zero outer head, the endpoint has first spine arguments [S, tailStack]. For positive heads with nonempty tails, it exposes either the remaining archived stack or a term beginning with that stack. For a positive head with empty tail, frame label zero mismatches immediately. At frame label 2, the first two coordinates can align, but the next equality would identify tower 3 payload, whose spine length is three, with archivePayload, whose spine length is four. Other frame labels already differ at the second coordinate.

Fresh pinned bash scripts/check-lean.sh B06ArchiveDispatch passed. The dedicated first-zero theorem and general no-five theorem audit to [propext, Quot.sound], with no forbidden axioms or compile errors. This extends the exact-length exclusion from 0–4 to 0–5 only. Paths of six or more contractions, other active indexes, and other state grammars remain open.


## First-zero bounded Rust corroboration — 2026-12-12

The existing pinned offline mode
nix develop --offline .#search -c cargo run --offline --release --locked --manifest-path problems/wolfram-s-combinator/search/Cargo.toml --example b06_archive_dispatch -- --archive-counter-stack-first-zero-counts-only
passed 355 cases across positive counts 1–5 and bounded zero-containing stacks (levels 0–4, length at most three). It asserted exact branch costs, complete stack preservation, and retained caller markers; maximum size was 3,421 leaves. This ends at the first-zero branch boundary and is only computational corroboration. It does not scan later re-entry or prove the arbitrary-suffix five-step theorem. No bounds changed.


## First-zero six-step stack-to-counter obstruction — 2026-12-12

The theorem archiveActive_towerStack_firstZero_no_counter_reentry_six extends the first-zero result to exact length six. Uniformly for every archived frame, zero-headed stack tail, payload-counter parameters, seed, and independent source/target suffixes, no exact six-step strict-LO path reaches the counter grammar.

The sixth forced reduct begins with tower 3 applied to the source stack payload, while every counter target begins with S. Leaf monotonicity gives a strict size difference. The forced-step lemma and obstruction both audit to [propext, Quot.sound] in fresh pinned B06 verification, with no forbidden axioms or errors. Combined with the exact zero-through-five results, the first-zero outer branch is excluded through length six only; length seven or more and positive outer branches remain open.


## First-zero seven-step stack-to-counter obstruction — 2026-12-12

The theorem archiveActive_towerStack_firstZero_no_counter_reentry_seven excludes exact seven-step strict-LO re-entry for every zero-headed stack 0 :: tail, archived frame, payload-counter target, seed, and arbitrary independent source/target suffixes. The seventh forced residual begins with spine prefix [S, tower 2], while every counter begins [S, tower 1]. The forced-step lemma and obstruction audit to [propext, Quot.sound]; a fresh pinned B06 check reported no errors or forbidden axioms. First-zero outer stacks are excluded at exact lengths 0–7 only.

## Bounded zero-stack sentinel replay — 2026-12-12

The existing offline mode --archive-zero-stack-sentinel-only completed 15 traces: active indices 1–3 crossed with five stacks [0], [1,0], [0,1], [2,0], and [0,2]. Each trace scanned 2,048 steps against payload counters 0–3, frame/seed levels 0–3, and counter indices 1–4. It found no target, retained its marker, stayed below the 500,000-leaf guard (maximum 244,334), and remained reducible at the horizon. This bounded miss is corroboration for only the enumerated cases, not an unbounded or arbitrary-target obstruction.

## Cross-lane review of N-R059 and N-R084 — 2026-12-12

At negative branch SHA 37cf20f8546af565e27082bca5c1df37684537c3, N-R059 gives a total tree-automaton map but the C-R039 source and target both map to the empty state, so it supplies no endpoint separator or path exclusion. N-R084 correctly identifies the missing D02.5 map on the closed active B06 core; passive caller holes yield only a reflexive projection. Neither result transfers to the present exact LO grammar.


## Positive two-level active-stack re-entry and length-35 exclusion — 2026-12-14

`B06ExactTenFollowup.lean` now proves
`positiveTwoLevel_threeLayer_active_reentry_lo_exact`: for all predecessor
and tail levels and arbitrary caller suffix, a positive two-level stack over
`archiveFrame 2` returns in exactly 27 strict-LO contractions to another
`archiveActive 2` state. The payload grows from
`[predecessor+1, tailLevel+1]` to
`[3,3,3,predecessor+1,tailLevel+1]`. The target suffix is the two
stack-application history records, the payload/iterator records, eight
branch records, and the untouched original suffix in that order.

The proof composes the exact positive-frame 18-step path, two two-step
positive-iterator paths, the existing four-step positive-stack peel, and one
frame activation. The fresh targeted Lean audit reports
`[propext, Classical.choice, Quot.sound]` and no forbidden axioms or errors.
The focused release Rust probe
`--archive-positive-twolevel-stack-reentry-27-only` compared complete terms
for 9 parameter pairs (`predecessor,tailLevel=0..2`), retained both caller
markers throughout, and reached at most 1,539 leaves. This replay is bounded
corroboration; the Lean theorem supplies the universal quantifiers. Exact
output is archived in
`search/results/b06-positive-twolevel-stack-reentry27-2026-12-14.txt`.

`positiveTwoLevel_thirtyFive_no_counter_reentry` then composes this 27-step
prefix with a prefix-cancellation theorem. Any hypothetical 35-step hit on
an active `archivePayload` counter would leave an exact 8-step path from the
five-level positive stack; the existing arbitrary-suffix eight-step theorem
excludes that target. This is an exact-length-35 exclusion only. It neither
establishes the endpoint at step 35 nor excludes other lengths.

The checkpoint-04 selector and checkpoint-05 supplied-bit dispatcher also
have existing direct B06 adapters:
`archiveCounterStackSelectorLeftNode_then_state_step`,
`archiveCounterStackSelectorRightNode_then_state_step`, and the zero/one
`archiveCounterStackBitDispatcher_*_then_state_step` theorems. Their distinct
history lists are each passed as ordinary suffix arguments to one subsequent
B06 state step when a branch continuation is itself a B06 state term. This
corrects an earlier cross-review that overlooked these theorems. The adapter
is a one-node supplied-choice composition: it does not turn the recursive
tagged leaf `E(leaf(p))` into a B06 state, or compute a next dispatcher bit
from the current B06 state. A reusable runtime-controlled loop and general
machine simulation remain open.

## Iterated positive two-level re-entry — 2026-12-14

`B06ExactTenFollowup.lean` now contains
`positiveTwoLevel_iterated_active_reentry_lo_exact`. It first uses the exact
27-step return from a two-level positive stack over `archiveFrame 2`, then
composes the general positive tower-stack growth theorem for any finite
number `rounds` of additional macros. The exact total is
`rounds^2 + 12*rounds + 27`. At the endpoint the active stack has `rounds+3`
leading level-3 wrappers followed by the original predecessor and tail
levels. The suffix consists of all records from the initial 27-step path,
then the per-round tower-stack application records in reverse chronological
round order, then the original caller suffix.

The fresh targeted Lean audit reports
`[propext, Classical.choice, Quot.sound]`, with no forbidden axioms or
errors. The release Rust mode
`--archive-positive-twolevel-iterated-reentry-only` checked complete terms
for nine predecessor/tail pairs (`0..2`) at rounds `0..3`; observed total
steps were `27, 40, 55, 72`, the maximum term had 5,013 leaves, and suffix
markers remained present at all boundaries. This is bounded corroboration;
the Lean theorem proves arbitrary parameters and rounds. Exact output is in
`search/results/b06-positive-twolevel-iterated-reentry-2026-12-14.txt`.

This extends the fixed 27-step re-entry to an infinite repeatable positive
stack-growth orbit. It leaves state-derived branching and return to the
payload-counter grammar open.

The bounded replay additionally scanned every intermediate through step 72
for an active-index-2 prefix whose payload has the exact outer shape of
`archivePayload counter frameLevel seed`. The detector leaves the seed
arbitrary and checks `counter,frameLevel` in `0..12`; it found no such prefix
across nine predecessor/tail pairs and 648 terms; an assertion guards this
bounded result. This is bounded negative evidence only. A proof still needs a
structural characterization of active prefixes inside every positive-stack
macro.

The followup file also proves
`archiveCounterStackStateTerm_no_small_reduct`: a state term in the bounded
two-phase `ArchiveCounterStackState` grammar cannot reduce by native LO to
any literal term with fewer than 20 leaves. This follows from the existing
uniform twenty-leaf lower bound on state terms and monotonicity of leaf count
under LO. The fresh audit is `[propext, Classical.choice, Quot.sound]`.
It rules out a direct whole-state reduction to any compact selector or bit;
context-mediated extraction and larger encodings remain unaddressed.

## Positive-stack offset thirteen — 2026-12-22

`B06ArchiveDispatch.lean` now proves
`archiveActive_towerStack_fourLevelThree_positiveTail_no_counter_reentry_thirteen`.
For arbitrary frame labels, arbitrary positive-tail level and remaining
stack, arbitrary active payload-counter target data, and independent caller
suffixes, no exact 13-step strict-LO path takes
`[3,3,3,3] ++ ((level+1)::rest)` to an active `archivePayload` target.

The thirteenth forced contraction follows the head of `rest`: with an empty
rest it activates the archived frame and leaves `tower level` applied to the
inner stack as the next argument; a zero head contracts the zero wrapper; a
positive head contracts its S wrapper. Empty-tail frame labels 0, 1, 2, and
at least 3 are separated by the first spine argument, second spine argument,
third-spine arity (3 versus 4), and distinct tower levels. For a zero-headed
tail, the second spine argument is an archived stack with at least 13 leaves,
versus 7 for `tower 1`. For a positive-headed tail, the first spine argument
is that large stack, versus `S` in the target. All independently supplied
suffixes remain beyond the compared spine prefix.

`B06ExactTenFollowup.lean` composes the result as
`positiveTwoLevel_iterated_no_counter_reentry_thirteen_after_growth`. At
every positive growth round, exact length `rounds^2 + 12*rounds + 40` is
excluded from the initial two-level active stack to every active counter
target. The growth prefix is canceled, leaving the exact thirteen-step
theorem with the accumulated arbitrary history suffix.

Both targeted pinned checks, `bash scripts/check-lean-inner.sh
B06ArchiveDispatch` and `bash scripts/check-lean-inner.sh
B06ExactTenFollowup`, exited 0. Both new declarations audit to
`[propext, Classical.choice, Quot.sound]`; no forbidden axiom or Lean error
was reported. No Rust replay was needed. This extends only an exact-length
window: positive-round offsets now cover 1–13, while round-zero offsets cover
1–15. Other exact lengths, arbitrary intermediate returns, and the
controller-qualified state-update question remain open.

## Positive-stack offset fourteen — 2026-12-22

The positive-tail family now has a private exact-path helper for its
thirteenth endpoint and the theorem
`archiveActive_towerStack_fourLevelThree_positiveTail_no_counter_reentry_fourteen`.
Uniformly over frame and counter parameters, positive tail level, arbitrary
remaining stack, and independent source/target suffixes, the exact 14th
strict-LO reduct is not an active `archivePayload` counter.

The forced thirteenth endpoint is followed by a complete head split. With an
empty rest, frame label zero contracts the zero tower on `x`, leaving leading
spine `[S,x]`; positive frame labels contract their B wrapper and expose `x`
first. With a zero rest head, contraction of `B restStack (B restStack)`
exposes `B restStack` first, whose leaf count is at least 15. With a positive
rest head, the root contraction exposes the remaining stack's spine. An
empty secondary tail starts with `tower frameLabel`, a zero tail starts with
`B`, and a positive tail starts with `[S,tower n,innerStack]`. For `n=0` or
`n≥2`, the second coordinate differs from `tower 1`; the sole alignment
`n=1` is separated in the third coordinate by stack spine arity 2 or 3
versus payload arity 4. All carried caller and generated-history suffixes
stay beyond these compared prefixes.

`B06ExactTenFollowup.lean` composes the local result as
`positiveTwoLevel_iterated_no_counter_reentry_fourteen_after_growth`. For
every positive growth round, exact length `rounds^2 + 12*rounds + 41` is
excluded from the initial two-level stack to an active payload-counter
target. The proof cancels the exact growth prefix and applies the local
fourteen-step theorem with its accumulated history suffix.

Both targeted pinned Lean checks exited 0. The local and composed theorems
audit to `[propext, Classical.choice, Quot.sound]`; the private
thirteen-step exact-path helper audits to `[propext, Quot.sound]`. No
forbidden axiom or compile error was reported. No Rust replay was needed.
This extends the exact positive-round window to offsets 1–14; round-zero
offsets remain 1–15. Other exact lengths, arbitrary intermediate returns,
and the controller-qualified update objective remain open.

## Positive-stack offset fifteen — 2026-12-23

`B06ArchiveDispatch.lean` proves
`archiveActive_towerStack_fourLevelThree_positiveTail_no_counter_reentry_fifteen`.
For every frame and counter parameter, seed, independent suffixes, and
`level`, `inner`, and `restTail`, it excludes exact 15-step strict-LO
re-entry from the active stack with levels
`[3,3,3,3] ++ (level+1)::(inner+1)::restTail` into any active
`archivePayload` counter.

The theorem composes the forced 13-step residual and its next root
contraction. The fifteenth contraction then splits according to the remaining
tail. An empty tail exposes the archived frame: frame label zero starts with
`B`, while positive labels compare the next tower level with `tower 1`; the
aligned level `tower 1` is separated by the `x` versus payload spine arities
3 and 4. A zero-headed residual tail exposes its remaining stack after the
leading `s`, separated from `tower 1` by leaf counts. A positive-headed
residual tail exposes the remaining stack as the first spine argument,
separated from `s` by the 13-leaf lower bound. Independent source and target
suffixes stay beyond these compared prefixes.

`B06ExactTenFollowup.lean` composes this as
`positiveTwoLevel_iterated_no_counter_reentry_fifteen_after_growth`. At every
positive growth round, exact length `rounds^2 + 12*rounds + 42` is excluded
from the initial two-level stack to every active payload-counter target. The
proof cancels the exact growth prefix and applies the local offset-15 result
with the accumulated history as its arbitrary source suffix.

Both targeted pinned checks, `bash scripts/check-lean-inner.sh
B06ArchiveDispatch` and `bash scripts/check-lean-inner.sh
B06ExactTenFollowup`, exited 0. The local theorem audits to
`[propext, Quot.sound]`; the composed theorem audits to
`[propext, Classical.choice, Quot.sound]`. Their logs contain no `sorryAx`,
`Lean.ofReduceBool`, `trustCompiler`, or compile errors. No Rust replay was
needed and no resource limit changed. This extends only the positive-round
exact-length window to offsets 1–15; it does not rule out returns at other
lengths or prove a controller-qualified update.

## Positive-stack offset sixteen — 2026-12-23

`B06ArchiveDispatch.lean` proves
`archiveActive_towerStack_fourLevelThree_positiveTail_no_counter_reentry_sixteen`.
The source frame is fixed at level 2. Uniformly over target counter/frame
parameters, target seed, independent source and target suffixes, and positive
`level+1` and `inner+1`, the theorem excludes exact 16-step strict-LO re-entry
from active levels
`[3,3,3,3] ++ (level+1)::(inner+1)::restTail` to an active `archivePayload`
counter.

The proof extends the forced 13-step endpoint through steps 14–16. At step
16, an empty residual tail exposes `x` as the first spine argument, and a
zero-headed tail exposes `B deeperStack`; both have more leaves than the
target's first argument `s`. A positive-headed tail exposes `deeperStack`.
If that stack is empty, its first argument is `tower 2`; if zero-headed, it is
`B`; if positive-headed, its spine begins `[s,tower k,tailStack]`. Distinct
tower leaf counts separate `k != 1`; the aligned `k=1` case compares the
remaining stack's spine arity 2 or 3 with the counter payload's arity 4. The
archived frame has at least 13 leaves. Caller suffixes stay after the inspected
spine prefix.

`B06ExactTenFollowup.lean` composes the result as
`positiveTwoLevel_iterated_no_counter_reentry_sixteen_after_growth`. For every
positive growth round, exact length `rounds^2 + 12*rounds + 43` is excluded
from the initial positive two-level stack to every active payload-counter
target. The proof cancels the exact growth prefix and passes its complete
history as the arbitrary source suffix for the local theorem.

Both pinned checks `bash scripts/check-lean-inner.sh B06ArchiveDispatch` and
`bash scripts/check-lean-inner.sh B06ExactTenFollowup` exited 0. Both new
declarations audit to `[propext, Classical.choice, Quot.sound]`; neither log
contains `sorryAx`, `Lean.ofReduceBool`, `trustCompiler`, or errors. No Rust
replay or resource limit changed. Positive-round exact offsets now cover
1–16. Other exact lengths, arbitrary intermediate returns, and the
controller-qualified state-update objective remain open.

## No counter re-entry at any completed growth boundary — 2026-12-22

`B06ArchiveDispatch.lean` now proves
`archiveActive_positive_tower_stack_iterated_no_counter_boundary`. For every
finite positive initial level list and every round count, it excludes the
exact iterated-growth endpoint from active index 2 to every active
`archivePayload` counter at that index. Source and target suffixes are
independent and arbitrary. The exact endpoint and cost come from
`archiveActive_positive_tower_stack_iterated_lo_exact`, with cost
`rounds^2 + (2*levels.length + 2)*rounds`.

The proof uses functionality of exact strict-LO paths to identify any
candidate counter endpoint with the known macro endpoint. Their first three
left-spine arguments then force equality of the stack payload and counter
payload. A stack over the archived frame has spine arity 2 or 3, while every
`archivePayload` counter has arity 4, contradicting equality. The argument is
uniform in the number of completed rounds and does not inspect the internal
contractions of a round.

Fresh pinned `bash scripts/check-lean-inner.sh B06ArchiveDispatch` exited 0.
The theorem audits to `[propext, Quot.sound]`; the log has no `sorryAx`,
`Lean.ofReduceBool`, `trustCompiler`, or compile errors. No Rust replay or
resource-limit change was needed. This establishes no counter re-entry at
the exact completed positive-stack growth boundaries. It does not exclude a
counter state between boundaries, for another path length, or in another
state grammar. The next mathematical target is a uniform classification of
the interior phases of one growth macro, with suffix positions retained.

## Offsets one through eleven after every positive growth boundary — 2026-12-22

`B06ArchiveDispatch.lean` proves
`archiveActive_positive_tower_stack_iterated_no_counter_offsets_one_to_eleven`.
Given any positive finite initial level list, positive number of growth
rounds, and offset `q` with `1 <= q <= 11`, no exact path of length
`rounds^2 + (2*levels.length + 2)*rounds + q` reaches an active
`archivePayload` counter at index 2. The source and target suffixes are
independent and arbitrary.

The proof splits any proposed exact path at the known growth cost. Exact-path
functionality forces that midpoint to equal the iterated stack endpoint. A
uniform local theorem then combines the existing fixed-offset results 1–11;
offset 6 splits into the zero-headed and positive-headed stack cases. The
new `loStepsExact_split_at` lemma performs the exact prefix/suffix
decomposition. The composed theorem audits to
`[propext, Classical.choice, Quot.sound]` in the fresh pinned B06 check; no
compile errors or forbidden axiom hits were reported. The manuscript's new
scope paragraph compiled in the pinned `.#paper` shell with
`pdflatex -halt-on-error`.

This advances the general positive-round result from macro boundaries to the
first eleven exact interior offsets. It does not cover later offsets in the
longer growth macro. The remaining proof target is still a uniform
classification of all interior phases, retaining suffix positions.

## Offsets twelve through sixteen after six growth rounds — 2026-12-22

`B06ArchiveDispatch.lean` proves
`archiveActive_positive_tower_stack_iterated_no_counter_offsets_twelve_to_sixteen`.
For any positive initial level list, any round count `rounds >= 6`, and any
offset `q` with `12 <= q <= 16`, no exact path of length
`rounds^2 + (2*levels.length + 2)*rounds + q` reaches an active
`archivePayload` counter at index 2. The source and target suffixes are
independent and arbitrary.

After six growth rounds the stack has six leading level-three cells. The
proof uses that shape to reduce offsets 12–16 to the already checked
four-leading-level-three positive-tail family, then splits the candidate
path at the exact growth cost and uses exact-path functionality to fix its
midpoint. The theorem audits to
`[propext, Classical.choice, Quot.sound]` in the pinned B06 check with no
forbidden axiom hits or errors. Combined with the 1–11 theorem, all exact
offsets 1–16 are excluded after every boundary from round six onward. Offsets
17 and later, and arbitrary return times, remain open.
