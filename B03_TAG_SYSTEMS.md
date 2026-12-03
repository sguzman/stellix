# B03 — intrinsic cyclic-tag route

## First discriminator screen — 2026-12-03

The first proposed tag representation was the smallest pair of distinct pure-S
terms, `tag0 = S` and `tag1 = SS`. A candidate selector was any closed pure-S
tree `D` of at most 10 leaves. For each candidate, the Rust screen formed
`D tag tail k0 k1`, where `tail`, `k0`, and `k1` are distinct inert variables,
and followed head/normal-order contractions for at most 64 steps, with a
20,000-leaf cap.

A screen hit required the two traces to reach different heads `k0` and `k1`
and retain at least one occurrence of `tail` in each residual. This is only a
first discriminator condition: it does not prove stable full leftmost-outermost
behavior, symbol consumption, append/no-append, phase rotation, or a CTS step.

Pinned local command:

```sh
nix develop .#search -c cargo run \
  --manifest-path problems/wolfram-s-combinator/search/Cargo.toml \
  --example b03_tag_discriminator
```

Results by selector leaf bound were 1, 2, 4, 9, 23, 65, 197, 626, 2,056,
and 6,918 cumulative distinct selectors through 10 leaves. There were zero
hits. At least one of the two traces for 3,837 candidates reached the step or
leaf cap; these are inconclusive. The other 3,081 candidates completed both
head traces without satisfying the hit condition. No broader selector theorem
or impossibility follows.

The next discriminator candidate should reuse the verified A02 tower tags
`T0 = A` and `T1 = B A` rather than enlarge the `S`/`SS` grammar blindly.
Lean already proves their distinct selected heads under the A02 selector, but
the two branches carry different continuation payloads and both continuations
occur. Test one fixed cyclic phase with those actual residuals: encode a queue
tail, append word, and phase marker explicitly; match every native S step; and
check whether the prior queue prefix remains inert. If the A02 continuation
outputs cannot be given one decoded queue state, park only that adapter and
choose a genuinely distinct tag representation.

## A02 tower tags as queue cells — 2026-12-03

I tested the representation `Cell(tag, tail) := S tag tail`, applied to
`step := S (S T0)`, where `T0=A`, `T1=B A`, and `B=S S`. The cell's first
native contraction is

```text
Cell(tag, tail) step -> tag step (tail step).
```

For the zero tag, A02 then gives the exact strict-LO path

```text
Cell(T0, tail) step ->LO^6 y q (step y q),
y := tail step, q := step (B step) y.
```

For the positive tag, put `p := T0 step y`, `yp := y p`,
`seed := p yp`, `q := yp (B yp) seed`, and
`r := step (B step) y`. The exact path is

```text
Cell(T1, tail) step ->LO^15 y r (step y r) [yp, q, yp seed q].
```

Here brackets mean the ordered extra argument suffix. The Rust trace uses a
concrete `tail = Cell(T0, End)` and checks every stage by exact syntax equality;
it then contracts that old tail cell once and checks that the next active tag
is `T0`, with the generated suffix retained. The observed stage sizes and
spine arities are printed by `search/examples/b03_tower_queue_step.rs`; the
zero and positive paths have respectively 6 and 15 contractions before the
tail becomes active, followed by one contraction of the next cell.

Lean theorems `b03_queue_cell_step_suffix_lo`,
`b03_zero_tower_queue_advance_suffix_lo`, and
`b03_positive_tower_queue_advance_suffix_lo` prove the displayed macros for
arbitrary tails and arbitrary additional suffixes. The local pinned Lean 4.33.1
compile succeeds; their axiom audits are respectively `[propext, Quot.sound]`,
`[propext, Quot.sound]`, and `[propext, Classical.choice, Quot.sound]`.
The pinned Rust example also passes. Existing unrelated warnings in
`search/src/symbolic.rs` remain.

This does **not** yet implement cyclic-tag production. Both tags make the same
old tail active; the branch distinction survives only in the positive route's
three extra terms. I have not proved those terms decode as an appendant, that
they can be consumed as new queue cells, that a program phase rotates, or that
archive generations remain isolated. The next experiment is to define a
candidate decoder for this exact positive suffix and test whether it can be
placed at the active queue end without disturbing the next-cell trace. The
two-cell check below rejects the direct literal-tag decoder; a relative decoder
remains open.

## Two-cell tail and direct suffix-decoder check — 2026-12-03

Extended the exact Rust trace to `Cell(T1, Cell(T0, End))`. After the 15-step
positive macro, one contraction of the old `T0` tail cell and the 5-step zero
macro reach an active `End` head. All three terms produced by the positive
branch are still attached in the ordered suffix at that point. For the tested
open sentinel `End = hole 9`, they contain respectively 2, 7 and 12 copies of
that sentinel and are not literally either closed tower tag `T0` or `T1`.

Lean theorem `b03_positive_suffix_terms_contain_end` proves uniformly that for
this concrete two-cell queue each of the three retained terms contains the
sentinel (`#print axioms`: `[propext, Classical.choice, Quot.sound]`). This
rules out the direct decoder that reads the suffix entries as literal `T0` or
`T1` symbols. The Rust trace exactly checks the second-cell path and final
residual; it is not a theorem that no other decoder exists.

There is a positive lead for a relative decoder. Let `Y := tail step`,
`P := T0 step Y`, `U := Y P`, `V := P U`, and `W := U (B U) V`. The suffix
is exactly the fixed three-context word `[U, W, U V W]` instantiated at `Y`.
The Rust structural abstraction replaces each exact occurrence of `Y` by one
fresh marker. It obtains identical three context trees for four tails:
`Cell(T0,End)`, `Cell(T1,End)`, `Cell(T0,Cell(T1,End))`, and `End`. This agrees
with the arbitrary-tail Lean macro, but it does not prove these contexts
represent queue symbols or production actions. The next test is to run each
context through the queue-cell interface and determine whether its action is
independent of the consumed tail. If not, park this adapter and choose a
different appendant representation.

## Relative-context replay obstruction — 2026-12-03

The relative-context test now applies each of the three positive suffix terms
as the tag of a fresh queue cell. For the same `Y := Cell(oldTag, oldTail)
step`, the contexts have the forms `Y p`, `Y p (B (Y p)) seed`, and
`Y p seed q`; that is, each is `applyLOArguments Y pref` for a finite argument
list `pref`. The Rust example checks both old tags `T0` and `T1` and verifies
that, after the new cell's root contraction, the first internal contraction
exposes `oldTag step (oldTail step)` ahead of the new tail data.

Lean theorem `b03_relative_queue_context_replays_old_head` proves the general
statement for arbitrary old tag, old tail, new tail, step, prefix, and
continuation suffix. The proof composes two queue-cell LO steps and audits to
`[propext, Quot.sound]`; the complete `A01Selector.lean` module compiled in the
pinned Lean environment. The Rust trace passed its exact syntax assertions.
The focused pinned `rustfmt --check` for this B03 example passes. A separate
crate-wide `cargo fmt --check` found pre-existing formatting differences in
unrelated examples.

This obstructs the direct relative-context-as-next-tag adapter: it replays
the consumed old cell's tag, so these contexts do not act as tail-independent
cyclic-tag appendants under this queue interface. It does not rule out a
decoder that interprets their structure differently, another queue
representation, or pure-S universality. Park this adapter. The next concrete
step is a selector/queue synthesis pass constrained by the actual cell
contract, seeking a genuinely distinct tag representation whose first
internal step does not replay the consumed cell. The short LaTeX note
`paper/b03-relative-context-replay.tex` builds to two pages in the pinned paper
shell without layout warnings.

## Bounded queue-step synthesis — 2026-12-03

I varied the closed pure-S queue step while keeping `Cell(tag,tail) = S tag
tail` and the tags `T0=A`, `T1=(S S)A` fixed. The search covered all 2,056
ordered pure-S trees with one through nine leaves. A first-pass hit required
both tags to reach the active tail within 64 LO contractions and a 20,000-leaf
cap, preserve the step as the first argument, and produce different nonempty
tail-relative suffix signatures. There were 1,842 such hits.

I then tested every emitted suffix term as the tag of a fresh queue cell,
embedding the old tail as `Cell(oldTag,oldTail)`. The probe gave each context
16 further LO contractions and a 50,000-leaf cap; the success condition was
that it reach the *new* tail as head with the same step argument. Across
11,221 contexts, 101 reached the new tail, 9,370 exposed the old tag, and
1,750 hit a budget or otherwise remained inconclusive. No step candidate had
all suffix terms in both branches pass the new-tail condition. In particular,
the smallest hit `step = ((S S) S)` produced two different two-term suffixes,
but all four terms replayed the embedded old tag in 2--6 internal steps despite
not having the old active term as their syntactic left-spine head.

This is a bounded rejection of the direct emitted-suffix-as-appendant adapter
for this tag pair and queue-cell interface. It is not a proof that another
decoder, tag family, step grammar beyond nine leaves, or queue representation
cannot work. Exact bounds and aggregate counts are preserved in
`B03_STEP_SYNTHESIS.json`; the executable search is in
`search/examples/b03_tower_queue_step.rs`. The small-step direct appender
screen is parked. B04 now formalizes active-cursor consumption separately.
