# B04 — active-cursor queue consumption

## Local result — 2026-12-03

Let `Cell(t,u) := S t u`, let `T0=A`, `T1=(S S)A`, and use the fixed step
`q := S (S T0)`. A finite word `w : List Bool` is represented by nested cells,
with `false` selecting T0 and `true` selecting T1. Lean theorem
`b03_queue_word_advance_suffix_lo` proves that for every word, arbitrary
terminal tail, and arbitrary initial argument suffix, strict LO carries the
active head from the first cell to `tail q`. Every generated argument is kept
in order. Each T0 cell contributes two archive arguments; each T1 cell
contributes five, including the three additional positive-branch terms.
Later cursor advances prepend their generated arguments before the previously
carried suffix.

The theorem composes the exact one-cell LO macros in
`A01Selector.lean`. Both new declarations,
`b03_queue_tag_advance_suffix_lo` and
`b03_queue_word_advance_suffix_lo`, compile in the pinned Lean 4.33.1
environment and audit to `[propext, Classical.choice, Quot.sound]`; no
`sorryAx` or `trustCompiler` appears in their audit.

The Rust exact-syntax trace checks every two-symbol word. Words `00`, `01`,
`10`, `11` reach the terminal marker after respectively 12, 21, 21, and 30 LO
steps; the final retained suffix lengths are 4, 7, 7, and 10, and final term
sizes are 152, 474, 594, and 958 leaves. The executable check is in
`search/examples/b03_tower_queue_step.rs`.

The standalone note `paper/b04-active-cursor.tex` builds to two A4 pages in the
pinned paper shell without overfull/underfull boxes or TeX warnings.

## Simple terminal-handler append screen — 2026-12-03

To try the next primitive, I searched for a no-data terminal handler `E r`
that receives `q` and the suffix emitted by a consumed T0/T1 cell, then
produces an active cell `S T_i (E r) q`. The Rust search covers all 2,056
closed pure-S handlers through nine leaves. Both branch outputs were checked
for 64 strict-LO contractions under a 50,000-leaf cap. No handler produced
the target in both branches; among 4,112 traces, 3,184 stopped at a state with
no head redex and 928 reached the step limit. No trace hit the leaf cap.

This parks only the homogeneous no-data handler family. The 928 step-capped
traces are inconclusive, and this is not an impossibility theorem. The search
source is `search/examples/b04_end_append_synthesis.rs`; exact bounds and
counts are cached in `B04_END_HANDLER_SCREEN.json`. The carried-argument
variation is recorded below.

## One carried tag/program argument — 2026-12-03

Extended the same exact-syntax screen to end tails `E r d`, with `d` fixed to
either `T0` or `T1`, and all pure-S handler trees `E` through seven leaves.
Both input tags were run for each case under the existing 64-step and
50,000-leaf caps (394 handler/tag configurations; 788 branch traces). No
branch reached the target active-cell shape. Of the traces, 748 stopped at a
head-normal form and 40 reached the step cap; none hit the leaf cap. This
parks only this bounded `E r d` grammar and interface; step-capped outcomes
remain inconclusive. Reproducer:
`search/examples/b04_tagged_end_append_synthesis.rs`.

The literature watch found a 2026-11 v2 report of a different program-free
cyclic-tag construction: it uses a fixed root-restarted tree-walking selector,
while the term's S contractions are reported to consume cells and construct
appendants. That is a direct architecture comparison, not something tested by
our handler grammar. See `LITERATURE_WATCH_2026-12-03.md` for source claims,
scope distinctions, and review limits.

## Limit and next step

This proves finite deletion by advancing an active cursor while preserving
garbage. It does not implement an append operation, a cyclic phase, or a tag
production rule, so it is not a cyclic tag system or a universal machine. The
published Forage409 source has now been locally compiled and its CTS simulation
theorem replayed from a pinned checkout; the exact architecture comparison and
distinction from the cstrawberry live-cell macro are in
`FORAGE409_V2_LOCAL_REPLAY.md`. Whether its data-aware selector meets the
sponsor's auxiliary-computation caveat is at the owner-review checkpoint. If
research resumes, preserve the archive suffix explicitly; do not treat it as
new queue data without a proved decoder.
