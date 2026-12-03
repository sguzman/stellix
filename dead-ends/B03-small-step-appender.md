# B03 bounded small-step appender screen — 2026-12-03

## Question and result

Can a closed pure-S step term with at most nine leaves make the A02 tags
`T0=A`, `T1=(S S)A` advance a nested `Cell(tag,tail)=S tag tail` queue and
produce suffix terms that themselves advance as independent tags?

The Rust screen checked all 2,056 ordered pure-S step trees of 1--9 leaves.
With a 64-step/20,000-leaf first-pass cap, 1,842 candidates reached the active
tail for both tags and left distinct nonempty tail-relative suffixes. It then
tested 11,221 emitted suffix terms as tags of fresh queue cells, with a
16-step/50,000-leaf cap. Of those, 101 reached the new tail with the expected
step argument, 9,370 exposed the old tag, and 1,750 were inconclusive. No
candidate had every emitted suffix term in both branches reach the new tail.
The exact count manifest is `../B03_STEP_SYNTHESIS.json`; the reproducible
screen is `../search/examples/b03_tower_queue_step.rs`.

The smallest first-pass hit, `step=((S S)S)`, is instructive: it has different
two-term suffixes for the two tags and no suffix is syntactically headed by
the old active term, but all four suffix contexts reduce to the old tag in
2--6 further LO steps.

## Boundary and revisit conditions

This parks only direct suffix-as-appendant use for this tag pair, queue-cell
interface, step grammar, and tested budgets. It is not a non-universality
result. Reopen if a different tag family, an independently justified decoder,
a different queue representation, or a larger hypothesis-directed grammar
breaks the replay pattern. Avoid rerunning the identical bounded screen; its
bounds and result are cached in the JSON manifest.

The next active package is B04: formal active-cursor consumption over finite
queues, followed by a concrete attempt to append one symbol and establish a
phase recurrence.
