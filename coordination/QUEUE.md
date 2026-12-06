# Agent work queue

| Lane | Branch | First package | Status | Exclusive write scope |
|---|---|---|---|---|
| constructive | agent/constructive | C-B06-01 (B06) | ready after local smoke | B06* files, B06 examples/results, corresponding paper, lanes/constructive.md |
| negative | agent/negative | N-B09-01 (B09) | ready after local smoke | new B09 files, new B09 examples/results/paper, lanes/negative.md |

C-B06-01: prove general nested-B history transition P_n, n>=2 with exact 8n+10 LO steps and 3n+4 extra history entries (or exact structural counterexample). Then test controllable state update, not just growth. Read latest inherited source checkpoint first.

N-B09-01: review REGULAR_SEPARATORS.md, BOUNDED_SLICES.md, ZACHOS_EVENTS.md, ZACHOS_CONFIGURATIONS.md, COMPOSITIONAL_DOMAINS.md, PROTECTED_SKELETONS.md, SYMBOLIC_CERTIFICATION.md and F3 obstruction. Choose a precise nontrivial infinite domain beyond the existing decidable classes; establish closure and an exact regular-event reachability algorithm (sound AND complete on that domain), or a concrete abstraction failure. Do not pursue B06 recurrence, redo existing theorems, or enumerate larger frontiers. Start with a short prior-art/overlap matrix and explicit proposed invariant. B10/B11 are alternative next packages after coordinator review.

No claim active until owner launches and agent records baseline. P14 independent replay/publication review auxiliary, not blocking research. Chat coordinator: high-level mathematical review, literature comparison and integration only; no duplicate B06/B09 implementation. See prompts/coordinator.md. No automatic third local lane.
