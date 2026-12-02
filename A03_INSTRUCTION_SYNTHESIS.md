# A03 — instruction synthesis, initial continuation probe

Status: active, 2026-12-01. A02 is closed at its restricted macro-interface
criterion; this note begins A03 and does not claim a Minsky instruction.

## Verified A02 boundary

`A01Selector.lean` now defines a strict root-priority `LOStep`. Its
`HeadStepSafe` relation records the root guard needed at every left-spine
descent. A head-`S`, at-least-three-spine-arguments invariant proves those
guards survive arbitrary substitution. Lean proves both adapter traces after
the `S` / `S S` continuation substitution as strict `LOSteps`, then lifts
them through `F_r(t) = S r t` for every `r` with a `NoRedex` certificate.
The trace returns the exact zero payload or the positive predecessor payload;
the frame retains its literal register field. This is a quantified
one-register conditional-decrement selector, not a full machine instruction.

The generic frame-lifting lemmas are axiom-free. The final framed selector
traces report `propext` and `Quot.sound` through the current proof
dependencies; there is no `sorryAx`. The checked command was:

```sh
nix develop -c bash -c 'cd /home/sguzman/Code/Math/lemora/.workspace/formal-conjectures && lake env lean /home/sguzman/Code/Math/lemora/.workspace/frontier14-proof-resume/problems/wolfram-s-combinator/A01Selector.lean'
```

## First A03 hypothesis: self-dispatch decrement

Let the A02 macro be `S T_n S (S S)`. Append one common closed S-tree
continuation `z`, obtaining `S T_n S (S S) z`. Search for a later dispatch
state on the leftmost-outermost trace:

```text
zero:     S T_0     a0 b0
positive: S T_(n-1) a+ b+
```

The pair `(a0,b0)` must be fixed on the zero input, `(a+,b+)` fixed for all
positive inputs, and the two pairs must differ. A hit would be a small
conditional-decrement self-loop with branch-specific control continuations.
This tests one concrete A03 calling convention; it is not a complete program
encoding or proof of instruction composition.

The Rust example
`search/examples/a03_decrement_continuation.rs` enumerates all 65 closed
binary S-trees with one through six leaves as `z`. For each candidate it
checks inputs `n=0..4`, scans strict leftmost-outermost steps for the next
exact `S T_k a b` dispatch with the expected counter, and requires stable
continuation pairs on each branch. Caps are 4,096 reductions and 65,536 leaves
per trace. The pinned local `.#search` Nix shell compiled and ran it. Result:

```text
a03_self_dispatch_decrement_candidates=65 max_leaves=6 inputs=0..4
expected_next_counter=0_or_n_minus_1 step_cap=4096 leaf_cap=65536
exact_branch_pair_hits=0 resolved_nonhits=65 unresolved_step_cap=0
unresolved_leaf_cap=0
```

The corrected observer stops at the first exact three-argument S-headed
dispatch, regardless of its counter field, then compares that field literally
with the required tower. It never skips a wrong counter in search of a later
match. All 65 candidates were resolved as nonhits, with no step or leaf cap
hit. Thus this bounded grammar has no common continuation producing the
specified self-dispatch decrement on inputs 0..4; it is not a general
impossibility result. For controls `z=S`, `z=S S`, and `z=T_0`, a next
dispatch appeared after 8 steps at zero and 4 steps on inputs 1 and 2, but its
counter field did not equal the required `T_0` / `T_(n-1)`.

An earlier observer only recognized counters through `T_4` and continued past
unrecognized dispatches; its all-cap output is superseded and must not be used
as evidence. The committed code and this note preserve the corrected run; do
not repeat the same bounds. The next probe should change the representation or
use the symbolic/hash-consed engine, not rerun this tree grammar.

## Next concrete action

Keep A03 active. The passive nested frame and direct small-control
continuation grammar are now precisely limited. Search a different shape in
which a partial frame is applied to an extra argument and the reduction
actively reconstructs a new decoded state. Seek one successor and one
conditional-decrement macro with an explicit backward control edge. Do not
repeat the 64-control grammar at larger bounds without a new decoder or a
specific reason to expect those caps contain a hit.

## Nested passive-frame scaffold (2026-12-01)

Lean now defines `passiveRegisterPair r label body` as
`S r (S label body)`. For normal `r` and `label`, every strict
leftmost-outermost trace of `body` lifts through both frames. The encoding of
the ordered triple `(r, label, body)` is injective, so fields can be decoded
uniquely at the syntax level. `passiveRegisterPair_lo_steps` is axiom-free;
the injectivity theorem depends only on `propext`. The local pinned-Nix Lean
command above exited successfully, and these declarations have no `sorryAx`.

This does not yet give a transition that changes either field, nor prove that
an encoded label remains inert under arbitrary substitution. In particular,
`NoRedex` is a required premise for both stored fields. This result supplies
the formal storage shell only; the next search must discover an update/dispatch
term and verify that its fields satisfy the frame hypotheses on every branch.

### Exact one-step limitation

Lean also proves a decomposition theorem for every single strict-LO step
starting at the nested frame. Under `NoRedex r` and `NoRedex label`, a step
from `S r (S label body)` must be of the form
`S r (S label body) -> S r (S label body')`, where `body -> body'` is itself
one strict-LO step. The analogous one-field lemma is also proved. These
decomposition theorems and the generic frame-lifting theorem have no axioms.
The exact audit command above exited successfully and printed no `sorryAx`.

This proves the two fields cannot be changed by an individual reduction that
stays within this passive-frame shape. It rejects the idea that the frame by
itself supplies mutable label/counter registers; it says nothing about terms
that apply the partial frame to an extra argument and actively reconstruct a
new state. That is the revised A03 target: synthesize an explicit transition
whose output re-enters a decoded state representation, with branch-specific
Lean traces and no unproved register-normality assumptions.

## Branch-specific continuation probe (2026-12-01)

The common-continuation search above left open whether distinct zero and
positive selector branches could produce the next dispatch. The follow-up
`search/examples/a03_branch_continuations_dag.rs` varies three closed terms:
the zero branch continuation, positive branch continuation, and a shared next
argument. Each term ranges over all four closed S trees with at most three
leaves, giving 64 ordered triples. For inputs `n=0..3`, the first subsequent
top-level dispatch must be exactly `S T_0 a0 b0` at zero and
`S T_(n-1) a+ b+` for positive inputs; each branch's continuation pair must
be stable across its tested counters, and the two branch pairs must differ.

The hash-consed evaluator applies strict leftmost-outermost reduction at the
selected tree occurrence while sharing immutable subterms in its DAG. Its
targeted differential test checks all 64 triples and inputs `0..3` for up to
eight steps against a separate tree-reduction implementation; it passed. The
pinned local command was:

```sh
nix develop .#search -c cargo test --locked --release --manifest-path problems/wolfram-s-combinator/search/Cargo.toml --example a03_branch_continuations_dag
```

The search was run with 8,192 LO steps, 4,194,304 unfolded leaves, and
2,000,000 DAG nodes per candidate. Result: 0 hits, 12 resolved nonhits, 4
unresolved leaf-cap candidates, and 48 unresolved node-cap candidates, out of
64. No candidate hit the step cap. The pinned local command was:

```sh
nix develop .#search -c cargo run --locked --release --manifest-path problems/wolfram-s-combinator/search/Cargo.toml --example a03_branch_continuations_dag
```

A first DAG run incorrectly shared one node cap across all candidates and was
superseded by the per-candidate run; it is not evidence. The final search is
still bounded-inconclusive because most candidates exhausted the node budget.
Do not expand these same bounds again without a new mathematical filter.
The concise cap/evidence/revisit record is
`dead-ends/A03-branch-specific-small-controls.md`.
