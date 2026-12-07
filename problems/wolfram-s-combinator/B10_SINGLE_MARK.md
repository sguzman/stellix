# B10 — Single-hole automaton reduction

## Scope and overlap

B10 asks whether the unbounded predecessor language `B = Pre*(G)` is regular,
or whether regular inductive separators are complete for negative regular-event
instances. This checkpoint formalizes the finite automaton needed to reduce
the arbitrary-hole case to one-hole projections; it does not settle either
regularity question.

| Existing result | What it establishes | Open point for B10 |
|---|---|---|
| `REGULAR_SEPARATORS.md` (W2-A) | Exact finite-algebra one-step relation and a semidecision procedure when a regular inductive separator exists | Whether every unreachable regular event has such a separator |
| `SYMBOLIC_CERTIFICATION.md` (W2-AA) | Analytic single-origin characterization of `Pre*(G)` and equivalence of its regularity/decidability questions to the one-mark restriction | The characterization and its finite automaton reduction have not been replayed as Lean theorems in Stellix |
| W2-W and W2-AD/AS | Unbounded minimum entry distances; a permanently protected seed outside `B` | Neither unbounded distance nor one safe seed proves `B` nonregular; the F3 seed has its own regular invariant |

Prior art remains the exact one-step certificate method and the normalization
results recorded in `REGULAR_SEPARATORS.md`; no novelty claim is made here.

## Finite product invariant

For a finite deterministic algebra `(Q, s0, op, h0)`, each template `t` is
assigned a product state `(e, M)`. `e` is the algebra value after erasing all
holes to `S`; `M` is the finite set of algebra values obtained by retaining
exactly one hole occurrence and erasing all other holes. At an application
with child states `(eL, ML)` and `(eR, MR)`, the transition is

```text
(op(eL,eR), {op(q,eR) | q in ML} union {op(eL,q) | q in MR}).
```

The product state is finite whenever `Q` is finite. Accepting iff every state
in `M` is accepted recognizes exactly the templates whose every one-hole
projection belongs to the original regular language. Hole-free templates are
accepted vacuously by this transform.

`B10SingleMark.lean` proves the recursive projection-state identity and this
acceptance characterization for arbitrary finite algebras. Exact theorem axiom
outputs are:

```text
b10_erase_holes_eval: [propext]
b10_single_mark_states_exact: [propext, Classical.choice, Quot.sound]
b10_single_mark_acceptance_exact: [propext, Classical.choice, Quot.sound]
b10_single_mark_product_state_finite: [propext, Classical.choice, Quot.sound]
```

No `sorryAx`, `Lean.ofReduceBool`, or `trustCompiler` appears. Replay:

```sh
bash scripts/check-lean.sh B10SingleMark
nix develop .#search -c cargo test --offline --locked --release \
  --manifest-path problems/wolfram-s-combinator/search/Cargo.toml \
  head_shield_independent_marks_exact_audit
```

The focused existing Rust test passed. It exactly materialized the
head-shield certificate's independent-mark product (136 reachable states,
18,496 ordered application transitions), found zero violations of
acceptance-on-all-single-marks, and verified language equivalence between the
certificate and its all-single-mark transform. This finite calculation
validates the existing Rust instance; it is not a Lean proof of the
independence property for `G`, and does not decide `B` regularity.

The module also defines `b10ProjectOrigin`, which retains every residual copy
of one origin label, and proves that this projection commutes with each
symbolic step and hence every finite symbolic path. `b10_eventually_projects`
shows that membership in `Pre*(L)` projects to `Pre*(L)` whenever L itself is
closed under this projection. The step, path, and conditional predecessor
theorems are axiom-free. The closure premise remains to be proved for the
specific G automaton from its independent-mark property.

## Two-group G identity for arbitrary marked templates

Added the exact reachable triple table for the fixed 26-state G algebra.
The offline Rust exporter `search/examples/b10_mark_triples.rs` reproduced
136 reachable triples, all 18,496 ordered application transitions, and zero
acceptance disagreements for the identity
`accept(all) ↔ accept(group A) ∧ accept(group B)`.

Lean now relates every template and every Boolean partition of its hole labels
to this triple closure. `b10_marked_eval_eq_symbolicEval` connects the marked
evaluator to the explicit projections; `b10_two_group_eval_invariant` proves
by structural induction that all such template triples lie in the table
closure; `b10_two_group_projection_independence` states the resulting exact
G acceptance identity. The evaluator correspondence and closure-membership
theorem audit to `[propext]`. The identity's audit includes
`Quot.sound` and generated `native_decide` reflection axioms from the finite
table closure/acceptance checks. No `sorryAx`, `Lean.ofReduceBool`, or
`trustCompiler` appears, but these finite checks are not kernel-only proofs.
A kernel-reduction attempt for the 136 × 136 closure exceeded two minutes and
was stopped; the passing project checker uses the reported reflection proof.

This formalizes the two-group property for arbitrary template syntax and
arbitrary Boolean label partitions. It does not yet formalize the full W2-AA
reverse implication for `B = Pre*(G)`: protectedness-dependent lifting of
projected traces, confluence joins, and the use of forward closure of G remain
open. It also does not prove B nonregular or regular.

## Protected path lifting

`b10_project_origin_lift_step` now proves one-step lifting: when the full
source is safe, a step in its origin projection must come from a matching
full step. The redex spine is preserved by projection; if the projected head
were an erased hole, the corresponding full source would be unsafe.
Induction gives `b10_project_origin_lift_steps`, and
`b10_projected_path_lifts_from_protected` packages this for every path from a
permanently protected source. All three declarations audit to `[propext]`.
This closes the trace-lifting component of W2-AA's converse. The finite
confluence join over the per-origin full descendants and the final use of G's
forward closure still need formal proofs.

## Next step

Finish the reverse half of W2-AA's single-origin characterization by
formalizing confluence joins over the finitely many per-origin full
descendants and forward closure of G; projected-path lifting is now proved.
Then establish the regularity equivalence between B and its one-mark
restriction. The current two-group G identity is proved for all templates
but its finite table subproofs retain generated
`native_decide` reflection axioms, as recorded above. Only after the
characterization should we attempt a Myhill–Nerode witness for nonregularity
of `B`, or an exact regular recognizer for it. Bounded entry distances remain
insufficient for either conclusion.
