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

## Next step

Formalize the independent-mark identity for the specific `G` recognizer in
Lean, using a reachable product-state invariant rather than a bounded term
enumeration. Then prove the reverse half of W2-AA's single-origin
characterization using confluence and forward closure, and establish the
regularity equivalence between B and its one-mark restriction. Only after
that should we attempt a Myhill–Nerode witness for nonregularity of `B`, or an
exact regular recognizer for it. Bounded entry distances remain insufficient
for either conclusion.
