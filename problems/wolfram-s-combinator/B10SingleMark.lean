import Foundation

namespace Lemora.PureS

open Term

/-! # B10: finite automata for single-hole projections

Given a regular tree language over inert holes, this module constructs the
finite product state that records both the erased-tree state and the set of
states obtained by retaining exactly one hole occurrence. This is the
automata-level reduction used by the single-origin characterization of the
unbounded predecessor language.
-/

def b10EraseHoles : Template → Template
  | .s => .s
  | .hole _ => .s
  | .app l r => .app (b10EraseHoles l) (b10EraseHoles r)

/-- All projections that retain one hole occurrence and erase the rest. -/
def b10SingleHoleProjections : Template → List Template
  | .s => []
  | .hole _ => [.hole 0]
  | .app l r =>
      (b10SingleHoleProjections l).map
          (fun p => .app p (b10EraseHoles r)) ++
        (b10SingleHoleProjections r).map
          (fun p => .app (b10EraseHoles l) p)

/-- Retain every current residual copy of one origin label, erasing other
origins to S. Distinct initial holes should receive distinct labels. -/
def b10ProjectOrigin (origin : ℕ) : Template → Template
  | .s => .s
  | .hole i => if i = origin then .hole 0 else .s
  | .app l r => .app (b10ProjectOrigin origin l) (b10ProjectOrigin origin r)

theorem b10_project_origin_preserves_step {origin : ℕ} {a b : Template}
    (h : SymbolicStep a b) :
    SymbolicStep (b10ProjectOrigin origin a) (b10ProjectOrigin origin b) := by
  induction h with
  | root x y z =>
      simp only [b10ProjectOrigin]
      exact SymbolicStep.root _ _ _
  | left r hs ih =>
      simpa [b10ProjectOrigin] using
        (SymbolicStep.left (b10ProjectOrigin origin r) ih)
  | right l hs ih =>
      simpa [b10ProjectOrigin] using
        (SymbolicStep.right (b10ProjectOrigin origin l) ih)

theorem b10_project_origin_preserves_steps {origin : ℕ} {a b : Template}
    (h : SymbolicSteps a b) :
    SymbolicSteps (b10ProjectOrigin origin a) (b10ProjectOrigin origin b) := by
  induction h with
  | refl t => exact SymbolicSteps.refl _
  | next hstep hsteps ih =>
      exact SymbolicSteps.next
        (b10_project_origin_preserves_step hstep) ih

def b10Eventually {L : Template → Prop} (t : Template) : Prop :=
  ∃ u, SymbolicSteps t u ∧ L u

/-- A finite witness to membership in a predecessor language projects to a
finite witness whenever the target is closed under the same origin projection.
This is the forward half of the W2-AA single-origin reduction. -/
theorem b10_eventually_projects {L : Template → Prop} {origin : ℕ}
    (hL : ∀ u, L u → L (b10ProjectOrigin origin u)) {t : Template}
    (ht : b10Eventually (L := L) t) :
    b10Eventually (L := L) (b10ProjectOrigin origin t) := by
  rcases ht with ⟨u, hsteps, htarget⟩
  exact ⟨b10ProjectOrigin origin u,
    b10_project_origin_preserves_steps hsteps, hL u htarget⟩

theorem b10_erase_holes_eval {Q : Type} (s0 h0 : Q) (op : Q → Q → Q)
    (t : Template) :
    symbolicEval s0 h0 op (b10EraseHoles t) =
      eval s0 op (eraseTemplate t) := by
  induction t with
  | s => rfl
  | hole i => rfl
  | app l r ihl ihr =>
      simp [b10EraseHoles, eraseTemplate, symbolicEval, eval, ihl, ihr]

/-- Bottom-up product: erased state and the finite set of one-hole states. -/
def b10SingleMarkEval {Q : Type} [DecidableEq Q]
    (s0 h0 : Q) (op : Q → Q → Q) : Template → Q × Finset Q
  | .s => (s0, ∅)
  | .hole _ => (s0, {h0})
  | .app l r =>
      let vl := b10SingleMarkEval s0 h0 op l
      let vr := b10SingleMarkEval s0 h0 op r
      (op vl.1 vr.1,
        (vl.2.image (fun q => op q vr.1)) ∪
          (vr.2.image (fun q => op vl.1 q)))

theorem b10_single_mark_erased_state {Q : Type} [DecidableEq Q]
    (s0 h0 : Q) (op : Q → Q → Q) (t : Template) :
    (b10SingleMarkEval s0 h0 op t).1 =
      symbolicEval s0 h0 op (b10EraseHoles t) := by
  induction t with
  | s => rfl
  | hole i => rfl
  | app l r ihl ihr =>
      simp [b10SingleMarkEval, b10EraseHoles, symbolicEval, ihl, ihr]

theorem b10_image_toFinset_map {Q : Type} [DecidableEq Q]
    (f : Q → Q) (xs : List Q) :
    Finset.image f xs.toFinset = (xs.map f).toFinset := by
  ext q
  simp [List.mem_toFinset]

theorem b10_single_mark_states_exact {Q : Type} [DecidableEq Q]
    (s0 h0 : Q) (op : Q → Q → Q) (t : Template) :
    (b10SingleMarkEval s0 h0 op t).2 =
      ((b10SingleHoleProjections t).map (symbolicEval s0 h0 op)).toFinset := by
  induction t with
  | s => simp [b10SingleMarkEval, b10SingleHoleProjections]
  | hole i => simp [b10SingleMarkEval, b10SingleHoleProjections, symbolicEval]
  | app l r ihl ihr =>
      simp [b10SingleMarkEval, b10SingleHoleProjections, ihl, ihr,
        b10_single_mark_erased_state, b10_erase_holes_eval,
        b10_image_toFinset_map, List.map_map, Function.comp_def,
        List.toFinset_append, symbolicEval]

/-- The finite product automaton accepts exactly when every one-hole
projection is accepted by the original algebra. -/
def b10AllSingleMarkAccepts {Q : Type} [DecidableEq Q]
    (accept : Q → Bool) (st : Q × Finset Q) : Bool :=
  decide (∀ q ∈ st.2, accept q = true)

theorem b10_single_mark_acceptance_exact {Q : Type} [DecidableEq Q]
    (s0 h0 : Q) (op : Q → Q → Q) (accept : Q → Bool) (t : Template) :
    b10AllSingleMarkAccepts accept (b10SingleMarkEval s0 h0 op t) = true ↔
      ∀ p ∈ b10SingleHoleProjections t,
        accept (symbolicEval s0 h0 op p) = true := by
  rw [b10AllSingleMarkAccepts, b10_single_mark_states_exact]
  simp [List.mem_toFinset]

theorem b10_single_mark_product_state_finite {Q : Type} [Fintype Q]
    [DecidableEq Q] : Finite (Q × Finset Q) := by
  infer_instance

#print axioms b10_erase_holes_eval
#print axioms b10_project_origin_preserves_step
#print axioms b10_project_origin_preserves_steps
#print axioms b10_eventually_projects
#print axioms b10_single_mark_states_exact
#print axioms b10_single_mark_acceptance_exact
#print axioms b10_single_mark_product_state_finite

end Lemora.PureS
