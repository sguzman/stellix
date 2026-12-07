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

private theorem b10_projected_redex_shape {origin : ℕ} {a x y z : Template}
    (hproj : b10ProjectOrigin origin a = .app (.app (.app .s x) y) z) :
    ∃ head x' y' z', a = .app (.app (.app head x') y') z' ∧
      b10ProjectOrigin origin head = .s ∧
      b10ProjectOrigin origin x' = x ∧
      b10ProjectOrigin origin y' = y ∧
      b10ProjectOrigin origin z' = z := by
  cases a with
  | s => simp [b10ProjectOrigin] at hproj
  | hole i =>
      simp only [b10ProjectOrigin] at hproj
      split at hproj <;> cases hproj
  | app l r =>
      injection hproj with hl hr
      cases l with
      | s => simp [b10ProjectOrigin] at hl
      | hole i =>
          simp only [b10ProjectOrigin] at hl
          split at hl <;> cases hl
      | app ll lr =>
          injection hl with hll hlr
          cases ll with
          | s => simp [b10ProjectOrigin] at hll
          | hole i =>
              simp only [b10ProjectOrigin] at hll
              split at hll <;> cases hll
          | app head arg =>
              injection hll with hhead harg
              exact ⟨head, arg, lr, r, rfl, hhead, harg, hlr, hr⟩

private theorem b10_safe_projected_redex_head {origin : ℕ}
    {head x y z : Template}
    (hsafe : ¬ Unsafe (.app (.app (.app head x) y) z))
    (hhead : b10ProjectOrigin origin head = .s) : head = .s := by
  cases head with
  | s => rfl
  | hole i =>
      apply False.elim (hsafe ?_)
      simp [Unsafe, isHole]
  | app l r => simp [b10ProjectOrigin] at hhead

theorem b10_project_origin_lift_step {origin : ℕ} {a p q : Template}
    (hsafe : ¬ Unsafe a)
    (hproj : b10ProjectOrigin origin a = p)
    (hstep : SymbolicStep p q) :
    ∃ b, SymbolicStep a b ∧ b10ProjectOrigin origin b = q := by
  induction hstep generalizing a with
  | root x y z =>
      obtain ⟨head, x', y', z', rfl, hhead, hx, hy, hz⟩ :=
        b10_projected_redex_shape hproj
      have hheadS := b10_safe_projected_redex_head hsafe hhead
      subst head
      refine ⟨.app (.app x' z') (.app y' z'), SymbolicStep.root x' y' z', ?_⟩
      simp [b10ProjectOrigin, hx, hy, hz]
  | left r h ih =>
      cases a with
      | s => simp [b10ProjectOrigin] at hproj
      | hole i =>
          simp only [b10ProjectOrigin] at hproj
          split at hproj <;> cases hproj
      | app l rr =>
          injection hproj with hl hr
          have hsafeL : ¬ Unsafe l := by
            intro hu
            apply hsafe
            simp [Unsafe]
            exact Or.inr (Or.inl hu)
          obtain ⟨b, hstep', hb⟩ := ih hsafeL hl
          refine ⟨.app b rr, SymbolicStep.left rr hstep', ?_⟩
          simp only [b10ProjectOrigin, hr]
          exact congrArg (fun t : Template => Template.app t r) hb
  | right l h ih =>
      cases a with
      | s => simp [b10ProjectOrigin] at hproj
      | hole i =>
          simp only [b10ProjectOrigin] at hproj
          split at hproj <;> cases hproj
      | app ll r =>
          injection hproj with hl hr
          have hsafeR : ¬ Unsafe r := by
            intro hu
            apply hsafe
            simp [Unsafe]
            exact Or.inr (Or.inr hu)
          obtain ⟨b, hstep', hb⟩ := ih hsafeR hr
          refine ⟨.app ll b, SymbolicStep.right ll hstep', ?_⟩
          simp only [b10ProjectOrigin, hl]
          exact congrArg (fun t : Template => Template.app l t) hb

theorem b10_project_origin_lift_steps {origin : ℕ} {a p q : Template}
    (hsafe : ∀ u, SymbolicSteps a u → ¬ Unsafe u)
    (hproj : b10ProjectOrigin origin a = p)
    (hsteps : SymbolicSteps p q) :
    ∃ b, SymbolicSteps a b ∧ b10ProjectOrigin origin b = q := by
  induction hsteps generalizing a with
  | refl t => exact ⟨a, SymbolicSteps.refl a, hproj⟩
  | next hstep hrest ih =>
      obtain ⟨b, hb, hbproj⟩ :=
        b10_project_origin_lift_step (hsafe a (SymbolicSteps.refl a)) hproj hstep
      let hbSteps : SymbolicSteps a b :=
        SymbolicSteps.next hb (SymbolicSteps.refl b)
      obtain ⟨c, hc, hcproj⟩ := ih
        (fun u hu => hsafe u (symbolic_steps_trans hbSteps hu)) hbproj
      exact ⟨c, symbolic_steps_trans hbSteps hc, hcproj⟩

theorem b10_projected_path_lifts_from_protected {origin : ℕ}
    {t u : Template} (ht : PermanentlyProtected t)
    (hs : SymbolicSteps (b10ProjectOrigin origin t) u) :
    ∃ v, SymbolicSteps t v ∧ b10ProjectOrigin origin v = u := by
  exact b10_project_origin_lift_steps (fun v hv => ht v hv) rfl hs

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

/-! ## The two-origin law for the fixed G algebra

The tuples below are the exact reachable product states for two independent
hole groups: coordinate one retains both groups, and coordinates two and
three retain one group each. The list is emitted in deterministic discovery
order by `b10_mark_triples.rs`. Closure and acceptance are checked below in
Lean, so the Rust run supplies the finite candidate set, not the proof.
-/

abbrev B10GMarkTriple := Fin 26 × Fin 26 × Fin 26

def b10GMarkTriples : List B10GMarkTriple := [
  (0, 0, 0), (1, 1, 0), (1, 0, 1), (2, 2, 2), (3, 3, 2), (4, 4, 2),
  (3, 2, 3), (4, 2, 4), (3, 4, 3), (3, 3, 4), (5, 5, 5), (6, 6, 6),
  (1, 1, 5), (3, 3, 6), (1, 5, 1), (3, 6, 3), (3, 3, 5), (3, 3, 1),
  (3, 3, 3), (4, 4, 6), (1, 1, 1), (4, 4, 5), (3, 5, 3), (3, 1, 3),
  (4, 6, 4), (4, 5, 4), (1, 4, 1), (1, 1, 4), (7, 7, 7), (3, 3, 7),
  (3, 7, 3), (8, 8, 8), (3, 3, 8), (1, 1, 8), (3, 8, 3), (1, 8, 1),
  (9, 9, 9), (10, 10, 10), (11, 11, 11), (1, 1, 10), (3, 3, 11),
  (1, 10, 1), (3, 11, 3), (12, 12, 12), (3, 3, 12), (13, 13, 8),
  (1, 1, 12), (3, 12, 3), (13, 8, 13), (1, 12, 1), (3, 13, 3), (3, 3, 13),
  (14, 14, 14), (4, 4, 7), (3, 3, 9), (1, 1, 9), (3, 3, 14), (3, 3, 10),
  (4, 7, 4), (3, 9, 3), (1, 9, 1), (3, 14, 3), (3, 10, 3), (4, 4, 11),
  (4, 4, 12), (1, 1, 13), (1, 1, 14), (4, 4, 4), (4, 11, 4), (4, 12, 4),
  (1, 13, 1), (1, 14, 1), (15, 15, 15), (16, 16, 16), (1, 1, 15),
  (3, 3, 16), (1, 15, 1), (3, 16, 3), (17, 17, 17), (3, 3, 17),
  (18, 18, 9), (1, 1, 17), (3, 17, 3), (18, 9, 18), (1, 17, 1),
  (3, 18, 3), (3, 3, 18), (1, 18, 1), (1, 1, 18), (3, 3, 15), (3, 15, 3),
  (4, 4, 16), (4, 16, 4), (19, 19, 19), (3, 3, 19), (3, 19, 3), (20, 20, 20),
  (21, 21, 21), (1, 1, 20), (3, 3, 21), (1, 20, 1), (3, 21, 3),
  (22, 22, 22), (3, 3, 22), (1, 1, 22), (3, 22, 3), (1, 22, 1),
  (3, 3, 20), (3, 20, 3), (4, 4, 17), (4, 17, 4), (4, 4, 21), (4, 4, 22),
  (13, 13, 13), (18, 18, 18), (4, 21, 4), (4, 22, 4), (23, 23, 23),
  (3, 3, 23), (1, 1, 23), (3, 23, 3), (1, 23, 1), (24, 24, 24),
  (3, 3, 24), (1, 1, 24), (3, 24, 3), (1, 24, 1), (18, 18, 14),
  (18, 14, 18), (4, 4, 24), (4, 24, 4), (25, 25, 19), (25, 19, 25),
  (3, 25, 3), (3, 3, 25), (25, 25, 25)
]

def b10GMarkAt (i : Fin 136) : B10GMarkTriple := b10GMarkTriples.getD i.val (0, 0, 0)

def b10GMarkOp (x y : B10GMarkTriple) : B10GMarkTriple :=
  (gOp x.1 y.1, gOp x.2.1 y.2.1, gOp x.2.2 y.2.2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_g_mark_table_length : b10GMarkTriples.length = 136 := by
  native_decide +revert

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_g_mark_table_closed (i j : Fin 136) :
    ∃ k : Fin 136, b10GMarkAt k = b10GMarkOp (b10GMarkAt i) (b10GMarkAt j) := by
  native_decide +revert

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_g_mark_table_independent (i : Fin 136) :
    gAccept (b10GMarkAt i).1 ↔
      gAccept (b10GMarkAt i).2.1 ∧ gAccept (b10GMarkAt i).2.2 := by
  native_decide +revert

inductive B10TwoGroupState : B10GMarkTriple → Prop where
  | s : B10TwoGroupState (0, 0, 0)
  | first : B10TwoGroupState (1, 1, 0)
  | second : B10TwoGroupState (1, 0, 1)
  | app {l r : B10GMarkTriple} : B10TwoGroupState l →
      B10TwoGroupState r → B10TwoGroupState (b10GMarkOp l r)

theorem b10_two_group_states_in_table {q : B10GMarkTriple}
    (h : B10TwoGroupState q) : ∃ i : Fin 136, b10GMarkAt i = q := by
  induction h with
  | s => exact ⟨0, by native_decide⟩
  | first => exact ⟨1, by native_decide⟩
  | second => exact ⟨2, by native_decide⟩
  | app hl hr ihl ihr =>
      rcases ihl with ⟨i, rfl⟩
      rcases ihr with ⟨j, rfl⟩
      rcases b10_g_mark_table_closed i j with ⟨k, hk⟩
      exact ⟨k, hk⟩

theorem b10_two_group_mark_independence {q : B10GMarkTriple}
    (h : B10TwoGroupState q) :
    gAccept q.1 ↔ gAccept q.2.1 ∧ gAccept q.2.2 := by
  rcases b10_two_group_states_in_table h with ⟨i, rfl⟩
  exact b10_g_mark_table_independent i

/-- Evaluate a template after retaining exactly the hole labels selected by
`keep`. The hole-free leaf is state 0 and every retained inert mark is state 1. -/
def b10ProjectOriginMap (keep : ℕ → Bool) : Template → Template
  | .s => .s
  | .hole i => if keep i then .hole 0 else .s
  | .app l r => .app (b10ProjectOriginMap keep l) (b10ProjectOriginMap keep r)

def b10MarkedEval (keep : ℕ → Bool) : Template → Fin 26
  | .s => 0
  | .hole i => if keep i then 1 else 0
  | .app l r => gOp (b10MarkedEval keep l) (b10MarkedEval keep r)

theorem b10_marked_eval_eq_symbolicEval (keep : ℕ → Bool) (t : Template) :
    b10MarkedEval keep t =
      symbolicEval 0 1 gOp (b10ProjectOriginMap keep t) := by
  induction t with
  | s => rfl
  | hole i =>
      simp only [b10MarkedEval, b10ProjectOriginMap]
      split <;> rfl
  | app l r ihl ihr => simp [b10MarkedEval, b10ProjectOriginMap,
      symbolicEval, ihl, ihr]

def b10TwoGroupEval (groupA : ℕ → Bool) (t : Template) : B10GMarkTriple :=
  (b10MarkedEval (fun _ => true) t,
    b10MarkedEval groupA t,
    b10MarkedEval (fun i => !groupA i) t)

theorem b10_two_group_eval_invariant (groupA : ℕ → Bool) (t : Template) :
    B10TwoGroupState (b10TwoGroupEval groupA t) := by
  induction t with
  | s => exact B10TwoGroupState.s
  | hole i =>
      simp only [b10TwoGroupEval]
      cases h : groupA i
      · simpa [b10MarkedEval, h] using B10TwoGroupState.second
      · simpa [b10MarkedEval, h] using B10TwoGroupState.first
  | app l r ihl ihr =>
      change B10TwoGroupState
        (b10GMarkOp (b10TwoGroupEval groupA l) (b10TwoGroupEval groupA r))
      exact B10TwoGroupState.app ihl ihr

theorem b10_two_group_eval_independence (groupA : ℕ → Bool) (t : Template) :
    gAccept (b10TwoGroupEval groupA t).1 ↔
      gAccept (b10TwoGroupEval groupA t).2.1 ∧
        gAccept (b10TwoGroupEval groupA t).2.2 :=
  b10_two_group_mark_independence (b10_two_group_eval_invariant groupA t)

theorem b10_two_group_projection_independence
    (groupA : ℕ → Bool) (t : Template) :
    gAccept (symbolicEval 0 1 gOp (b10ProjectOriginMap (fun _ => true) t)) ↔
      gAccept (symbolicEval 0 1 gOp (b10ProjectOriginMap groupA t)) ∧
      gAccept (symbolicEval 0 1 gOp
        (b10ProjectOriginMap (fun i => !groupA i) t)) := by
  simpa [b10TwoGroupEval, b10_marked_eval_eq_symbolicEval] using
    b10_two_group_eval_independence groupA t

#print axioms b10_two_group_eval_invariant
#print axioms b10_marked_eval_eq_symbolicEval
#print axioms b10_two_group_eval_independence
#print axioms b10_two_group_projection_independence

#print axioms b10_erase_holes_eval
#print axioms b10_project_origin_preserves_step
#print axioms b10_project_origin_preserves_steps
#print axioms b10_project_origin_lift_step
#print axioms b10_project_origin_lift_steps
#print axioms b10_projected_path_lifts_from_protected
#print axioms b10_eventually_projects
#print axioms b10_single_mark_states_exact
#print axioms b10_single_mark_acceptance_exact
#print axioms b10_single_mark_product_state_finite
#print axioms b10_g_mark_table_closed
#print axioms b10_g_mark_table_independent
#print axioms b10_two_group_states_in_table
#print axioms b10_two_group_mark_independence

end Lemora.PureS
