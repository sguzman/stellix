import Foundation

namespace Lemora.PureS

open Term

/-- The exact pure-S state closure computed from the F3 table. -/
def f3PureContextPureStates : Finset (Fin 23) :=
  {0, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12}

/-- Abstract states reached by placing one F3 seed in an arbitrary pure
    one-hole context. -/
def f3PureContextStates (q : Fin 23) : Prop :=
  q = 3 ∨ q = 16 ∨ q = 20

theorem f3PureContextPureStates_closed :
    ∀ (x y : Fin 23), x ∈ f3PureContextPureStates →
      y ∈ f3PureContextPureStates → f3Op x y ∈ f3PureContextPureStates := by
  decide

theorem f3PureContext_left_closed :
    ∀ (x y : Fin 23), f3PureContextStates x →
      y ∈ f3PureContextPureStates → f3PureContextStates (f3Op x y) := by
  decide

theorem f3PureContext_right_closed :
    ∀ (x y : Fin 23), f3PureContextStates x →
      y ∈ f3PureContextPureStates → f3PureContextStates (f3Op y x) := by
  decide

theorem f3PureContext_pure_eval (t : Term) :
    eval 0 f3Op t ∈ f3PureContextPureStates := by
  induction t with
  | s => decide
  | app l r ihl ihr =>
      exact f3PureContextPureStates_closed _ _ ihl ihr

def f3PureContextTemplate (t : Term) : Template :=
  match t with
  | .s => .s
  | .app l r => .app (f3PureContextTemplate l) (f3PureContextTemplate r)

theorem f3PureContextTemplate_eval (t : Term) :
    symbolicEval 0 1 f3Op (f3PureContextTemplate t) = eval 0 f3Op t := by
  induction t with
  | s => rfl
  | app l r ihl ihr =>
      simp [f3PureContextTemplate, symbolicEval, eval, ihl, ihr]

inductive F3PureOneHoleContext where
  | hole
  | appLeft (context : F3PureOneHoleContext) (right : Term)
  | appRight (left : Term) (context : F3PureOneHoleContext)

def f3PlugPureContext : F3PureOneHoleContext → Template
  | .hole => f3Seed
  | .appLeft context right =>
      .app (f3PlugPureContext context) (f3PureContextTemplate right)
  | .appRight left context =>
      .app (f3PureContextTemplate left) (f3PlugPureContext context)

theorem f3PureOneHoleContext_eval (context : F3PureOneHoleContext) :
    f3PureContextStates
      (symbolicEval 0 1 f3Op (f3PlugPureContext context)) := by
  induction context with
  | hole => decide
  | appLeft context right ih =>
      simp only [f3PlugPureContext, symbolicEval]
      apply f3PureContext_left_closed
      · exact ih
      · rw [f3PureContextTemplate_eval]
        exact f3PureContext_pure_eval right
  | appRight left context ih =>
      simp only [f3PlugPureContext, symbolicEval]
      apply f3PureContext_right_closed
      · exact ih
      · rw [f3PureContextTemplate_eval]
        exact f3PureContext_pure_eval left

theorem gOp_state_three_right (q : Fin 26) : gOp 3 q = 3 := by
  decide

theorem gOp_state_three_left (q : Fin 26) : gOp q 3 = 3 := by
  decide

/-- The rejected G state 3 is absorbing in either application position. Thus
every pure one-hole context of f3Seed is itself rejected by the fixed G table;
this says nothing about its future descendants. -/
theorem f3PureOneHoleContext_g_state (context : F3PureOneHoleContext) :
    symbolicEval 0 1 gOp (f3PlugPureContext context) = 3 := by
  induction context with
  | hole => decide
  | appLeft context right ih =>
      simp only [f3PlugPureContext, symbolicEval, ih]
      exact gOp_state_three_right _
  | appRight left context ih =>
      simp only [f3PlugPureContext, symbolicEval, ih]
      exact gOp_state_three_left _

theorem f3PureOneHoleContext_not_g (context : F3PureOneHoleContext) :
    ¬ gAccept (symbolicEval 0 1 gOp (f3PlugPureContext context)) := by
  rw [f3PureOneHoleContext_g_state]
  decide

/-- F3 core membership is preserved along every symbolic rewrite and excludes
    the fixed G language. This generalizes the seed-only exclusion. -/
theorem f3_core_source_no_g_descendant {t u : Template}
    (hcore : f3Core (symbolicEval 0 1 f3Op t))
    (hsteps : SymbolicSteps t u) :
    ¬ gAccept (symbolicEval 0 1 gOp u) := by
  have hu := f3_core_steps hsteps hcore
  rw [← exclusion_project_f_eval u] at hu
  rw [← exclusion_project_eval u]
  exact exclusion_disjoint _ hu

/-- Any pure-context predecessor witness for F3 must start in the sole
    context state outside the F3 rewrite core. -/
theorem f3_pure_context_predecessor_starts_in_three
    (context : F3PureOneHoleContext)
    (hpred : ∃ u, SymbolicSteps (f3PlugPureContext context) u ∧
      gAccept (symbolicEval 0 1 gOp u)) :
    symbolicEval 0 1 f3Op (f3PlugPureContext context) = 3 := by
  have hstate := f3PureOneHoleContext_eval context
  rcases hstate with h3 | h16 | h20
  · exact h3
  · rcases hpred with ⟨u, hsteps, hacc⟩
    have hcore : f3Core
        (symbolicEval 0 1 f3Op (f3PlugPureContext context)) := by
      rw [h16]
      decide
    exact False.elim ((f3_core_source_no_g_descendant hcore hsteps) hacc)
  · rcases hpred with ⟨u, hsteps, hacc⟩
    have hcore : f3Core
        (symbolicEval 0 1 f3Op (f3PlugPureContext context)) := by
      rw [h20]
      decide
    exact False.elim ((f3_core_source_no_g_descendant hcore hsteps) hacc)

#print axioms f3PureContextPureStates_closed
#print axioms f3PureContext_left_closed
#print axioms f3PureContext_right_closed
#print axioms f3PureOneHoleContext_eval
#print axioms gOp_state_three_right
#print axioms gOp_state_three_left
#print axioms f3PureOneHoleContext_g_state
#print axioms f3PureOneHoleContext_not_g
#print axioms f3_core_source_no_g_descendant
#print axioms f3_pure_context_predecessor_starts_in_three

end Lemora.PureS
