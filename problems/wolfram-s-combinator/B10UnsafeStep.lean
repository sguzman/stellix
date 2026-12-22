import Foundation

namespace Lemora.PureS

/-! A local proof kernel for the first-dangerous-event condition in N-R198.
From a safe one-hole source, a single symbolic S contraction creates an
unsafe term exactly when its contracted redex uses the hole as its first or
second argument. This records the actual derivation path, including context
steps; it does not assert that any such event is reachable from the N-R190
projections. -/

inductive B10DangerousStep : {a b : Template} → SymbolicStep a b → Prop where
  | rootFirst (x y z : Template) (hx : isHole x) :
      B10DangerousStep (SymbolicStep.root x y z)
  | rootSecond (x y z : Template) (hy : isHole y) :
      B10DangerousStep (SymbolicStep.root x y z)
  | left {a b : Template} {h : SymbolicStep a b} (r : Template) :
      B10DangerousStep h → B10DangerousStep (SymbolicStep.left r h)
  | right (l : Template) {a b : Template} {h : SymbolicStep a b} :
      B10DangerousStep h → B10DangerousStep (SymbolicStep.right l h)

private theorem b10_symbolic_target_not_hole {a b : Template}
    (hstep : SymbolicStep a b) : ¬ isHole b := by
  cases hstep <;> simp [isHole]

theorem b10_dangerous_step_unsafe {a b : Template}
    {hstep : SymbolicStep a b} (hdanger : B10DangerousStep hstep) :
    Unsafe b := by
  induction hdanger with
  | rootFirst x y z hx =>
      cases x with
      | s => cases hx
      | hole i => simp [Unsafe, isHole]
      | app l r => cases hx
  | rootSecond x y z hy =>
      cases y with
      | s => cases hy
      | hole i => simp [Unsafe, isHole]
      | app l r => cases hy
  | left r h ih =>
      simp only [Unsafe]
      exact Or.inr (Or.inl ih)
  | right l h ih =>
      simp only [Unsafe]
      exact Or.inr (Or.inr ih)

theorem b10_unsafe_after_step_iff {source target : Template}
    (hstep : SymbolicStep source target) (hsafe : ¬ Unsafe source) :
    Unsafe target ↔ B10DangerousStep hstep := by
  induction hstep with
  | root x y z =>
      have hx : ¬ Unsafe x := by
        intro h
        apply hsafe
        simp [Unsafe, isHole, h]
      have hy : ¬ Unsafe y := by
        intro h
        apply hsafe
        simp [Unsafe, isHole, h]
      have hz : ¬ Unsafe z := by
        intro h
        apply hsafe
        simp [Unsafe, isHole, h]
      have htarget :
          Unsafe (.app (.app x z) (.app y z)) ↔ isHole x ∨ isHole y := by
        simp [Unsafe, isHole, hx, hy, hz]
      constructor
      · intro hbad
        rcases htarget.mp hbad with hx | hy
        · exact B10DangerousStep.rootFirst x y z hx
        · exact B10DangerousStep.rootSecond x y z hy
      · intro hdanger
        exact b10_dangerous_step_unsafe hdanger
  | left r hstep ih =>
      rename_i childSource childTarget
      have hsafeLeft : ¬ Unsafe childSource := by
        intro h
        apply hsafe
        simp [Unsafe, isHole, h]
      have hsafeRight : ¬ Unsafe r := by
        intro h
        apply hsafe
        simp [Unsafe, isHole, h]
      have hnotHole : ¬ isHole childTarget :=
        b10_symbolic_target_not_hole hstep
      have htarget :
          Unsafe (.app childTarget r) ↔ Unsafe childTarget := by
        simp [Unsafe, hnotHole, hsafeRight]
      constructor
      · intro hbad
        exact B10DangerousStep.left r ((ih hsafeLeft).mp (htarget.mp hbad))
      · intro hdanger
        exact b10_dangerous_step_unsafe hdanger
  | right l hstep ih =>
      rename_i childSource childTarget
      have hsafeLeft : ¬ Unsafe l := by
        intro h
        apply hsafe
        simp [Unsafe, isHole, h]
      have hsafeRight : ¬ Unsafe childSource := by
        intro h
        apply hsafe
        simp [Unsafe, isHole, h]
      have hnotHole : ¬ isHole l := by
        intro h
        apply hsafe
        simp [Unsafe, h]
      have htarget :
          Unsafe (.app l childTarget) ↔ Unsafe childTarget := by
        simp [Unsafe, hnotHole, hsafeLeft]
      constructor
      · intro hbad
        exact B10DangerousStep.right l ((ih hsafeRight).mp (htarget.mp hbad))
      · intro hdanger
        exact b10_dangerous_step_unsafe hdanger

theorem b10_protected_step_not_dangerous {a b : Template}
    (hprotected : PermanentlyProtected a) (hstep : SymbolicStep a b) :
    ¬ B10DangerousStep hstep := by
  have hsafeA : ¬ Unsafe a := hprotected a (SymbolicSteps.refl a)
  have hsafeB : ¬ Unsafe b :=
    hprotected b (SymbolicSteps.next hstep (SymbolicSteps.refl b))
  intro hdanger
  exact hsafeB ((b10_unsafe_after_step_iff hstep hsafeA).mpr hdanger)

#print axioms b10_unsafe_after_step_iff
#print axioms b10_dangerous_step_unsafe
#print axioms b10_protected_step_not_dangerous

end Lemora.PureS
