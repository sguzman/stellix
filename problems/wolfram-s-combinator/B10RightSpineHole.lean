/-! Unverified draft: pinned Lean runtime loading is blocked under the current cap.
See B10_SINGLE_MARK.md, N-R161 for the exact verification status. -/
import B10SingleMark

namespace Lemora.PureS

/-- A template has its unique hole on its all-right path. -/
def b10HoleOnRightSpine : Template → Prop
  | .s => False
  | .hole _ => True
  | .app l r => b10HoleCount l = 0 ∧ b10HoleOnRightSpine r

theorem b10RightSpine_holeCount {t : Template}
    (h : b10HoleOnRightSpine t) : b10HoleCount t = 1 := by
  induction t with
  | s => simp [b10HoleOnRightSpine] at h
  | hole i => simp [b10HoleCount]
  | app l r ih =>
      simp only [b10HoleOnRightSpine] at h
      rcases h with ⟨hl, hr⟩
      simp [b10HoleCount, hl, ih hr]

theorem b10HoleCount_step_mono {a b : Template}
    (h : SymbolicStep a b) : b10HoleCount a ≤ b10HoleCount b := by
  induction h with
  | root x y z => simp [b10HoleCount]; omega
  | left r hstep ih => simp [b10HoleCount]; omega
  | right l hstep ih => simp [b10HoleCount]; omega

theorem b10HoleCount_steps_mono {a b : Template}
    (h : SymbolicSteps a b) : b10HoleCount a ≤ b10HoleCount b := by
  induction h with
  | refl t => exact le_rfl
  | next hstep htail ih =>
      exact le_trans (b10HoleCount_step_mono hstep) ih

theorem b10RightSpine_step {a b : Template}
    (h : SymbolicStep a b)
    (ha : b10HoleCount a = 1) (hb : b10HoleCount b = 1)
    (hr : b10HoleOnRightSpine a) : b10HoleOnRightSpine b := by
  induction h with
  | root x y z =>
      simp only [b10HoleOnRightSpine] at hr
      have hz := b10RightSpine_holeCount hr.2
      have hleft := hr.1
      simp only [b10HoleCount] at hleft hb
      omega
  | left r hstep ih =>
      simp only [b10HoleOnRightSpine] at hr ⊢
      have hrCount := b10RightSpine_holeCount hr.2
      simp only [b10HoleCount] at hb
      exact ⟨by omega, hr.2⟩
  | right l hstep ih =>
      simp only [b10HoleOnRightSpine] at hr ⊢
      have hl := hr.1
      have ha' : b10HoleCount _ = 1 := by
        simp only [b10HoleCount] at ha
        omega
      have hb' : b10HoleCount _ = 1 := by
        simp only [b10HoleCount] at hb
        omega
      exact ⟨hl, ih ha' hb' hr.2⟩

theorem b10RightSpine_steps {a b : Template}
    (h : SymbolicSteps a b)
    (ha : b10HoleCount a = 1) (hb : b10HoleCount b = 1)
    (hr : b10HoleOnRightSpine a) : b10HoleOnRightSpine b := by
  induction h generalizing ha hb hr with
  | refl t => exact hr
  | next hstep htail ih =>
      have hfirst := b10HoleCount_step_mono hstep
      have htailMono := b10HoleCount_steps_mono htail
      have hmid : b10HoleCount _ = 1 := by omega
      exact ih hmid hb (b10RightSpine_step hstep ha hmid hr)

theorem b10RightSpine_no_off_spine_path {a b : Template}
    (h : SymbolicSteps a b)
    (ha : b10HoleCount a = 1) (hb : b10HoleCount b = 1)
    (hr : b10HoleOnRightSpine a)
    (hnot : ¬ b10HoleOnRightSpine b) : False := by
  exact hnot (b10RightSpine_steps h ha hb hr)

theorem b10_f3Seed_rightSpine : b10HoleOnRightSpine f3Seed := by
  simp [b10HoleOnRightSpine, b10HoleCount, f3Seed, f3D, f3P, f3A]

theorem b10_f3Seed_has_one_hole : b10HoleCount f3Seed = 1 :=
  b10_f3_seed_one_hole

#print axioms b10RightSpine_holeCount
#print axioms b10HoleCount_step_mono
#print axioms b10HoleCount_steps_mono
#print axioms b10RightSpine_step
#print axioms b10RightSpine_steps
#print axioms b10RightSpine_no_off_spine_path
#print axioms b10_f3Seed_rightSpine

end Lemora.PureS
