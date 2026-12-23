import B10N190Factors

/-! Candidate Lean formalization of the N-R183 third-slot shell invariant.
The pinned checker has not reached this source yet: Lake and direct Lean
startup failed to create a runtime thread under the unchanged resource cap.
The declarations below are therefore an unverified draft, not kernel evidence.
-/

namespace Lemora.PureS

private def b10FourSlot (a b c d : Template) : Template :=
  .app (.app (.app (.app .s a) b) c) d

private def b10ThirdHoleShell (t : Template) : Prop :=
  ∃ a b c d,
    t = b10FourSlot a b c d ∧
      b10HoleCount a = 0 ∧ b10HoleCount b = 0 ∧
      b10HoleCount c = 1 ∧ b10HoleCount d = 0

private theorem b10_hole_count_step_mono {a b : Template}
    (h : SymbolicStep a b) : b10HoleCount a ≤ b10HoleCount b := by
  induction h with
  | root x y z => simp [b10HoleCount] <;> omega
  | left r hs ih => simp [b10HoleCount] at * <;> omega
  | right l hs ih => simp [b10HoleCount] at * <;> omega

private theorem b10_hole_count_steps_mono {a b : Template}
    (h : SymbolicSteps a b) : b10HoleCount a ≤ b10HoleCount b := by
  induction h with
  | refl _ => exact le_rfl
  | next hs ht ih => exact le_trans (b10_hole_count_step_mono hs) ih

private theorem b10_step_one_s_argument {a u : Template}
    (h : SymbolicStep (.app .s a) u) :
    ∃ a', u = .app .s a' ∧ SymbolicStep a a' := by
  cases h with
  | right _ hs => exact ⟨_, rfl, hs⟩

private theorem b10_step_two_s_arguments {a b u : Template}
    (h : SymbolicStep (.app (.app .s a) b) u) :
    (∃ a', u = .app (.app .s a') b ∧ SymbolicStep a a') ∨
      (∃ b', u = .app (.app .s a) b' ∧ SymbolicStep b b') := by
  cases h with
  | left _ hs =>
      obtain ⟨a', hu, ha⟩ := b10_step_one_s_argument hs
      exact Or.inl ⟨a', by rw [hu], ha⟩
  | right _ hs => exact Or.inr ⟨_, rfl, hs⟩

private theorem b10_step_three_s_arguments {a b c u : Template}
    (h : SymbolicStep (.app (.app (.app .s a) b) c) u) :
    (∃ a', u = .app (.app (.app .s a') b) c ∧ SymbolicStep a a') ∨
      (∃ b', u = .app (.app (.app .s a) b') c ∧ SymbolicStep b b') ∨
      (∃ c', u = .app (.app (.app .s a) b) c' ∧ SymbolicStep c c') ∨
      u = .app (.app a c) (.app b c) := by
  cases h with
  | root x y z => exact Or.inr (Or.inr (Or.inr rfl))
  | left _ hs =>
      rcases b10_step_two_s_arguments hs with h | h
      · rcases h with ⟨a', hu, ha⟩
        exact Or.inl ⟨a', by rw [hu], ha⟩
      · rcases h with ⟨b', hu, hb⟩
        exact Or.inr (Or.inl ⟨b', by rw [hu], hb⟩)
  | right _ hs => exact Or.inr (Or.inr (Or.inl ⟨_, rfl, hs⟩))

private theorem b10_step_four_slots {a b c d u : Template}
    (h : SymbolicStep (b10FourSlot a b c d) u) :
    (∃ a', u = b10FourSlot a' b c d ∧ SymbolicStep a a') ∨
      (∃ b', u = b10FourSlot a b' c d ∧ SymbolicStep b b') ∨
      (∃ c', u = b10FourSlot a b c' d ∧ SymbolicStep c c') ∨
      u = .app (.app a c) (.app b c) d ∨
      (∃ d', u = b10FourSlot a b c d' ∧ SymbolicStep d d') := by
  cases h with
  | left _ hs =>
      rcases b10_step_three_s_arguments hs with h | h | h | h
      · rcases h with ⟨a', hu, ha⟩
        exact Or.inl ⟨a', by dsimp [b10FourSlot]; rw [hu], ha⟩
      · rcases h with ⟨b', hu, hb⟩
        exact Or.inr (Or.inl ⟨b', by dsimp [b10FourSlot]; rw [hu], hb⟩)
      · rcases h with ⟨c', hu, hc⟩
        exact Or.inr (Or.inr (Or.inl ⟨c', by dsimp [b10FourSlot]; rw [hu], hc⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (by simpa [b10FourSlot] using h))))
  | right _ hs => exact Or.inr (Or.inr (Or.inr (Or.inr ⟨_, rfl, hs⟩)))

private theorem b10_third_hole_shell_count_one {t : Template}
    (h : b10ThirdHoleShell t) : b10HoleCount t = 1 := by
  rcases h with ⟨a, b, c, d, rfl, ha, hb, hc, hd⟩
  simp [b10FourSlot, b10HoleCount, ha, hb, hc, hd]

private theorem b10_third_hole_shell_step {t u : Template}
    (ht : b10ThirdHoleShell t) (hs : SymbolicStep t u)
    (hu : b10HoleCount u = 1) : b10ThirdHoleShell u := by
  rcases ht with ⟨a, b, c, d, rfl, ha, hb, hc, hd⟩
  rcases b10_step_four_slots hs with h | h | h | h | h
  · rcases h with ⟨a', heq, hstep⟩
    have ha' : b10HoleCount a' = 0 := by
      rw [heq, b10FourSlot, b10HoleCount, ha, hb, hc, hd] at hu
      omega
    exact ⟨a', b, c, d, heq, ha', hb, hc, hd⟩
  · rcases h with ⟨b', heq, hstep⟩
    have hb' : b10HoleCount b' = 0 := by
      rw [heq, b10FourSlot, b10HoleCount, ha, hb, hc, hd] at hu
      omega
    exact ⟨a, b', c, d, heq, ha, hb', hc, hd⟩
  · rcases h with ⟨c', heq, hstep⟩
    have hc' : b10HoleCount c' = 1 := by
      rw [heq, b10FourSlot, b10HoleCount, ha, hb, hd] at hu
      omega
    exact ⟨a, b, c', d, heq, ha, hb, hc', hd⟩
  · have : 2 = 1 := by
      rw [h, b10HoleCount, ha, hb, hc, hd] at hu
      simpa [b10HoleCount] using hu
    omega
  · rcases h with ⟨d', heq, hstep⟩
    have hd' : b10HoleCount d' = 0 := by
      rw [heq, b10FourSlot, b10HoleCount, ha, hb, hc, hd] at hu
      omega
    exact ⟨a, b, c, d', heq, ha, hb, hc, hd'⟩

theorem b10_third_hole_shell_preserved {t u : Template}
    (ht : b10ThirdHoleShell t) (hsteps : SymbolicSteps t u)
    (hu : b10HoleCount u = 1) : b10ThirdHoleShell u := by
  induction hsteps generalizing ht hu with
  | refl _ => exact ht
  | @next a b c hs htail ih =>
      have ha := b10_third_hole_shell_count_one ht
      have hab := b10_hole_count_step_mono hs
      have hbc := b10_hole_count_steps_mono htail
      have hb : b10HoleCount b = 1 := by omega
      exact ih (b10_third_hole_shell_step ht hs hb) hu

theorem b10_n190_third_projection_is_third_hole_shell :
    b10ThirdHoleShell b10N190ThirdProjection := by
  refine ⟨.s, b10EraseHoles f3D, .app .s f3D, .s, ?_, ?_, ?_, ?_, ?_⟩
  · rfl
  · rfl
  · exact b10_hole_count_erasure f3D
  · simp [b10HoleCount, f3D, f3P, f3A]
  · rfl

theorem b10_n190_third_one_hole_endpoints_keep_shell {u : Template}
    (hsteps : SymbolicSteps b10N190ThirdProjection u)
    (hu : b10HoleCount u = 1) : b10ThirdHoleShell u := by
  exact b10_third_hole_shell_preserved
    b10_n190_third_projection_is_third_hole_shell hsteps hu

#print axioms b10_n190_third_projection_is_third_hole_shell
#print axioms b10_n190_third_one_hole_endpoints_keep_shell

end Lemora.PureS
