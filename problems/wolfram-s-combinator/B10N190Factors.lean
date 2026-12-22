import B10SingleMark

namespace Lemora.PureS

private theorem b10_erase_symbolic_steps {a b : Template}
    (h : SymbolicSteps a b) :
    Steps (eraseTemplate a) (eraseTemplate b) := by
  induction h with
  | refl t => exact Steps.refl _
  | next hstep htail ih =>
      exact Steps.next (erase_symbolic_step hstep) ih

private theorem b10_steps_depth_nondecreasing_at_equal_size {a b : Term}
    (h : Steps a b) :
    leaves a = leaves b → depthSum b ≤ depthSum a := by
  induction h with
  | refl t => intro _; exact le_rfl
  | @next a b c hstep htail ih =>
      intro he
      have hfirstLeaves := step_leaves_mono hstep
      have htailLeaves := steps_leaves_mono htail
      have hfirstEq : leaves a = leaves b := by omega
      have htailEq : leaves b = leaves c := by omega
      have hfirstDepth := equal_size_depth_decreases hstep hfirstEq
      have htailDepth := ih htailEq
      omega

/-- A positive contextual S path cannot return to its exact marked template.
    Erasing holes maps it to an S-term path; equal endpoint leaf counts force
    every step to preserve size, while each such step strictly lowers
    `depthSum`. -/
theorem b10_symbolic_no_nonempty_cycle {t u : Template}
    (hstep : SymbolicStep t u) (hreturn : SymbolicSteps u t) : False := by
  have hfirst := erase_symbolic_step hstep
  have htail := b10_erase_symbolic_steps hreturn
  have hfirstLeaves := step_leaves_mono hfirst
  have htailLeaves := steps_leaves_mono htail
  have heq : leaves (eraseTemplate t) = leaves (eraseTemplate u) := by omega
  have hfirstDepth := equal_size_depth_decreases hfirst heq
  have htailDepth := b10_steps_depth_nondecreasing_at_equal_size htail heq.symm
  exact (Nat.not_lt_of_ge htailDepth) hfirstDepth

/-! Exact Lean packaging of the two one-hole factors identified in N-R190.
The result applies the existing occurrence-projection theorem to the exact
contractum; it does not classify either predecessor factor. -/

def b10N190Source : Template := .app f3Seed .s

def b10N190Contractum : Template :=
  .app
    (.app
      (.app (.app .s .s) f3D)
      (.app .s f3D))
    .s

def b10N190SecondProjection : Template :=
  .app
    (.app
      (.app (.app .s .s) f3D)
      (.app .s (b10EraseHoles f3D)))
    .s

def b10N190ThirdProjection : Template :=
  .app
    (.app
      (.app (.app .s .s) (b10EraseHoles f3D))
      (.app .s f3D))
    .s

/-! The third-slot factor has an S redex at its first left-spine position. Its
contractum duplicates the marked third argument, producing two one-hole
occurrence projections. -/

def b10N190ThirdContractum : Template :=
  .app
    (.app
      (.app .s (.app .s f3D))
      (.app (b10EraseHoles f3D) (.app .s f3D)))
    .s

def b10N190ThirdLeftProjection : Template :=
  .app
    (.app
      (.app .s (.app .s f3D))
      (.app (b10EraseHoles f3D)
        (.app .s (b10EraseHoles f3D))))
    .s

def b10N190ThirdRightProjection : Template :=
  .app
    (.app
      (.app .s (.app .s (b10EraseHoles f3D)))
      (.app (b10EraseHoles f3D) (.app .s f3D)))
    .s

def b10N190ThirdLeftNext : Template :=
  .app
    (.app (.app .s f3D) .s)
    (.app
      (.app (b10EraseHoles f3D)
        (.app .s (b10EraseHoles f3D)))
      .s)

def b10N190ThirdRightNext : Template :=
  .app
    (.app (.app .s (b10EraseHoles f3D)) .s)
    (.app (.app (b10EraseHoles f3D) (.app .s f3D)) .s)

/-! The second factor has one marked occurrence in its second redex slot.
Its left-spine contraction leaves exactly one occurrence projection, so this
factor has a unary predecessor recurrence rather than the third factor's
two-branch recurrence. -/

def b10N190SecondContractum : Template :=
  .app
    (.app
      (.app .s (.app .s (b10EraseHoles f3D)))
      (.app f3D (.app .s (b10EraseHoles f3D))))
    .s

theorem b10_n190_source_step :
    SymbolicStep b10N190Source b10N190Contractum := by
  simpa [b10N190Source, b10N190Contractum, f3Seed] using
    (SymbolicStep.left .s (SymbolicStep.root (.app .s .s) .s f3D))

theorem b10_n190_projection_shapes :
    b10SingleHoleProjections b10N190Contractum =
      [b10N190SecondProjection, b10N190ThirdProjection] := by
  simp [b10SingleHoleProjections, b10N190Contractum,
    b10N190SecondProjection, b10N190ThirdProjection, b10EraseHoles,
    f3D, f3P, f3A]

theorem b10_n190_predecessor_factors :
    b10GPredecessor b10N190Source ↔
      b10GPredecessor b10N190SecondProjection ∧
        b10GPredecessor b10N190ThirdProjection := by
  rw [b10_g_predecessor_step_iff b10_n190_source_step]
  rw [b10_g_predecessor_iff_all_occurrence_projections_any]
  rw [b10_n190_projection_shapes]
  simp

theorem b10_n190_third_projection_step :
    SymbolicStep b10N190ThirdProjection b10N190ThirdContractum := by
  simpa [b10N190ThirdProjection, b10N190ThirdContractum] using
    (SymbolicStep.left .s
      (SymbolicStep.root .s (b10EraseHoles f3D) (.app .s f3D)))

theorem b10_n190_third_projection_shapes :
    b10SingleHoleProjections b10N190ThirdContractum =
      [b10N190ThirdLeftProjection, b10N190ThirdRightProjection] := by
  simp [b10SingleHoleProjections, b10N190ThirdContractum,
    b10N190ThirdLeftProjection, b10N190ThirdRightProjection,
    b10EraseHoles, f3D, f3P, f3A]

theorem b10_n190_third_factor_step_reduction :
    b10GPredecessor b10N190ThirdProjection ↔
      b10GPredecessor b10N190ThirdLeftProjection ∧
        b10GPredecessor b10N190ThirdRightProjection := by
  rw [b10_g_predecessor_step_iff b10_n190_third_projection_step]
  rw [b10_g_predecessor_iff_all_occurrence_projections_any]
  rw [b10_n190_third_projection_shapes]
  simp

theorem b10_n190_third_children_g_state :
    symbolicEval 0 1 gOp b10N190ThirdLeftProjection = 3 ∧
      symbolicEval 0 1 gOp b10N190ThirdRightProjection = 3 := by
  decide

theorem b10_n190_third_children_not_directly_g :
    ¬ gAccept (symbolicEval 0 1 gOp b10N190ThirdLeftProjection) ∧
      ¬ gAccept (symbolicEval 0 1 gOp b10N190ThirdRightProjection) := by
  rw [b10_n190_third_children_g_state.1,
    b10_n190_third_children_g_state.2]
  decide

theorem b10_n190_third_left_next_step :
    SymbolicStep b10N190ThirdLeftProjection b10N190ThirdLeftNext := by
  simpa [b10N190ThirdLeftProjection, b10N190ThirdLeftNext] using
    (SymbolicStep.root (.app .s f3D)
      (.app (b10EraseHoles f3D)
        (.app .s (b10EraseHoles f3D))) .s)

theorem b10_n190_third_right_next_step :
    SymbolicStep b10N190ThirdRightProjection b10N190ThirdRightNext := by
  simpa [b10N190ThirdRightProjection, b10N190ThirdRightNext] using
    (SymbolicStep.root (.app .s (b10EraseHoles f3D))
      (.app (b10EraseHoles f3D) (.app .s f3D)) .s)

theorem b10_n190_third_factor_second_split :
    b10GPredecessor b10N190ThirdProjection ↔
      b10GPredecessor b10N190ThirdLeftNext ∧
        b10GPredecessor b10N190ThirdRightNext := by
  rw [b10_n190_third_factor_step_reduction]
  rw [b10_g_predecessor_step_iff b10_n190_third_left_next_step,
    b10_g_predecessor_step_iff b10_n190_third_right_next_step]

theorem b10_n190_third_grandchildren_g_state :
    symbolicEval 0 1 gOp b10N190ThirdLeftNext = 3 ∧
      symbolicEval 0 1 gOp b10N190ThirdRightNext = 3 := by
  decide

theorem b10_n190_third_grandchildren_not_directly_g :
    ¬ gAccept (symbolicEval 0 1 gOp b10N190ThirdLeftNext) ∧
      ¬ gAccept (symbolicEval 0 1 gOp b10N190ThirdRightNext) := by
  rw [b10_n190_third_grandchildren_g_state.1,
    b10_n190_third_grandchildren_g_state.2]
  decide

theorem b10_n190_second_projection_step :
    SymbolicStep b10N190SecondProjection b10N190SecondContractum := by
  simpa [b10N190SecondProjection, b10N190SecondContractum] using
    (SymbolicStep.left .s
      (SymbolicStep.root .s f3D (.app .s (b10EraseHoles f3D))))

theorem b10_n190_second_contractum_projection_shape :
    b10SingleHoleProjections b10N190SecondContractum =
      [b10N190SecondContractum] := by
  simp [b10SingleHoleProjections, b10N190SecondContractum,
    b10EraseHoles, f3D, f3P, f3A]

theorem b10_n190_second_factor_step_reduction :
    b10GPredecessor b10N190SecondProjection ↔
      b10GPredecessor b10N190SecondContractum := by
  rw [b10_g_predecessor_step_iff b10_n190_second_projection_step]

theorem b10_n190_second_contractum_g_state :
    symbolicEval 0 1 gOp b10N190SecondContractum = 3 := by
  decide

theorem b10_n190_second_contractum_not_directly_g :
    ¬ gAccept (symbolicEval 0 1 gOp b10N190SecondContractum) := by
  rw [b10_n190_second_contractum_g_state]
  decide

#print axioms b10_n190_source_step
#print axioms b10_n190_projection_shapes
#print axioms b10_n190_predecessor_factors
#print axioms b10_n190_third_projection_step
#print axioms b10_n190_third_projection_shapes
#print axioms b10_n190_third_factor_step_reduction
#print axioms b10_n190_third_children_g_state
#print axioms b10_n190_third_children_not_directly_g
#print axioms b10_n190_third_left_next_step
#print axioms b10_n190_third_right_next_step
#print axioms b10_n190_third_factor_second_split
#print axioms b10_n190_third_grandchildren_g_state
#print axioms b10_n190_third_grandchildren_not_directly_g
#print axioms b10_n190_second_projection_step
#print axioms b10_n190_second_contractum_projection_shape
#print axioms b10_n190_second_factor_step_reduction
#print axioms b10_n190_second_contractum_g_state
#print axioms b10_n190_second_contractum_not_directly_g
#print axioms b10_symbolic_no_nonempty_cycle

end Lemora.PureS
