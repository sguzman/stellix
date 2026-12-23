import B10SingleMark

namespace Lemora.PureS

/-! Draft only: the non-LO inner redex from the third-right N-R190 factor.
The step is at address `LR` inside the outer root redex. The two occurrence
projections keep the unique origin in one copied argument each. The intended
theorem is the exact predecessor recurrence, not a classification of either
factor. The pinned checker, direct Lean 4.33.1 startup, and a one-CPU-affinity
startup diagnostic failed before producing theorem diagnostics or an
`.olean`, with `failed to create thread`; no result in this file is
kernel-verified. -/

def b10N190InnerErased : Template := b10EraseHoles f3D

def b10N190ThirdRightInnerSource : Template :=
  .app
    (.app
      (.app .s (.app .s b10N190InnerErased))
      (.app b10N190InnerErased (.app .s f3D)))
    .s

def b10N190ThirdRightInnerContractum : Template :=
  .app
    (.app
      (.app .s (.app .s b10N190InnerErased))
      (.app
        (.app f3P (.app .s f3D))
        (.app (.app .s .s) (.app .s f3D))))
    .s

def b10N190ThirdRightInnerFirstProjection : Template :=
  .app
    (.app
      (.app .s (.app .s b10N190InnerErased))
      (.app
        (.app f3P (.app .s f3D))
        (.app (.app .s .s) (.app .s b10N190InnerErased))))
    .s

def b10N190ThirdRightInnerSecondProjection : Template :=
  .app
    (.app
      (.app .s (.app .s b10N190InnerErased))
      (.app
        (.app f3P (.app .s b10N190InnerErased))
        (.app (.app .s .s) (.app .s f3D))))
    .s

theorem b10_n190_third_right_inner_step :
    SymbolicStep b10N190ThirdRightInnerSource
      b10N190ThirdRightInnerContractum := by
  simpa [b10N190ThirdRightInnerSource,
    b10N190ThirdRightInnerContractum, b10N190InnerErased,
    b10EraseHoles, f3D, f3P, f3A] using
    (SymbolicStep.left .s
      (SymbolicStep.right (.app .s (.app .s (b10EraseHoles f3D)))
        (SymbolicStep.root f3P (.app .s .s) (.app .s f3D))))

theorem b10_n190_third_right_inner_projection_shapes :
    b10SingleHoleProjections b10N190ThirdRightInnerContractum =
      [b10N190ThirdRightInnerFirstProjection,
        b10N190ThirdRightInnerSecondProjection] := by
  simp [b10SingleHoleProjections, b10N190ThirdRightInnerContractum,
    b10N190ThirdRightInnerFirstProjection,
    b10N190ThirdRightInnerSecondProjection, b10N190InnerErased,
    b10EraseHoles, f3D, f3P, f3A]

theorem b10_n190_third_right_inner_predecessor_factors :
    b10GPredecessor b10N190ThirdRightInnerSource ↔
      b10GPredecessor b10N190ThirdRightInnerFirstProjection ∧
        b10GPredecessor b10N190ThirdRightInnerSecondProjection := by
  rw [b10_g_predecessor_step_iff b10_n190_third_right_inner_step]
  rw [b10_g_predecessor_iff_all_occurrence_projections_any]
  rw [b10_n190_third_right_inner_projection_shapes]
  simp

theorem b10_n190_third_right_inner_product_states :
    symbolicEval 0 0 f3Op b10N190ThirdRightInnerFirstProjection = 3 ∧
      symbolicEval 0 0 f3Op b10N190ThirdRightInnerSecondProjection = 3 ∧
      symbolicEval 0 1 gOp b10N190ThirdRightInnerFirstProjection = 3 ∧
      symbolicEval 0 1 gOp b10N190ThirdRightInnerSecondProjection = 3 := by
  decide

theorem b10_n190_third_right_inner_not_directly_g :
    ¬ gAccept (symbolicEval 0 1 gOp
        b10N190ThirdRightInnerFirstProjection) ∧
      ¬ gAccept (symbolicEval 0 1 gOp
        b10N190ThirdRightInnerSecondProjection) := by
  rw [b10_n190_third_right_inner_product_states.2.2.1,
    b10_n190_third_right_inner_product_states.2.2.2]
  decide

#print axioms b10_n190_third_right_inner_step
#print axioms b10_n190_third_right_inner_projection_shapes
#print axioms b10_n190_third_right_inner_predecessor_factors
#print axioms b10_n190_third_right_inner_product_states
#print axioms b10_n190_third_right_inner_not_directly_g

end Lemora.PureS
