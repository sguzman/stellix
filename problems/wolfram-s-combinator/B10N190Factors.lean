import B10SingleMark

namespace Lemora.PureS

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

#print axioms b10_n190_source_step
#print axioms b10_n190_projection_shapes
#print axioms b10_n190_predecessor_factors

end Lemora.PureS
