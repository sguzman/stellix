import B10SingleMark

namespace Lemora.PureS

open Template

private def S : Template := .s
private def h : Template := .hole 0
private def appT : Template → Template → Template := .app

private def leftContext : Template :=
  appT S (appT (appT S S) (appT (appT S (appT S S)) S))

private def x : Template :=
  appT (appT S (appT (appT S S) (appT S S))) S

private def y : Template :=
  appT S (appT (appT (appT S S) (appT S h)) S)

private def z : Template := appT (appT S S) (appT S S)

private def redex : Template := appT (appT (appT S x) y) z

private def reduct : Template := appT (appT x z) (appT y z)

def b10Arg1EscapeSource : Template := appT S (appT leftContext redex)

def b10Arg1EscapeTarget : Template := appT S (appT leftContext reduct)

private def seedA : Template := appT (appT S S) S
private def seedP : Template := appT (appT S seedA) S
private def seedD : Template := appT (appT S seedP) (appT S h)

private def f3Seed : Template :=
  appT (appT (appT S (appT S S)) S) seedD

def b10Arg1SeedContext : Template :=
  appT S (appT leftContext (appT f3Seed (appT (appT S S) S)))

/-- First argument on the left spine, if the head is S and has an argument. -/
private def firstSpineArgument : Template → Option Template
  | .s => none
  | .hole _ => none
  | .app .s arg => some arg
  | .app (.hole _) _ => none
  | .app left _ => firstSpineArgument left

private def qState (n : Nat) : Fin 60 := ⟨n, by omega⟩

private def singleMark (q m : Nat) : Fin 60 × Finset (Fin 60) :=
  (qState q, {qState m})

private def arg1Descriptor (t : Template) :
    (Fin 60 × Finset (Fin 60)) × Option (Fin 60 × Finset (Fin 60)) :=
  (b10SingleMarkEval 0 1 exclusionOp t,
    (firstSpineArgument t).map (b10SingleMarkEval 0 1 exclusionOp))

theorem b10_arg1_source_descriptor :
    arg1Descriptor b10Arg1EscapeSource =
      (singleMark 30 3, some (singleMark 15 3)) := by
  decide

theorem b10_arg1_target_descriptor :
    arg1Descriptor b10Arg1EscapeTarget =
      (singleMark 30 29, some (singleMark 15 13)) := by
  decide

theorem b10_arg1_seed_context_descriptor :
    arg1Descriptor b10Arg1SeedContext =
      (singleMark 30 3, some (singleMark 15 3)) := by
  decide

theorem b10_arg1_escape_symbolic_step :
    SymbolicStep b10Arg1EscapeSource b10Arg1EscapeTarget := by
  exact SymbolicStep.right S
    (SymbolicStep.right leftContext (SymbolicStep.root x y z))

private def normalLeftContext : Term :=
  app s (app (app s s) (app (app s (app s s)) s))

theorem b10_arg1_escape_erased_LOStep :
    LOStep (eraseTemplate b10Arg1EscapeSource)
      (eraseTemplate b10Arg1EscapeTarget) := by
  change LOStep (app s (app normalLeftContext (eraseTemplate redex)))
    (app s (app normalLeftContext (eraseTemplate reduct)))
  have hB : Normal (app (app s (app s s)) s) := by
    exact normal_two (normal_one normal_leaf) normal_leaf
  have hA : Normal (app (app s s) (app (app s (app s s)) s)) := by
    exact normal_two normal_leaf hB
  have hleft : Normal normalLeftContext := by
    exact normal_one hA
  apply LOStep.right s
  · exact lo_not_root_of_spine_lt_three (by simp [spine])
  · exact normal_leaf
  · apply LOStep.right normalLeftContext
    · exact lo_not_root_of_spine_lt_three (by simp [spine, normalLeftContext])
    · exact hleft
    · exact LOStep.root (eraseTemplate x) (eraseTemplate y) (eraseTemplate z)

theorem b10_arg1_target_mark_is_G_accepted :
    exclusionProject (qState 29) = 4 ∧
      gAccept (exclusionProject (qState 29)) := by
  decide

#print axioms b10_arg1_source_descriptor
#print axioms b10_arg1_target_descriptor
#print axioms b10_arg1_seed_context_descriptor
#print axioms b10_arg1_escape_symbolic_step
#print axioms b10_arg1_escape_erased_LOStep
#print axioms b10_arg1_target_mark_is_G_accepted

end Lemora.PureS
