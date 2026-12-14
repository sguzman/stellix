/-! Unverified draft: the capped local Lean runtime failed before parsing this module. See B10_SINGLE_MARK.md, N-R160 for exact diagnostics. -/

import Foundation

namespace Lemora.PureS

/-- At fixed leaf count, every finite symbolic-step chain is
    nonincreasing in total leaf depth. -/
theorem b10_steps_depthSum_nonincreasing {a b : Term}
    (h : Steps a b) (hsz : leaves a = leaves b) :
    depthSum b ≤ depthSum a := by
  induction h with
  | refl t => exact le_rfl
  | @next a b c hstep htail ih =>
      have hstepLeaves := step_leaves_mono hstep
      have htailLeaves := steps_leaves_mono htail
      have hab : leaves a = leaves b := by omega
      have hbc : leaves b = leaves c := by omega
      have hfirst := equal_size_depth_decreases hstep hab
      have hrest := ih hbc
      omega

/-- A nonempty path with equal endpoint leaf counts strictly lowers depth. -/
theorem b10_nonempty_steps_depthSum_decreases {a b : Term}
    (h : ∃ mid, Step a mid ∧ Steps mid b)
    (hsz : leaves a = leaves b) :
    depthSum b < depthSum a := by
  rcases h with ⟨mid, hfirst, htail⟩
  have hfirstLeaves := step_leaves_mono hfirst
  have htailLeaves := steps_leaves_mono htail
  have hmid : leaves a = leaves mid := by omega
  have hrestSize : leaves mid = leaves b := by omega
  have hfirstDepth := equal_size_depth_decreases hfirst hmid
  have hrestDepth := b10_steps_depthSum_nonincreasing htail hrestSize
  omega

/-- No nonempty pure-S rewrite path returns to its exact syntax tree. -/
theorem b10_no_nonempty_term_cycle {t : Term}
    (h : ∃ u, Step t u ∧ Steps u t) : False := by
  rcases h with ⟨u, hfirst, htail⟩
  have hdepth := b10_nonempty_steps_depthSum_decreases
    (a := t) (b := t) ⟨u, hfirst, htail⟩ rfl
  omega

/-- Erasing inert holes maps a symbolic path to a pure-S path. -/
theorem b10_symbolic_steps_erase {a b : Template}
    (h : SymbolicSteps a b) :
    Steps (eraseTemplate a) (eraseTemplate b) := by
  induction h with
  | refl t => exact Steps.refl _
  | next hstep htail ih =>
      exact Steps.next (erase_symbolic_step hstep) ih

/-- Inertly marked open templates also have no nonempty exact syntax cycle. -/
theorem b10_no_nonempty_symbolic_cycle {t : Template}
    (h : ∃ u, SymbolicStep t u ∧ SymbolicSteps u t) : False := by
  rcases h with ⟨u, hfirst, htail⟩
  apply b10_no_nonempty_term_cycle
  exact ⟨eraseTemplate u, erase_symbolic_step hfirst,
    b10_symbolic_steps_erase htail⟩

#print axioms b10_steps_depthSum_nonincreasing
#print axioms b10_nonempty_steps_depthSum_decreases
#print axioms b10_no_nonempty_term_cycle
#print axioms b10_symbolic_steps_erase
#print axioms b10_no_nonempty_symbolic_cycle

end Lemora.PureS
