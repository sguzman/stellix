import Mathlib

/-!
Exact symbolic head traces for the tower zero/nonzero selector.
The holes are inert markers: this theorem certifies a head-reduction path
with open arguments, not behavior after reducing inside those arguments.
-/

namespace Lemora.PureS.A01

inductive Tpl where
  | s : Tpl
  | hole : Nat → Tpl
  | app : Tpl → Tpl → Tpl
  deriving DecidableEq, Repr

open Tpl

def B : Tpl := app s s
def A : Tpl := app (app s B) B
def tower : Nat → Tpl
  | 0 => A
  | n + 1 => app B (tower n)

def U : Tpl := app (hole 0) (hole 1)
def Z : Tpl := app (app (hole 1) (app B (hole 1))) U

def select (n : Nat) : Tpl := app (app (app s (tower n)) (hole 0)) (hole 1)

def zeroResidual : Tpl := app (app U Z) (app (app (hole 1) U) Z)
def positiveResidual (k : Nat) : Tpl :=
  app (app (hole 1) U) (app (app (tower k) (hole 1)) U)

inductive HeadStep : Tpl → Tpl → Prop where
  | root (x y z : Tpl) :
      HeadStep (app (app (app s x) y) z) (app (app x z) (app y z))
  | left {a b : Tpl} (r : Tpl) : HeadStep a b → HeadStep (app a r) (app b r)

inductive HeadSteps : Tpl → Tpl → Prop where
  | refl (t : Tpl) : HeadSteps t t
  | next {a b c : Tpl} : HeadStep a b → HeadSteps b c → HeadSteps a c

/-- A head-path step annotated with the root-priority side conditions needed
to certify it as leftmost-outermost. -/
inductive HeadStepSafe : Tpl → Tpl → Prop where
  | root (x y z : Tpl) :
      HeadStepSafe (app (app (app s x) y) z) (app (app x z) (app y z))
  | left {a b : Tpl} (r : Tpl) :
      (∀ x y z, app a r ≠ app (app (app s x) y) z) →
      HeadStepSafe a b → HeadStepSafe (app a r) (app b r)

inductive HeadStepsSafe : Tpl → Tpl → Prop where
  | refl (t : Tpl) : HeadStepsSafe t t
  | next {a b c : Tpl} : HeadStepSafe a b → HeadStepsSafe b c →
      HeadStepsSafe a c

theorem headStepSafe_to_headStep {a b : Tpl} (h : HeadStepSafe a b) :
    HeadStep a b := by
  induction h with
  | root x y z => exact HeadStep.root x y z
  | left r _ hs ih => exact HeadStep.left r ih

theorem headStepsSafe_to_headSteps {a b : Tpl} (h : HeadStepsSafe a b) :
    HeadSteps a b := by
  induction h with
  | refl t => exact HeadSteps.refl t
  | next hs ht ih => exact HeadSteps.next (headStepSafe_to_headStep hs) ih

theorem headStepsSafe_trans {a b c : Tpl} (h : HeadStepsSafe a b)
    (k : HeadStepsSafe b c) : HeadStepsSafe a c := by
  induction h with
  | refl _ => exact k
  | next hs ht ih => exact HeadStepsSafe.next hs (ih k)

/-- Full contextual S rewriting over trees with inert hole constants. -/
inductive Step : Tpl → Tpl → Prop where
  | root (x y z : Tpl) :
      Step (app (app (app s x) y) z) (app (app x z) (app y z))
  | left {a b : Tpl} (r : Tpl) : Step a b → Step (app a r) (app b r)
  | right (l : Tpl) {a b : Tpl} : Step a b → Step (app l a) (app l b)

inductive Steps : Tpl → Tpl → Prop where
  | refl (t : Tpl) : Steps t t
  | next {a b c : Tpl} : Step a b → Steps b c → Steps a c

theorem head_step_is_s_step {a b : Tpl} (h : HeadStep a b) : Step a b := by
  induction h with
  | root x y z => exact Step.root x y z
  | left r hs ih => exact Step.left r ih

theorem head_steps_are_s_steps {a b : Tpl} (h : HeadSteps a b) : Steps a b := by
  induction h with
  | refl t => exact Steps.refl t
  | next hs ht ih => exact Steps.next (head_step_is_s_step hs) ih

def substitute (σ : Nat → Tpl) : Tpl → Tpl
  | .s => .s
  | .hole i => σ i
  | .app l r => .app (substitute σ l) (substitute σ r)

theorem head_step_substitute {a b : Tpl} (h : HeadStep a b) (σ : Nat → Tpl) :
    HeadStep (substitute σ a) (substitute σ b) := by
  induction h with
  | root x y z => exact HeadStep.root (substitute σ x) (substitute σ y) (substitute σ z)
  | left r hs ih => exact HeadStep.left (substitute σ r) ih

theorem head_steps_substitute {a b : Tpl} (h : HeadSteps a b) (σ : Nat → Tpl) :
    HeadSteps (substitute σ a) (substitute σ b) := by
  induction h with
  | refl t => exact HeadSteps.refl (substitute σ t)
  | next hs ht ih => exact HeadSteps.next (head_step_substitute hs σ) ih

theorem selector_positive_trace (k : Nat) :
    HeadSteps (select (k + 1)) (positiveResidual k) := by
  have h1 : HeadStep (select (k + 1))
      (app (app (tower (k + 1)) (hole 1)) U) := by
    exact HeadStep.root (tower (k + 1)) (hole 0) (hole 1)
  have h2 : HeadStep (app (app (tower (k + 1)) (hole 1)) U)
      (app (app (app s (hole 1)) (app (tower k) (hole 1))) U) := by
    simpa [tower, B] using
      (HeadStep.left U (HeadStep.root s (tower k) (hole 1)))
  have h3 : HeadStep
      (app (app (app s (hole 1)) (app (tower k) (hole 1))) U)
      (positiveResidual k) := by
    simpa [positiveResidual] using
      (HeadStep.root (hole 1) (app (tower k) (hole 1)) U)
  exact HeadSteps.next h1 (HeadSteps.next h2 (HeadSteps.next h3 (HeadSteps.refl _)))

theorem selector_positive_safe_trace (k : Nat) :
    HeadStepsSafe (select (k + 1)) (positiveResidual k) := by
  have h1 : HeadStepSafe (select (k + 1))
      (app (app (tower (k + 1)) (hole 1)) U) := by
    exact HeadStepSafe.root (tower (k + 1)) (hole 0) (hole 1)
  have h2 : HeadStepSafe (app (app (tower (k + 1)) (hole 1)) U)
      (app (app (app s (hole 1)) (app (tower k) (hole 1))) U) := by
    apply HeadStepSafe.left U
    · intro x y z h
      simp [tower, B] at h
    · exact HeadStepSafe.root s (tower k) (hole 1)
  have h3 : HeadStepSafe
      (app (app (app s (hole 1)) (app (tower k) (hole 1))) U)
      (positiveResidual k) := by
    simpa [positiveResidual] using
      (HeadStepSafe.root (hole 1) (app (tower k) (hole 1)) U)
  exact HeadStepsSafe.next h1 (HeadStepsSafe.next h2
    (HeadStepsSafe.next h3 (HeadStepsSafe.refl _)))

theorem selector_zero_trace : HeadSteps (select 0) zeroResidual := by
  let q1 := app (app A (hole 1)) U
  let q2 := app (app (app B (hole 1)) (app B (hole 1))) U
  let q3 := app (app (app s (app B (hole 1)))
      (app (hole 1) (app B (hole 1)))) U
  let q4 := app (app (app B (hole 1)) U) Z
  let q5 := app (app (app s U) (app (hole 1) U)) Z
  have h1 : HeadStep (select 0) q1 := by
    simpa [select, tower, A, B, U, q1] using
      (HeadStep.root A (hole 0) (hole 1))
  have h2 : HeadStep q1 q2 := by
    dsimp [q1, q2, A, B]
    exact HeadStep.left U (HeadStep.root B B (hole 1))
  have h3 : HeadStep q2 q3 := by
    dsimp [q2, q3, B]
    exact HeadStep.left U (HeadStep.root s (hole 1) (app B (hole 1)))
  have h4 : HeadStep q3 q4 := by
    dsimp [q3, q4]
    simpa [Z, U, B] using
      (HeadStep.root (app B (hole 1))
        (app (hole 1) (app B (hole 1))) U)
  have h5 : HeadStep q4 q5 := by
    dsimp [q4, q5, B]
    simpa [Z, U] using
      (HeadStep.left Z (HeadStep.root s (hole 1) U))
  have h6 : HeadStep q5 zeroResidual := by
    dsimp [q5, zeroResidual]
    exact HeadStep.root U (app (hole 1) U) Z
  exact HeadSteps.next h1 (HeadSteps.next h2 (HeadSteps.next h3
    (HeadSteps.next h4 (HeadSteps.next h5 (HeadSteps.next h6 (HeadSteps.refl _))))))

theorem selector_zero_safe_trace : HeadStepsSafe (select 0) zeroResidual := by
  let q1 := app (app A (hole 1)) U
  let q2 := app (app (app B (hole 1)) (app B (hole 1))) U
  let q3 := app (app (app s (app B (hole 1)))
      (app (hole 1) (app B (hole 1)))) U
  let q4 := app (app (app B (hole 1)) U) Z
  let q5 := app (app (app s U) (app (hole 1) U)) Z
  have h1 : HeadStepSafe (select 0) q1 := by
    simpa [select, tower, A, B, U, q1] using
      (HeadStepSafe.root A (hole 0) (hole 1))
  have h2 : HeadStepSafe q1 q2 := by
    apply HeadStepSafe.left U
    · intro x y z h
      dsimp [q1, A, B] at h
      cases h
    · exact HeadStepSafe.root B B (hole 1)
  have h3 : HeadStepSafe q2 q3 := by
    apply HeadStepSafe.left U
    · intro x y z h
      dsimp [q2, B] at h
      cases h
    · exact HeadStepSafe.root s (hole 1) (app B (hole 1))
  have h4 : HeadStepSafe q3 q4 := by
    dsimp [q3, q4]
    simpa [Z, U, B] using
      (HeadStepSafe.root (app B (hole 1))
        (app (hole 1) (app B (hole 1))) U)
  have h5 : HeadStepSafe q4 q5 := by
    apply HeadStepSafe.left Z
    · intro x y z h
      dsimp [q4, B] at h
      cases h
    · exact HeadStepSafe.root s (hole 1) U
  have h6 : HeadStepSafe q5 zeroResidual := by
    dsimp [q5, zeroResidual]
    exact HeadStepSafe.root U (app (hole 1) U) Z
  exact HeadStepsSafe.next h1 (HeadStepsSafe.next h2 (HeadStepsSafe.next h3
    (HeadStepsSafe.next h4 (HeadStepsSafe.next h5
      (HeadStepsSafe.next h6 (HeadStepsSafe.refl _))))))

theorem selector_zero_trace_substitutes (σ : Nat → Tpl) :
    HeadSteps (substitute σ (select 0)) (substitute σ zeroResidual) :=
  head_steps_substitute selector_zero_trace σ

theorem selector_positive_trace_substitutes (k : Nat) (σ : Nat → Tpl) :
    HeadSteps (substitute σ (select (k + 1)))
      (substitute σ (positiveResidual k)) :=
  head_steps_substitute (selector_positive_trace k) σ

def occurrences (i : Nat) : Tpl → Nat
  | .s => 0
  | .hole j => if i = j then 1 else 0
  | .app l r => occurrences i l + occurrences i r

theorem tower_has_no_holes (n i : Nat) : occurrences i (tower n) = 0 := by
  induction n with
  | zero => simp [tower, A, B, occurrences]
  | succ n ih => simp [tower, B, occurrences, ih]

theorem zero_residual_occurrences :
    occurrences 0 zeroResidual = 4 ∧ occurrences 1 zeroResidual = 9 := by
  decide

theorem positive_residual_occurrences (k : Nat) :
    occurrences 0 (positiveResidual k) = 2 ∧
    occurrences 1 (positiveResidual k) = 4 := by
  constructor <;> simp [positiveResidual, occurrences, U, tower_has_no_holes]

def headHole : Tpl → Option Nat
  | .s => none
  | .hole i => some i
  | .app l _ => headHole l

theorem zero_residual_head : headHole zeroResidual = some 0 := by
  rfl

theorem positive_residual_head (k : Nat) :
    headHole (positiveResidual k) = some 1 := by
  rfl

/-- Arguments encountered from the head outward, in application order. -/
def spineArgs : Tpl → List Tpl
  | .s => []
  | .hole _ => []
  | .app l r => spineArgs l ++ [r]

def spineHead : Tpl → Tpl
  | .app l _ => spineHead l
  | t => t

theorem spineHead_substitute_eq_s {t : Tpl} (σ : Nat → Tpl)
    (h : spineHead t = s) : spineHead (substitute σ t) = s := by
  induction t with
  | s => rfl
  | hole i => cases h
  | app l r ih => exact ih (by simpa [spineHead] using h)

theorem spineArgs_substitute_head_s {t : Tpl} (σ : Nat → Tpl)
    (h : spineHead t = s) :
    spineArgs (substitute σ t) = (spineArgs t).map (substitute σ) := by
  induction t with
  | s => rfl
  | hole i => cases h
  | app l r ih =>
      simp [spineArgs, substitute, ih (by simpa [spineHead] using h)]

theorem headStepSafe_spine_head {a b : Tpl} (h : HeadStepSafe a b) :
    spineHead a = s := by
  induction h with
  | root x y z => rfl
  | left r hroot hs ih => exact ih

theorem headStepSafe_spine_arity {a b : Tpl} (h : HeadStepSafe a b) :
    3 ≤ (spineArgs a).length := by
  induction h with
  | root x y z => simp [spineArgs]
  | left r hroot hs ih => simp [spineArgs]; omega

theorem headStepSafe_substitute {a b : Tpl} (h : HeadStepSafe a b)
    (σ : Nat → Tpl) :
    HeadStepSafe (substitute σ a) (substitute σ b) := by
  induction h with
  | root x y z => exact HeadStepSafe.root _ _ _
  | left r hroot hs ih =>
      rename_i aa bb
      apply HeadStepSafe.left (substitute σ r)
      · intro x y z heq
        have hlen := congrArg (fun t => (spineArgs t).length) heq
        have hhead : spineHead (app aa r) = s := by
          simpa [spineHead] using headStepSafe_spine_head hs
        change (spineArgs (substitute σ (app aa r))).length =
          (spineArgs (app (app (app s x) y) z)).length at hlen
        rw [spineArgs_substitute_head_s σ hhead] at hlen
        simp [spineArgs, List.length_map] at hlen
        have harity := headStepSafe_spine_arity hs
        omega
      · exact ih

theorem headStepsSafe_substitute {a b : Tpl} (h : HeadStepsSafe a b)
    (σ : Nat → Tpl) :
    HeadStepsSafe (substitute σ a) (substitute σ b) := by
  induction h with
  | refl t => exact HeadStepsSafe.refl (substitute σ t)
  | next hs ht ih =>
      exact HeadStepsSafe.next (headStepSafe_substitute hs σ) ih

theorem zero_call_signature :
    spineArgs zeroResidual =
      [hole 1, Z, app (app (hole 1) U) Z] := by
  rfl

theorem positive_call_signature (k : Nat) :
    spineArgs (positiveResidual k) =
      [U, app (app (tower k) (hole 1)) U] := by
  rfl

theorem zero_call_arity : (spineArgs zeroResidual).length = 3 := by
  rfl

theorem positive_call_arity (k : Nat) :
    (spineArgs (positiveResidual k)).length = 2 := by
  rfl

def registerSubstitution : Nat → Tpl
  | 0 => app (hole 0) (hole 2)
  | 1 => app (hole 1) (hole 2)
  | i + 2 => hole (i + 2)

def plugRegister (r : Tpl) : Nat → Tpl
  | 2 => r
  | i => hole i

theorem selector_zero_register_trace (r : Tpl) :
    HeadSteps
      (substitute (plugRegister r)
        (substitute registerSubstitution (select 0)))
      (substitute (plugRegister r)
        (substitute registerSubstitution zeroResidual)) := by
  exact head_steps_substitute
    (head_steps_substitute selector_zero_trace registerSubstitution) (plugRegister r)

theorem selector_positive_register_trace (k : Nat) (r : Tpl) :
    HeadSteps
      (substitute (plugRegister r)
        (substitute registerSubstitution (select (k + 1))))
      (substitute (plugRegister r)
        (substitute registerSubstitution (positiveResidual k))) := by
  exact head_steps_substitute
    (head_steps_substitute (selector_positive_trace k) registerSubstitution) (plugRegister r)

theorem zero_retains_register_copies :
    occurrences 2 (substitute registerSubstitution zeroResidual) = 13 := by
  decide

theorem substituted_tower_has_no_register_data (n : Nat) :
    occurrences 2 (substitute registerSubstitution (tower n)) = 0 := by
  induction n with
  | zero => simp [tower, A, B, substitute, occurrences]
  | succ n ih => simp [tower, B, substitute, occurrences, ih]

theorem positive_retains_register_copies (k : Nat) :
    occurrences 2 (substitute registerSubstitution (positiveResidual k)) = 6 := by
  simp [positiveResidual, substitute, registerSubstitution, occurrences, U,
    substituted_tower_has_no_register_data]

/-!
### A02: arity equalization by one pre-applied S argument

The positive continuation is instantiated as `S S` (that is, `C d` with
`C = S` and `d = S`), while the zero continuation is `S`. Both branches
then call the same head `S` with three arguments, although their payloads
still differ.
-/

def adapterSubstitution : Nat → Tpl
  | 0 => s
  | 1 => B
  | i + 2 => hole (i + 2)

def adapterU : Tpl := app s B
def adapterZ : Tpl := app (app B (app B B)) adapterU
def adapterW : Tpl := app (app B adapterU) adapterZ
def adapterV (k : Nat) : Tpl := app (app (tower k) B) adapterU

def zeroAdapterConfig : Tpl :=
  app (app s (app adapterZ adapterW)) (app adapterW (app adapterZ adapterW))
def positiveAdapterConfig (k : Nat) : Tpl :=
  app (app s (adapterV k)) (app adapterU (adapterV k))

def tplLeaves : Tpl → Nat
  | .s => 1
  | .hole _ => 1
  | .app l r => tplLeaves l + tplLeaves r

theorem tower_tpl_leaves (n : Nat) : tplLeaves (tower n) = 5 + 2 * n := by
  induction n with
  | zero => simp [tower, A, B, tplLeaves]
  | succ n ih => simp [tower, B, tplLeaves, ih]; omega

theorem zero_adapter_leaves : tplLeaves zeroAdapterConfig = 61 := by
  decide

theorem positive_adapter_leaves (k : Nat) :
    tplLeaves (positiveAdapterConfig k) = 24 + 4 * k := by
  simp [positiveAdapterConfig, adapterV, adapterU, B, tplLeaves,
    tower_tpl_leaves]
  omega

theorem adapter_leaf_mod_four_distinguishes (k : Nat) :
    tplLeaves zeroAdapterConfig % 4 != tplLeaves (positiveAdapterConfig k) % 4 := by
  rw [zero_adapter_leaves, positive_adapter_leaves]
  norm_num [Nat.add_mod, Nat.mul_mod]

inductive AdapterBranch where
  | zero
  | positive (k : Nat)
  deriving DecidableEq, Repr

def adapterBranchBody : AdapterBranch → Tpl
  | .zero => zeroAdapterConfig
  | .positive k => positiveAdapterConfig k

theorem positive_adapter_config_injective {k l : Nat}
    (h : positiveAdapterConfig k = positiveAdapterConfig l) : k = l := by
  have hLeaves := congrArg tplLeaves h
  rw [positive_adapter_leaves k, positive_adapter_leaves l] at hLeaves
  omega

theorem zero_adapter_ne_positive_adapter (k : Nat) :
    zeroAdapterConfig ≠ positiveAdapterConfig k := by
  intro h
  have hLeaves := congrArg tplLeaves h
  rw [zero_adapter_leaves, positive_adapter_leaves k] at hLeaves
  omega

theorem adapterBranchBody_injective : Function.Injective adapterBranchBody := by
  intro a b h
  cases a with
  | zero =>
      cases b with
      | zero => rfl
      | positive k => exact False.elim (zero_adapter_ne_positive_adapter k h)
  | positive k =>
      cases b with
      | zero => exact False.elim (zero_adapter_ne_positive_adapter k h.symm)
      | positive l =>
          have hkl := positive_adapter_config_injective h
          simp [hkl]

theorem tower_substitution_invariant (σ : Nat → Tpl) (n : Nat) :
    substitute σ (tower n) = tower n := by
  induction n with
  | zero => simp [tower, A, B, substitute]
  | succ n ih => simp [tower, B, substitute, ih]

theorem head_steps_trans {a b c : Tpl}
    (h : HeadSteps a b) (k : HeadSteps b c) : HeadSteps a c := by
  induction h with
  | refl _ => exact k
  | next hs ht ih => exact HeadSteps.next hs (ih k)

theorem selector_zero_adapter_trace :
    HeadSteps (substitute adapterSubstitution (select 0)) zeroAdapterConfig := by
  have h0 := selector_zero_trace_substitutes adapterSubstitution
  have h1 : HeadStep (substitute adapterSubstitution zeroResidual)
      (app (app B adapterW) (app adapterZ adapterW)) := by
    simpa [substitute, adapterSubstitution, zeroResidual, B, U, Z,
      adapterU, adapterZ, adapterW] using
      (HeadStep.root B adapterZ adapterW)
  have h2 : HeadStep (app (app B adapterW) (app adapterZ adapterW))
      zeroAdapterConfig := by
    simpa [B, zeroAdapterConfig] using
      (HeadStep.root s adapterW (app adapterZ adapterW))
  exact head_steps_trans h0 (HeadSteps.next h1 (HeadSteps.next h2 (HeadSteps.refl _)))

theorem selector_positive_adapter_trace (k : Nat) :
    HeadSteps (substitute adapterSubstitution (select (k + 1)))
      (positiveAdapterConfig k) := by
  have h0 := selector_positive_trace_substitutes k adapterSubstitution
  have h1 : HeadStep (substitute adapterSubstitution (positiveResidual k))
      (positiveAdapterConfig k) := by
    simpa [substitute, adapterSubstitution, positiveResidual, B, U,
      adapterU, adapterV, positiveAdapterConfig, tower_substitution_invariant] using
      (HeadStep.root s adapterU (adapterV k))
  exact head_steps_trans h0 (HeadSteps.next h1 (HeadSteps.refl _))

theorem selector_positive_adapter_safe_trace (k : Nat) :
    HeadStepsSafe (substitute adapterSubstitution (select (k + 1)))
      (positiveAdapterConfig k) := by
  have h0 : HeadStepsSafe
      (substitute adapterSubstitution (select (k + 1)))
      (substitute adapterSubstitution (positiveResidual k)) :=
    headStepsSafe_substitute (selector_positive_safe_trace k) adapterSubstitution
  have h1 : HeadStepSafe (substitute adapterSubstitution (positiveResidual k))
      (positiveAdapterConfig k) := by
    simpa [substitute, adapterSubstitution, positiveResidual, B, U,
      adapterU, adapterV, positiveAdapterConfig, tower_substitution_invariant] using
      (HeadStepSafe.root s adapterU (adapterV k))
  exact headStepsSafe_trans h0 (HeadStepsSafe.next h1 (HeadStepsSafe.refl _))

theorem selector_zero_adapter_safe_trace :
    HeadStepsSafe (substitute adapterSubstitution (select 0))
      zeroAdapterConfig := by
  have h0 : HeadStepsSafe (substitute adapterSubstitution (select 0))
      (substitute adapterSubstitution zeroResidual) :=
    headStepsSafe_substitute selector_zero_safe_trace adapterSubstitution
  have h1 : HeadStepSafe (substitute adapterSubstitution zeroResidual)
      (app (app B adapterW) (app adapterZ adapterW)) := by
    simpa [substitute, adapterSubstitution, zeroResidual, B, U, Z,
      adapterU, adapterZ, adapterW] using
      (HeadStepSafe.root B adapterZ adapterW)
  have h2 : HeadStepSafe
      (app (app B adapterW) (app adapterZ adapterW)) zeroAdapterConfig := by
    simpa [B, zeroAdapterConfig] using
      (HeadStepSafe.root s adapterW (app adapterZ adapterW))
  exact headStepsSafe_trans h0
    (HeadStepsSafe.next h1 (HeadStepsSafe.next h2 (HeadStepsSafe.refl _)))

theorem zero_adapter_arity : (spineArgs zeroAdapterConfig).length = 2 := by
  rfl

theorem positive_adapter_arity (k : Nat) :
    (spineArgs (positiveAdapterConfig k)).length = 2 := by
  rfl

theorem zero_adapter_head : headHole zeroAdapterConfig = none := by
  rfl

theorem positive_adapter_head (k : Nat) :
    headHole (positiveAdapterConfig k) = none := by
  rfl

/-- A two-rail frame duplicates the same payload/register cell under a
two-argument S head, so head reduction cannot enter either rail yet. -/
def twoRailFrame (payload register : Tpl) : Tpl :=
  app (app s (app payload register)) (app payload register)

theorem no_head_step_s (u : Tpl) : ¬ HeadStep s u := by
  intro h
  cases h

theorem no_head_step_s_one (x u : Tpl) : ¬ HeadStep (app s x) u := by
  intro h
  cases h with
  | left _ hs => exact no_head_step_s _ hs

theorem twoRailFrame_head_irreducible (payload register : Tpl) :
    ∀ u, ¬ HeadStep (twoRailFrame payload register) u := by
  intro u h
  cases h with
  | left _ hs => exact no_head_step_s_one _ _ hs

/-- Store an unused register in a frozen outer context while the body reduces. -/
def passiveRegisterFrame (register body : Tpl) : Tpl :=
  app (app s register) body

theorem passiveRegisterFrame_step {register a b : Tpl} (h : Step a b) :
    Step (passiveRegisterFrame register a) (passiveRegisterFrame register b) := by
  exact Step.right (app s register) h

theorem passiveRegisterFrame_steps {register a b : Tpl} (h : Steps a b) :
    Steps (passiveRegisterFrame register a) (passiveRegisterFrame register b) := by
  induction h with
  | refl t => exact Steps.refl _
  | next hs ht ih => exact Steps.next (passiveRegisterFrame_step hs) ih

theorem selector_zero_framed_trace (register : Tpl) :
    Steps (passiveRegisterFrame register
      (substitute adapterSubstitution (select 0)))
      (passiveRegisterFrame register zeroAdapterConfig) := by
  exact passiveRegisterFrame_steps
    (head_steps_are_s_steps selector_zero_adapter_trace)

theorem selector_positive_framed_trace (register : Tpl) (k : Nat) :
    Steps (passiveRegisterFrame register
      (substitute adapterSubstitution (select (k + 1))))
      (passiveRegisterFrame register (positiveAdapterConfig k)) := by
  exact passiveRegisterFrame_steps
    (head_steps_are_s_steps (selector_positive_adapter_trace k))

theorem passiveRegisterFrame_head_irreducible (register body : Tpl) :
    ∀ u, ¬ HeadStep (passiveRegisterFrame register body) u := by
  intro u h
  cases h with
  | left _ hs => exact no_head_step_s_one _ _ hs

/-- Recursive certificate that a template contains no S redex at any node. -/
def NoRedex : Tpl → Prop
  | .s => True
  | .hole _ => True
  | .app l r =>
      NoRedex l ∧ NoRedex r ∧
        (∀ x y z, app l r ≠ app (app (app s x) y) z)

theorem tower_no_redex (n : Nat) : NoRedex (tower n) := by
  induction n with
  | zero => simp [tower, A, B, NoRedex]
  | succ n ih => simp [tower, B, NoRedex, ih]

theorem no_redex_no_step {t u : Tpl} (h : NoRedex t) : ¬ Step t u := by
  induction t generalizing u with
  | s => intro hs; cases hs
  | hole i => intro hs; cases hs
  | app l r ihl ihr =>
      rcases h with ⟨hl, hr, hroot⟩
      intro hs
      cases hs with
      | root _ _ _ => exact hroot _ _ _ rfl
      | left rr hleft => exact ihl hl hleft
      | right ll hright => exact ihr hr hright

/-- Leftmost-outermost redex choice: root redexes block descent, and a normal
left child is required before reduction is allowed in the right child. -/
inductive LOStep : Tpl → Tpl → Prop where
  | root (x y z : Tpl) :
      LOStep (app (app (app s x) y) z) (app (app x z) (app y z))
  | left {a b : Tpl} (r : Tpl) :
      (∀ x y z, app a r ≠ app (app (app s x) y) z) →
      LOStep a b → LOStep (app a r) (app b r)
  | right (l : Tpl) {a b : Tpl} :
      (∀ x y z, app l a ≠ app (app (app s x) y) z) →
      NoRedex l → LOStep a b →
      LOStep (app l a) (app l b)

inductive LOSteps : Tpl → Tpl → Prop where
  | refl (t : Tpl) : LOSteps t t
  | next {a b c : Tpl} : LOStep a b → LOSteps b c → LOSteps a c

theorem loSteps_trans {a b c : Tpl} (h : LOSteps a b) (k : LOSteps b c) :
    LOSteps a c := by
  induction h with
  | refl _ => exact k
  | next hs ht ih => exact LOSteps.next hs (ih k)

/-- A positive tower, applied to a step term and a seed, exposes one
step-layer and the recursive predecessor in two strict leftmost-outermost
contractions. -/
theorem tower_positive_iterator_lo (k : Nat) (step seed : Tpl) :
    LOSteps (app (app (tower (k + 1)) step) seed)
      (app (app step seed) (app (app (tower k) step) seed)) := by
  change LOSteps
    (app (app (app (app s s) (tower k)) step) seed)
    (app (app step seed) (app (app (tower k) step) seed))
  let mid := app (app (app s step) (app (tower k) step)) seed
  have hfirst :
      LOStep (app (app (app (app s s) (tower k)) step) seed) mid := by
    apply LOStep.left seed
    · intro x y z h
      simp at h
    · exact LOStep.root s (tower k) step
  have hsecond :
      LOStep mid (app (app step seed) (app (app (tower k) step) seed)) := by
    exact LOStep.root step (app (tower k) step) seed
  exact LOSteps.next hfirst
    (LOSteps.next hsecond (LOSteps.refl _))

/-- If the iterator step is the two-leaf prefix `S x`, the positive branch
immediately dispatches the predecessor to both continuations. -/
theorem tower_positive_s_dispatch_lo (k : Nat) (x y : Tpl) :
    LOSteps
      (app (app (tower (k + 1)) (app s x)) y)
      (app (app x (app (app (tower k) (app s x)) y))
        (app y (app (app (tower k) (app s x)) y))) := by
  have hiterate := tower_positive_iterator_lo k (app s x) y
  have hdispatch :
      LOStep
        (app (app (app s x) y) (app (app (tower k) (app s x)) y))
        (app (app x (app (app (tower k) (app s x)) y))
          (app y (app (app (tower k) (app s x)) y))) := by
    exact LOStep.root x y (app (app (tower k) (app s x)) y)
  exact loSteps_trans hiterate (LOSteps.next hdispatch (LOSteps.refl _))

/-- The zero tower has a distinct five-step iterator result. -/
def towerZeroIteratorTail (step seed : Tpl) : Tpl :=
  app (app step (app B step)) seed

theorem tower_zero_iterator_lo (step seed : Tpl) :
    LOSteps (app (app (tower 0) step) seed)
      (app (app seed (towerZeroIteratorTail step seed))
        (app (app step seed) (towerZeroIteratorTail step seed))) := by
  change LOSteps (app (app (app (app s B) B) step) seed) _
  let b1 := app (app (app B step) (app B step)) seed
  let b2 := app (app (app s (app B step)) (app step (app B step))) seed
  let b3 := app (app (app B step) seed) (towerZeroIteratorTail step seed)
  let b4 := app (app (app s seed) (app step seed)) (towerZeroIteratorTail step seed)
  have h1 : LOStep (app (app (app (app s B) B) step) seed) b1 := by
    apply LOStep.left seed
    · intro x y z h
      simp at h
    · exact LOStep.root B B step
  have h2 : LOStep b1 b2 := by
    apply LOStep.left seed
    · intro x y z h
      simp [B] at h
    · exact LOStep.root s step (app B step)
  have h3 : LOStep b2 b3 := by
    exact LOStep.root (app B step) (app step (app B step)) seed
  have h4 : LOStep b3 b4 := by
    apply LOStep.left (towerZeroIteratorTail step seed)
    · intro x y z h
      simp [B] at h
    · exact LOStep.root s step seed
  have h5 : LOStep b4
      (app (app seed (towerZeroIteratorTail step seed))
        (app (app step seed) (towerZeroIteratorTail step seed))) := by
    exact LOStep.root seed (app step seed) (towerZeroIteratorTail step seed)
  exact LOSteps.next h1
    (LOSteps.next h2
      (LOSteps.next h3
        (LOSteps.next h4 (LOSteps.next h5 (LOSteps.refl _)))))

def towerSPositiveResidual (k : Nat) : Tpl :=
  let predecessor := app (app (tower k) (app s (hole 0))) (hole 1)
  app (app (hole 0) predecessor) (app (hole 1) predecessor)

def towerSZeroResidual : Tpl :=
  let tail := towerZeroIteratorTail (app s (hole 0)) (hole 1)
  app (app (hole 1) tail) (app (app (app s (hole 0)) (hole 1)) tail)

theorem tower_positive_s_dispatch_residual_lo (k : Nat) :
    LOSteps
      (app (app (tower (k + 1)) (app s (hole 0))) (hole 1))
      (towerSPositiveResidual k) := by
  simpa [towerSPositiveResidual] using
    tower_positive_s_dispatch_lo k (hole 0) (hole 1)

theorem tower_zero_s_dispatch_residual_lo :
    LOSteps (app (app (tower 0) (app s (hole 0))) (hole 1))
      towerSZeroResidual := by
  simpa [towerSZeroResidual] using
    tower_zero_iterator_lo (app s (hole 0)) (hole 1)

/-- With distinct inert continuation markers, the zero and positive tower
branches are headed by different markers while each receives two arguments. -/
theorem tower_s_dispatch_selects_marker (k : Nat) :
    spineHead (towerSPositiveResidual k) = hole 0 ∧
      spineHead towerSZeroResidual = hole 1 := by
  constructor <;> simp [towerSPositiveResidual, towerSZeroResidual, spineHead]

theorem tower_s_dispatch_two_args (k : Nat) :
    (spineArgs (towerSPositiveResidual k)).length = 2 ∧
      (spineArgs towerSZeroResidual).length = 2 := by
  constructor <;> simp [towerSPositiveResidual, towerSZeroResidual, spineArgs]

theorem tower_s_dispatch_marker_counts (k : Nat) :
    occurrences 0 (towerSPositiveResidual k) = 3 ∧
      occurrences 1 (towerSPositiveResidual k) = 3 ∧
      occurrences 0 towerSZeroResidual = 5 ∧
      occurrences 1 towerSZeroResidual = 4 := by
  simp [towerSPositiveResidual, towerSZeroResidual, towerZeroIteratorTail,
    occurrences, tower_has_no_holes, B]

/-- A two-argument S continuation consumes its first payload and leaves an
extra argument to the right, so strict LO advances the selected left branch. -/
theorem s_continuation_push_lo (a b payload trailing : Tpl) :
    LOStep
      (app (app (app (app s a) b) payload) trailing)
      (app (app (app a payload) (app b payload)) trailing) := by
  apply LOStep.left trailing
  · intro x y z hroot
    simp at hroot
  · exact LOStep.root a b payload

/-- Append a finite left-associated argument suffix. -/
def applyLOArguments : Tpl → List Tpl → Tpl
  | term, [] => term
  | term, argument :: rest => applyLOArguments (app term argument) rest

theorem applyLOArguments_append (term : Tpl) (pref suffix : List Tpl) :
    applyLOArguments (applyLOArguments term pref) suffix =
      applyLOArguments term (pref ++ suffix) := by
  induction pref generalizing term with
  | nil => rfl
  | cons argument rest ih =>
      simp [applyLOArguments, ih]

theorem appended_term_not_root_redex {term trailing : Tpl}
    (hargs : 3 ≤ (spineArgs term).length) :
    ∀ x y z, app term trailing ≠ app (app (app s x) y) z := by
  intro x y z heq
  have hlen := congrArg (fun t => (spineArgs t).length) heq
  simp [spineArgs] at hlen
  omega

/-- A step in a saturated S-prefix stays leftmost when any further arguments
are appended: the prefix then has at least four spine arguments, so the
over-applied whole term is not itself a root redex. -/
theorem loSteps_lift_over_argument_suffix {a b : Tpl}
    (hstep : LOStep a b) (hargs : 3 ≤ (spineArgs a).length)
    (suffix : List Tpl) :
    LOSteps (applyLOArguments a suffix) (applyLOArguments b suffix) := by
  induction suffix generalizing a b with
  | nil => exact LOSteps.next hstep (LOSteps.refl _)
  | cons argument rest ih =>
      have hstep' : LOStep (app a argument) (app b argument) := by
        apply LOStep.left argument
        · exact appended_term_not_root_redex hargs
        · exact hstep
      have hargs' : 3 ≤ (spineArgs (app a argument)).length := by
        simp [spineArgs]
        omega
      simpa [applyLOArguments] using ih hstep' hargs'

/-- The selected continuation contraction is unaffected by an arbitrary
finite suffix of additional arguments, including reducible garbage terms. -/
theorem s_continuation_push_suffix_lo (a b payload : Tpl)
    (suffix : List Tpl) :
    LOSteps
      (applyLOArguments (app (app (app s a) b) payload) suffix)
      (applyLOArguments (app (app a payload) (app b payload)) suffix) := by
  have hstep :
      LOStep (app (app (app s a) b) payload)
        (app (app a payload) (app b payload)) :=
    LOStep.root a b payload
  have hargs :
      3 ≤ (spineArgs (app (app (app s a) b) payload)).length := by
    simp [spineArgs]
  exact loSteps_lift_over_argument_suffix hstep (by omega) suffix

/-- The positive dispatcher remains strict LO under any argument suffix. -/
theorem tower_positive_s_dispatch_suffix_lo (k : Nat) (x y : Tpl)
    (suffix : List Tpl) :
    LOSteps
      (applyLOArguments
        (app (app (tower (k + 1)) (app s x)) y) suffix)
      (applyLOArguments
        (app (app x (app (app (tower k) (app s x)) y))
          (app y (app (app (tower k) (app s x)) y))) suffix) := by
  let step := app s x
  let predecessor := app (app (tower k) step) y
  let middle := app (app (app s step) (app (tower k) step)) y
  have hfirst :
      LOStep
        (app (app (app (app s s) (tower k)) step) y)
        middle := by
    apply LOStep.left y
    · exact appended_term_not_root_redex (by simp [spineArgs])
    · exact LOStep.root s (tower k) step
  have hargs :
      3 ≤ (spineArgs (app (app (tower (k + 1)) step) y)).length := by
    simp [tower, spineArgs]
  have hfirst' := loSteps_lift_over_argument_suffix hfirst hargs suffix
  have hsecond := s_continuation_push_suffix_lo (app s x)
    (app (tower k) step) y suffix
  have hthird := s_continuation_push_suffix_lo x
    y predecessor suffix
  simpa [applyLOArguments, tower, B, step, predecessor, middle,
    List.cons_append] using loSteps_trans hfirst'
      (loSteps_trans hsecond hthird)

/-- The five-step zero iterator trace remains strict LO under any argument
suffix. -/
theorem tower_zero_iterator_suffix_lo (step seed : Tpl)
    (suffix : List Tpl) :
    LOSteps
      (applyLOArguments (app (app (tower 0) step) seed) suffix)
      (applyLOArguments
        (app (app seed (towerZeroIteratorTail step seed))
          (app (app step seed) (towerZeroIteratorTail step seed))) suffix) := by
  let b1 := app (app (app B step) (app B step)) seed
  let b2 := app (app (app s (app B step)) (app step (app B step))) seed
  let b3 := app (app (app B step) seed) (towerZeroIteratorTail step seed)
  let b4 := app (app (app s seed) (app step seed))
    (towerZeroIteratorTail step seed)
  have h1 : LOStep (app (app (tower 0) step) seed) b1 := by
    apply LOStep.left seed
    · exact appended_term_not_root_redex (by simp [spineArgs, tower, A, B])
    · exact LOStep.root B B step
  have h1Args : 3 ≤ (spineArgs (app (app (tower 0) step) seed)).length := by
    simp [spineArgs, tower, A, B]
  have h1' := loSteps_lift_over_argument_suffix h1 h1Args suffix
  have h2 : LOStep b1 b2 := by
    apply LOStep.left seed
    · exact appended_term_not_root_redex (by simp [spineArgs, B])
    · exact LOStep.root s step (app B step)
  have h2Args : 3 ≤ (spineArgs b1).length := by
    simp [b1, spineArgs, B]
  have h2' := loSteps_lift_over_argument_suffix h2 h2Args suffix
  have h3 : LOStep b2 b3 :=
    LOStep.root (app B step) (app step (app B step)) seed
  have h3Args : 3 ≤ (spineArgs b2).length := by
    simp [b2, spineArgs]
  have h3' := loSteps_lift_over_argument_suffix h3 h3Args suffix
  have h4 : LOStep b3 b4 := by
    apply LOStep.left (towerZeroIteratorTail step seed)
    · exact appended_term_not_root_redex (by simp [spineArgs, B])
    · exact LOStep.root s step seed
  have h4Args : 3 ≤ (spineArgs b3).length := by
    simp [b3, spineArgs, B]
  have h4' := loSteps_lift_over_argument_suffix h4 h4Args suffix
  have h5 : LOStep b4
      (app (app seed (towerZeroIteratorTail step seed))
        (app (app step seed) (towerZeroIteratorTail step seed))) :=
    LOStep.root seed (app step seed) (towerZeroIteratorTail step seed)
  have h5Args : 3 ≤ (spineArgs b4).length := by
    simp [b4, spineArgs]
  have h5' := loSteps_lift_over_argument_suffix h5 h5Args suffix
  simpa [applyLOArguments, b1, b2, b3, b4, towerZeroIteratorTail,
    tower, A, B] using
      loSteps_trans h1' (loSteps_trans h2' (loSteps_trans h3'
        (loSteps_trans h4' h5')))

/-- A queue cell with tag `tag` and tail `tail` is the partial S-term
`S tag tail`; applying it to a step performs the native queue-cell split. -/
def b03QueueCell (tag tail : Tpl) : Tpl := app (app s tag) tail

/-- Control prefix used by the B03 tower-tag adapter. -/
def b03QueueStep : Tpl := app s (app s (tower 0))

/-- One pure-S queue-cell contraction remains LO under an arbitrary archive. -/
theorem b03_queue_cell_step_suffix_lo (tag tail step : Tpl)
    (suffix : List Tpl) :
    LOSteps
      (applyLOArguments (app (b03QueueCell tag tail) step) suffix)
      (applyLOArguments (app (app tag step) (app tail step)) suffix) := by
  have hroot : LOStep (app (b03QueueCell tag tail) step)
      (app (app tag step) (app tail step)) := by
    exact LOStep.root tag tail step
  have hargs : 3 ≤ (spineArgs (app (b03QueueCell tag tail) step)).length := by
    simp [b03QueueCell, spineArgs]
  exact loSteps_lift_over_argument_suffix hroot hargs suffix

/-- The two queue symbols currently tested by the B03 adapter. -/
def b03QueueTag : Bool → Tpl
  | false => tower 0
  | true => tower 1

/-- A finite word is represented by nested queue cells, ending in `tail`. -/
def b03QueueWord : List Bool → Tpl → Tpl
  | [], tail => tail
  | tag :: rest, tail =>
      b03QueueCell (b03QueueTag tag) (b03QueueWord rest tail)

/-- Argument terms generated by one queue-cell advance. The positive tag
retains three additional terms beyond the two shared iterator terms. -/
def b03QueueTagSuffix (tag : Bool) (tail : Tpl) : List Tpl :=
  let step := b03QueueStep
  let y := app tail step
  let innerTail := towerZeroIteratorTail step y
  if tag then
    let p := app (app (tower 0) step) y
    let yp := app y p
    let seed := app p yp
    let outerTail := towerZeroIteratorTail yp seed
    let outerSecond := app (app yp seed) outerTail
    [innerTail, app (app step y) innerTail, yp, outerTail, outerSecond]
  else
    [innerTail, app (app step y) innerTail]

/-- Suffix terms are prepended by later cursor advances, since each native
macro retains its output before the suffix already present. -/
def b03QueueWordSuffix : List Bool → Tpl → List Tpl
  | [], _ => []
  | tag :: rest, tail =>
      b03QueueWordSuffix rest tail ++
        b03QueueTagSuffix tag (b03QueueWord rest tail)

/-- If a relative tag is the old active queue cell applied to its step, then
running it as a new queue tag first contracts that old cell. The result exposes
the old tag before any new-tail data, for every added prefix and suffix. -/
theorem b03_relative_queue_context_replays_old_head
    (oldTag oldTail newTail step : Tpl) (pref suffix : List Tpl) :
    let y := app (b03QueueCell oldTag oldTail) step
    LOSteps
      (applyLOArguments
        (app (b03QueueCell (applyLOArguments y pref) newTail) step) suffix)
      (applyLOArguments
        (app (app oldTag step) (app oldTail step))
        (pref ++ step :: app newTail step :: suffix)) := by
  dsimp only
  let y := app (b03QueueCell oldTag oldTail) step
  let replaySuffix := pref ++ step :: app newTail step :: suffix
  have hnew := b03_queue_cell_step_suffix_lo
    (applyLOArguments y pref) newTail step suffix
  have hold := b03_queue_cell_step_suffix_lo
    oldTag oldTail step replaySuffix
  have hbridge :
      applyLOArguments
        (app (app (applyLOArguments y pref) step) (app newTail step)) suffix =
      applyLOArguments (app (b03QueueCell oldTag oldTail) step) replaySuffix := by
    change applyLOArguments
        (applyLOArguments (applyLOArguments y pref) [step, app newTail step])
        suffix = applyLOArguments y replaySuffix
    rw [applyLOArguments_append, applyLOArguments_append]
    simp [replaySuffix]
  rw [hbridge] at hnew
  exact loSteps_trans hnew hold

/-- The zero A02 tower tag also advances to the queue tail, retaining its
five-step iterator payload in the ordered argument suffix. -/
theorem b03_zero_tower_queue_advance_suffix_lo (tail : Tpl)
    (suffix : List Tpl) :
    let step := b03QueueStep
    let y := app tail step
    let iteratorTail := towerZeroIteratorTail step y
    LOSteps
      (applyLOArguments (app (b03QueueCell (tower 0) tail) step) suffix)
      (applyLOArguments
        (app (app y iteratorTail) (app (app step y) iteratorTail)) suffix) := by
  dsimp only
  let step := b03QueueStep
  let y := app tail step
  let iteratorTail := towerZeroIteratorTail step y
  have hcell := b03_queue_cell_step_suffix_lo (tower 0) tail step suffix
  have hzero :
      LOSteps (applyLOArguments (app (app (tower 0) step) y) suffix)
        (applyLOArguments
          (app (app y iteratorTail) (app (app step y) iteratorTail)) suffix) := by
    simpa [iteratorTail] using tower_zero_iterator_suffix_lo step y suffix
  exact loSteps_trans hcell hzero

/-- A positive A02 tower tag advances to the old queue tail after fifteen
strict-LO contractions. Generated tower terms remain in the ordered argument
suffix. This is only a queue-advance macro: the suffix is not yet decoded as a
cyclic-tag appendant. -/
theorem b03_positive_tower_queue_advance_suffix_lo (tail : Tpl)
    (suffix : List Tpl) :
    let step := b03QueueStep
    let y := app tail step
    let p := app (app (tower 0) step) y
    let yp := app y p
    let seed := app p yp
    let outerTail := towerZeroIteratorTail yp seed
    let outerSecond := app (app yp seed) outerTail
    let innerTail := towerZeroIteratorTail step y
    LOSteps
      (applyLOArguments (app (b03QueueCell (tower 1) tail) step) suffix)
      (applyLOArguments
        (app (app y innerTail) (app (app step y) innerTail))
        (yp :: outerTail :: outerSecond :: suffix)) := by
  dsimp only
  let step := b03QueueStep
  let x := app s (tower 0)
  let y := app tail step
  let p := app (app (tower 0) step) y
  let yp := app y p
  let seed := app p yp
  let outerTail := towerZeroIteratorTail yp seed
  let outerSecond := app (app yp seed) outerTail
  let innerTail := towerZeroIteratorTail step y
  have hcell := b03_queue_cell_step_suffix_lo (tower 1) tail step suffix
  have hpositive :
      LOSteps (applyLOArguments (app (app (tower 1) step) y) suffix)
        (applyLOArguments (app (app x p) yp) suffix) := by
    simpa [step, x, y, p, yp, b03QueueStep] using
      tower_positive_s_dispatch_suffix_lo 0 x y suffix
  have hpush :
      LOSteps (applyLOArguments (app (app x p) yp) suffix)
        (applyLOArguments (app (app (tower 0) yp) seed) suffix) := by
    simpa [x, yp, seed] using
      s_continuation_push_suffix_lo (tower 0) p yp suffix
  have houter :
      LOSteps (applyLOArguments (app (app (tower 0) yp) seed) suffix)
        (applyLOArguments (app (app seed outerTail) outerSecond) suffix) := by
    simpa [yp, seed, outerTail, outerSecond] using
      tower_zero_iterator_suffix_lo yp seed suffix
  let innerSuffix := yp :: outerTail :: outerSecond :: suffix
  have hinner :
      LOSteps
        (applyLOArguments (app (app (tower 0) step) y) innerSuffix)
        (applyLOArguments
          (app (app y innerTail) (app (app step y) innerTail)) innerSuffix) := by
    simpa [innerTail] using
      tower_zero_iterator_suffix_lo step y innerSuffix
  have houter_eq :
      applyLOArguments (app (app seed outerTail) outerSecond) suffix =
        applyLOArguments (app (app (tower 0) step) y) innerSuffix := by
    simp [applyLOArguments, innerSuffix, seed, yp, p]
  exact loSteps_trans hcell (loSteps_trans hpositive
    (loSteps_trans hpush (loSteps_trans houter
      (by rw [houter_eq]; exact hinner))))

/-- Either tower tag advances one cell to the active tail. The exact generated
arguments remain in order as an inert-to-the-left archive suffix. -/
theorem b03_queue_tag_advance_suffix_lo (tag : Bool) (tail : Tpl)
    (suffix : List Tpl) :
    LOSteps
      (applyLOArguments
        (app (b03QueueCell (b03QueueTag tag) tail) b03QueueStep) suffix)
      (applyLOArguments
        (app tail b03QueueStep)
        (b03QueueTagSuffix tag tail ++ suffix)) := by
  cases tag with
  | false =>
      simpa [b03QueueTag, b03QueueTagSuffix, applyLOArguments] using
        b03_zero_tower_queue_advance_suffix_lo tail suffix
  | true =>
      simpa [b03QueueTag, b03QueueTagSuffix, applyLOArguments] using
        b03_positive_tower_queue_advance_suffix_lo tail suffix

/-- Any finite T0/T1 queue advances its active cursor to the terminal tail
under strict LO. This is a finite deletion-by-cursor theorem; it does not say
that the retained archive suffix implements a production or a CTS phase. -/
theorem b03_queue_word_advance_suffix_lo (word : List Bool) (tail : Tpl)
    (suffix : List Tpl) :
    LOSteps
      (applyLOArguments
        (app (b03QueueWord word tail) b03QueueStep) suffix)
      (applyLOArguments
        (app tail b03QueueStep)
        (b03QueueWordSuffix word tail ++ suffix)) := by
  induction word generalizing suffix with
  | nil =>
      simpa [b03QueueWord, b03QueueWordSuffix] using
        (LOSteps.refl (applyLOArguments (app tail b03QueueStep) suffix))
  | cons tag rest ih =>
      have hhead := b03_queue_tag_advance_suffix_lo tag
        (b03QueueWord rest tail) suffix
      have hrest := ih
        (b03QueueTagSuffix tag (b03QueueWord rest tail) ++ suffix)
      simpa [b03QueueWord, b03QueueWordSuffix, List.append_assoc] using
        loSteps_trans hhead hrest

/-- The three arguments retained by the positive queue macro, in order. -/
def b03PositiveSuffixTerms (tail : Tpl) : List Tpl :=
  let step := b03QueueStep
  let y := app tail step
  let p := app (app (tower 0) step) y
  let yp := app y p
  let seed := app p yp
  let q := towerZeroIteratorTail yp seed
  [yp, q, app (app yp seed) q]

/-- For the concrete queue `Cell(T0, End)`, every retained positive-branch
suffix term contains `End`. Thus none is literally a closed tower tag; this
rules out only the direct-list decoder that treats these three terms as tags. -/
theorem b03_positive_suffix_terms_contain_end :
    List.Forall (fun t => 0 < occurrences 2 t)
      (b03PositiveSuffixTerms (b03QueueCell (tower 0) (hole 2))) := by
  simp [b03PositiveSuffixTerms, b03QueueStep, b03QueueCell,
    towerZeroIteratorTail, occurrences, tower, A, B]

/-- The two-step expansion of the three-S control. -/
def SSS : Tpl := app (app s s) s

theorem sss_three_argument_expand_lo (x y z : Tpl) :
    LOSteps
      (app (app (app SSS x) y) z)
      (app (app (app x y) (app (app s x) y)) z) := by
  let middle := app (app (app s x) (app s x)) y
  have hfirst :
      LOStep (app (app (app SSS x) y) z) (app middle z) := by
    apply LOStep.left z
    · exact appended_term_not_root_redex (by simp [SSS, spineArgs])
    · apply LOStep.left y
      · exact appended_term_not_root_redex (by simp [SSS, spineArgs])
      · exact LOStep.root s s x
  have hsecond :
      LOStep (app middle z)
        (app (app (app x y) (app (app s x) y)) z) := by
    apply LOStep.left z
    · exact appended_term_not_root_redex (by simp [middle, spineArgs])
    · exact LOStep.root x (app s x) y
  exact LOSteps.next hfirst (LOSteps.next hsecond (LOSteps.refl _))

theorem sss_three_argument_expand_suffix_lo (x y z : Tpl)
    (suffix : List Tpl) :
    LOSteps
      (applyLOArguments (app (app (app SSS x) y) z) suffix)
      (applyLOArguments (app (app (app x y) (app (app s x) y)) z) suffix) := by
  let middle := app (app (app s x) (app s x)) y
  have hfirst :
      LOStep (app (app (app SSS x) y) z) (app middle z) := by
    apply LOStep.left z
    · exact appended_term_not_root_redex (by simp [SSS, spineArgs])
    · apply LOStep.left y
      · exact appended_term_not_root_redex (by simp [SSS, spineArgs])
      · exact LOStep.root s s x
  have hfirstArgs : 3 ≤ (spineArgs (app (app (app SSS x) y) z)).length := by
    simp [SSS, spineArgs]
  have hfirst' := loSteps_lift_over_argument_suffix hfirst hfirstArgs suffix
  have hsecond :
      LOStep (app middle z)
        (app (app (app x y) (app (app s x) y)) z) := by
    apply LOStep.left z
    · exact appended_term_not_root_redex (by simp [middle, spineArgs])
    · exact LOStep.root x (app s x) y
  have hsecondArgs : 3 ≤ (spineArgs (app middle z)).length := by
    simp [middle, spineArgs]
  have hsecond' := loSteps_lift_over_argument_suffix hsecond hsecondArgs suffix
  simpa [applyLOArguments, middle] using loSteps_trans hfirst' hsecond'

/-- A three-S controller peels an S-shaped active payload, dispatches to its
left controller, and archives the right controller under any suffix. -/
theorem sss_control_peel_s_payload_suffix_lo (c d y z : Tpl)
    (suffix : List Tpl) :
    LOSteps
      (applyLOArguments
        (app (app (app SSS (app (app s c) d)) y) z) suffix)
      (applyLOArguments
        (app (app (app (app c y) (app d y))
          (app (app s (app (app s c) d)) y)) z) suffix) := by
  let payload := app (app s c) d
  let peeledTail := app (app s payload) y
  have hexpand := sss_three_argument_expand_suffix_lo payload y z suffix
  have hpush := s_continuation_push_suffix_lo c d y
    (peeledTail :: z :: suffix)
  simpa [payload, peeledTail, applyLOArguments, List.cons_append,
    List.append_assoc] using loSteps_trans hexpand hpush

def towerSControlStep (a b : Tpl) : Tpl :=
  app s (app (app s a) b)

def towerSPositivePushedResidual (k : Nat) (a b c d : Tpl) : Tpl :=
  let step := towerSControlStep a b
  let zero := app (app s c) d
  let predecessor := app (app (tower k) step) zero
  app (app (app a predecessor) (app b predecessor))
    (app zero predecessor)

def towerSZeroPushedResidual (a b c d : Tpl) : Tpl :=
  let step := towerSControlStep a b
  let zero := app (app s c) d
  let payload := app (app step (app B step)) zero
  app (app (app c payload) (app d payload)) (app (app step zero) payload)

theorem tower_positive_s_control_push_lo (k : Nat) (a b c d : Tpl) :
    LOSteps
      (app (app (tower (k + 1)) (towerSControlStep a b)) (app (app s c) d))
      (towerSPositivePushedResidual k a b c d) := by
  let step := towerSControlStep a b
  let zero := app (app s c) d
  let predecessor := app (app (tower k) step) zero
  have hdispatch := tower_positive_s_dispatch_lo k (app (app s a) b) zero
  have hpush := s_continuation_push_lo a b predecessor (app zero predecessor)
  simpa [towerSControlStep, towerSPositivePushedResidual, step, zero,
    predecessor] using
      loSteps_trans hdispatch (LOSteps.next hpush (LOSteps.refl _))

def sssPositiveActiveState (k : Nat) (b c d : Tpl) : Tpl :=
  towerSPositivePushedResidual k SSS b c d

def sssControlState (payload rightControl zeroControl : Tpl) : Tpl :=
  app (app (app SSS payload) (app rightControl payload))
    (app zeroControl payload)

def sssPositiveAccumulatedSuffix (k : Nat) (b c d : Tpl) : List Tpl :=
  let step := towerSControlStep SSS b
  let zero := app (app s c) d
  let p := app (app (tower (k + 1)) step) zero
  [app b p, app (app s p) (app b p), app zero p]

def sssPositiveHistory : Nat → (b c d : Tpl) → List Tpl
  | 0, _, _, _ => []
  | k + 1, b, c, d =>
      sssPositiveHistory k b c d ++ sssPositiveAccumulatedSuffix k b c d

def sssZeroBoundarySuffix (b c d : Tpl) : List Tpl :=
  let step := towerSControlStep SSS b
  let zero := app (app s c) d
  let p := app (app (tower 0) step) zero
  [app b p, app (app s p) (app b p), app zero p]

def sssZeroRearmedSuffix (b d : Tpl) (suffix : List Tpl) : List Tpl :=
  let step := towerSControlStep SSS b
  let zero := app (app s SSS) d
  let q := app (app step (app B step)) zero
  [app d q, app (app s q) (app d q), app (app step zero) q] ++
    (sssZeroBoundarySuffix b SSS d ++ suffix)

def sssZeroCycleSuffix (b d : Tpl) (suffix : List Tpl) : List Tpl :=
  let step := towerSControlStep SSS b
  let zero := app (app s SSS) d
  [app (app B step) zero] ++ sssZeroRearmedSuffix b d suffix

/-- With the three-S continuation, one active positive state dispatches its
predecessor into the same continuation again. The previous branch material
is retained as three appended arguments. This is not yet a zero/nonzero
machine instruction. -/
theorem sss_positive_active_decrement_lo (k : Nat) (b c d : Tpl)
    (suffix : List Tpl) :
    LOSteps
      (applyLOArguments (sssPositiveActiveState (k + 1) b c d) suffix)
      (applyLOArguments (sssPositiveActiveState k b c d)
        (sssPositiveAccumulatedSuffix k b c d ++ suffix)) := by
  let step := towerSControlStep SSS b
  let zero := app (app s c) d
  let p := app (app (tower (k + 1)) step) zero
  let predecessor := app (app (tower k) step) zero
  let generated := [app b p, app (app s p) (app b p), app zero p]
  have hexpand := sss_three_argument_expand_suffix_lo p (app b p)
    (app zero p) suffix
  have hdispatch' := tower_positive_s_dispatch_suffix_lo k
    (app (app s SSS) b) zero (generated ++ suffix)
  have hpush := s_continuation_push_suffix_lo SSS b predecessor
    (app zero predecessor :: generated ++ suffix)
  simpa [sssPositiveActiveState, sssPositiveAccumulatedSuffix,
    towerSPositivePushedResidual, towerSControlStep, applyLOArguments,
    step, zero, p, predecessor, generated, List.cons_append,
    List.append_assoc] using
      loSteps_trans hexpand (loSteps_trans hdispatch' hpush)

/-- Every positive tower counter reaches the zero-boundary active state after
finitely many repeated six-step descents; all old branch terms remain in the
ordered suffix. -/
theorem sss_positive_active_descent_lo (n : Nat) (b c d : Tpl)
    (suffix : List Tpl) :
    LOSteps
      (applyLOArguments (sssPositiveActiveState n b c d) suffix)
      (applyLOArguments (sssPositiveActiveState 0 b c d)
        (sssPositiveHistory n b c d ++ suffix)) := by
  induction n generalizing suffix with
  | zero => exact LOSteps.refl _
  | succ n ih =>
      have hstep := sss_positive_active_decrement_lo n b c d suffix
      have htail := ih (sssPositiveAccumulatedSuffix n b c d ++ suffix)
      simpa [sssPositiveHistory, List.append_assoc] using
        loSteps_trans hstep htail

theorem tower_zero_s_control_push_lo (a b c d : Tpl) :
    LOSteps
      (app (app (tower 0) (towerSControlStep a b)) (app (app s c) d))
      (towerSZeroPushedResidual a b c d) := by
  let step := towerSControlStep a b
  let zero := app (app s c) d
  let payload := app (app step (app B step)) zero
  have hdispatch := tower_zero_iterator_lo step zero
  have hpush := s_continuation_push_lo c d payload (app (app step zero) payload)
  simpa [towerSControlStep, towerSZeroPushedResidual, step, zero, payload] using
    loSteps_trans hdispatch (LOSteps.next hpush (LOSteps.refl _))

/-- The zero-control transition also remains strict LO under an arbitrary
archived argument suffix. -/
theorem tower_zero_s_control_push_suffix_lo (a b c d : Tpl)
    (suffix : List Tpl) :
    LOSteps
      (applyLOArguments
        (app (app (tower 0) (towerSControlStep a b)) (app (app s c) d))
        suffix)
      (applyLOArguments (towerSZeroPushedResidual a b c d) suffix) := by
  let step := towerSControlStep a b
  let zero := app (app s c) d
  let payload := app (app step (app B step)) zero
  let selected := app (app step zero) payload
  have hiterator := tower_zero_iterator_suffix_lo step zero suffix
  have hiterator' :
      LOSteps
        (applyLOArguments (app (app (tower 0) step) zero) suffix)
        (applyLOArguments (app (app zero payload) selected) suffix) := by
    simpa [payload, selected, towerZeroIteratorTail, applyLOArguments] using
      hiterator
  have hroot : LOStep (app zero payload)
      (app (app c payload) (app d payload)) :=
    LOStep.root c d payload
  have hargs : 3 ≤ (spineArgs (app zero payload)).length := by
    simp [spineArgs, zero]
  have hdispatch := loSteps_lift_over_argument_suffix hroot hargs
    (selected :: suffix)
  simpa [towerSControlStep, towerSZeroPushedResidual, step, zero, payload,
    selected, applyLOArguments] using loSteps_trans hiterator' hdispatch

/-- The zero-iterator tail re-expands into the three-S control after two
strict LO contractions, preserving any arguments already to its right. -/
theorem sss_zero_payload_unfold_suffix_lo (b d : Tpl)
    (suffix : List Tpl) :
    LOSteps
      (applyLOArguments
        (towerZeroIteratorTail (towerSControlStep SSS b) (app (app s SSS) d))
        suffix)
      (applyLOArguments
        (app (app (app SSS (app (app s SSS) d))
          (app b (app (app s SSS) d)))
          (app (app B (towerSControlStep SSS b)) (app (app s SSS) d)))
        suffix) := by
  let step := towerSControlStep SSS b
  let zero := app (app s SSS) d
  let generated := app (app B step) zero
  have hfirst := s_continuation_push_suffix_lo
    (app (app s SSS) b) (app B step) zero suffix
  have hsecond := s_continuation_push_suffix_lo SSS b zero
    (generated :: suffix)
  simpa [towerZeroIteratorTail, towerSControlStep, step, zero, generated,
    applyLOArguments] using loSteps_trans hfirst hsecond

/-- At the zero boundary, the SSS continuation expands into three archived
arguments; the zero iterator then dispatches to its exact zero residual. -/
theorem sss_zero_boundary_transition_lo (b c d : Tpl)
    (suffix : List Tpl) :
    LOSteps
      (applyLOArguments (sssPositiveActiveState 0 b c d) suffix)
      (applyLOArguments (towerSZeroPushedResidual SSS b c d)
        (sssZeroBoundarySuffix b c d ++ suffix)) := by
  let step := towerSControlStep SSS b
  let zero := app (app s c) d
  let p := app (app (tower 0) step) zero
  let generated := [app b p, app (app s p) (app b p), app zero p]
  have hexpand := sss_three_argument_expand_suffix_lo p (app b p)
    (app zero p) suffix
  have hzero := tower_zero_s_control_push_suffix_lo SSS b c d
    (generated ++ suffix)
  simpa [sssPositiveActiveState, towerSPositivePushedResidual,
    sssZeroBoundarySuffix, towerSControlStep, step, zero, p, generated,
    applyLOArguments] using loSteps_trans hexpand hzero

/-- When the selected zero continuation is itself `SSS`, the zero boundary
re-arms the same three-S control with a new payload and retains both batches
of generated arguments. -/
theorem sss_zero_rearm_lo (b d : Tpl) (suffix : List Tpl) :
    LOSteps
      (applyLOArguments (sssPositiveActiveState 0 b SSS d) suffix)
      (applyLOArguments
        (sssControlState (app (app s SSS) d) b
          (app B (towerSControlStep SSS b)))
        (sssZeroRearmedSuffix b d suffix)) := by
  let step := towerSControlStep SSS b
  let zero := app (app s SSS) d
  let p := app (app (tower 0) step) zero
  let q := app (app step (app B step)) zero
  let oldArchive := sssZeroBoundarySuffix b SSS d
  let newArchive :=
    [app d q, app (app s q) (app d q), app (app step zero) q]
  have hboundary := sss_zero_boundary_transition_lo b SSS d suffix
  have hexpand := sss_three_argument_expand_suffix_lo q (app d q)
    (app (app step zero) q) (oldArchive ++ suffix)
  have hexpand' :
      LOSteps
        (applyLOArguments (towerSZeroPushedResidual SSS b SSS d)
          (oldArchive ++ suffix))
        (applyLOArguments q (newArchive ++ oldArchive ++ suffix)) := by
    simpa [towerSZeroPushedResidual, towerSControlStep, step, zero, q,
      newArchive, applyLOArguments, List.append_assoc] using hexpand
  have hunfold := sss_zero_payload_unfold_suffix_lo b d
    (newArchive ++ oldArchive ++ suffix)
  simpa [sssPositiveActiveState, sssZeroRearmedSuffix, sssZeroBoundarySuffix,
    sssControlState, towerSControlStep, towerSPositivePushedResidual,
    step, zero, p, q, newArchive, oldArchive, applyLOArguments,
    List.append_assoc] using
      loSteps_trans hboundary (loSteps_trans hexpand' hunfold)

/-- The re-armed zero payload is not a payload in the original tower-counter
encoding: that encoding always has four arguments on its S spine, while the
new zero payload has only two. This rules out direct reuse of that counter
decoder after re-arming; it says nothing about a different decoder. -/
theorem sss_zero_rearm_payload_ne_tower_counter
    (k : Nat) (step seed d : Tpl) :
    app (app s SSS) d ≠ app (app (tower k) step) seed := by
  intro h
  have hlength := congrArg (fun t => (spineArgs t).length) h
  have htower (n : Nat) : (spineArgs (tower n)).length = 2 := by
    induction n with
    | zero => simp [tower, A, B, spineArgs]
    | succ n ih => simp [tower, B, spineArgs]
  have hleft : (spineArgs (app (app s SSS) d)).length = 2 := by
    simp [spineArgs]
  have hright : (spineArgs (app (app (tower k) step) seed)).length = 4 := by
    simp [spineArgs, htower]
  rw [hleft, hright] at hlength
  omega

/-- After one further zero-cycle peel, the payload is `b` applied to the
re-armed zero payload. If `b` has at most two spine arguments, this still
cannot be decoded by the original tower-counter representation, whose spine
has exactly four arguments. -/
theorem sss_zero_cycle_payload_ne_tower_counter
    (b d : Tpl) (hb : (spineArgs b).length ≤ 2)
    (k : Nat) (step seed : Tpl) :
    app b (app (app s SSS) d) ≠ app (app (tower k) step) seed := by
  intro h
  have hlength := congrArg (fun t => (spineArgs t).length) h
  have htower (n : Nat) : (spineArgs (tower n)).length = 2 := by
    induction n with
    | zero => simp [tower, A, B, spineArgs]
    | succ n ih => simp [tower, B, spineArgs]
  have hleft : (spineArgs (app b (app (app s SSS) d))).length ≤ 3 := by
    simp [spineArgs, List.length_append]
    omega
  have hright : (spineArgs (app (app (tower k) step) seed)).length = 4 := by
    simp [spineArgs, htower]
  rw [hright] at hlength
  omega

/-- The re-armed zero payload exposes a second SSS control state after three
more contractions, with the remaining branches appended to the archive. -/
theorem sss_zero_cycle_lo (b d : Tpl) (suffix : List Tpl) :
    LOSteps
      (applyLOArguments
        (sssControlState (app (app s SSS) d) b
          (app B (towerSControlStep SSS b)))
        (sssZeroRearmedSuffix b d suffix))
      (applyLOArguments
        (sssControlState (app b (app (app s SSS) d)) d
          (app s (app (app s SSS) d)))
        (sssZeroCycleSuffix b d suffix)) := by
  let step := towerSControlStep SSS b
  let zero := app (app s SSS) d
  let payload := app b zero
  let selected := app (app B step) zero
  let currentSuffix := sssZeroRearmedSuffix b d suffix
  let newTail := [app (app s zero) payload, selected]
  have hexpand := sss_three_argument_expand_suffix_lo zero payload selected
    currentSuffix
  have hpush := s_continuation_push_suffix_lo SSS d payload
    (app (app s zero) payload :: selected :: currentSuffix)
  simpa [sssControlState, sssZeroCycleSuffix, sssZeroRearmedSuffix,
    sssZeroBoundarySuffix, towerSControlStep, step, zero, payload, selected,
    currentSuffix, newTail, applyLOArguments, List.cons_append,
    List.append_assoc] using loSteps_trans hexpand hpush

def rightmostArg : Tpl → Tpl
  | .app _ r => r
  | t => t

/-- After the first zero-cycle peel, the active SSS skeleton cannot be an
original tower-counter state: its final branch has only two spine arguments,
whereas every state in `sssPositiveActiveState` has three. This rules out
direct re-entry to that exact countdown family, but not a different decoder. -/
theorem sss_zero_cycle_state_ne_positive_active
    (k : Nat) (b d c e : Tpl) :
    sssControlState (app b (app (app s SSS) d)) d
      (app s (app (app s SSS) d)) ≠
    sssPositiveActiveState k d c e := by
  intro h
  have hbranch := congrArg rightmostArg h
  have hlength := congrArg (fun t => (spineArgs t).length) hbranch
  simp [rightmostArg, sssControlState, sssPositiveActiveState,
    towerSPositivePushedResidual, towerSControlStep, spineArgs] at hlength

/-- With the four-leaf continuation `S SSS` on both zero-control fields, the
re-armed state admits a second exact peel while preserving the archive. -/
theorem sss_zero_double_cycle_lo (suffix : List Tpl) :
    let lift := app s SSS
    let zero := app (app s SSS) lift
    let step := towerSControlStep SSS lift
    LOSteps
      (applyLOArguments
        (sssControlState zero lift (app B step))
        (sssZeroRearmedSuffix lift lift suffix))
      (applyLOArguments
        (app (app (app
          (app SSS (app lift (app lift zero)))
          (app zero (app lift (app lift zero))))
          (app (app s (app lift zero)) (app lift (app lift zero))))
          (app (app s zero) (app lift zero)))
        (sssZeroCycleSuffix lift lift suffix)) := by
  let lift := app s SSS
  let zero := app (app s SSS) lift
  let step := towerSControlStep SSS lift
  let p1 := app lift zero
  let p2 := app lift p1
  have hfirst := sss_zero_cycle_lo lift lift suffix
  have hsecond := sss_control_peel_s_payload_suffix_lo SSS zero
    (app lift p1) (app (app s zero) p1)
    (sssZeroCycleSuffix lift lift suffix)
  simpa [lift, zero, step, p1, p2] using loSteps_trans hfirst hsecond

/-- The third peel is still possible, but it produces a payload with three
spine arguments rather than the two-argument shape of the generic lemma. -/
theorem sss_zero_triple_cycle_lo (suffix : List Tpl) :
    let lift := app s SSS
    let zero := app (app s SSS) lift
    let p1 := app lift zero
    let p2 := app lift p1
    let archive := [app (app s zero) p1] ++ sssZeroCycleSuffix lift lift suffix
    LOSteps
      (applyLOArguments
        (app (app (app SSS p2) (app zero p2)) (app (app s p1) p2))
        archive)
      (applyLOArguments
        (app (app (app (app SSS (app zero p2)) (app p1 (app zero p2)))
          (app (app s p2) (app zero p2))) (app (app s p1) p2))
        archive) := by
  let lift := app s SSS
  let zero := app (app s SSS) lift
  let p1 := app lift zero
  let p2 := app lift p1
  let archive := [app (app s zero) p1] ++ sssZeroCycleSuffix lift lift suffix
  simpa [lift, zero, p1, p2, archive] using
    sss_control_peel_s_payload_suffix_lo SSS p1 (app zero p2)
      (app (app s p1) p2) archive

/-- The post-third-peel payload cannot match the exact two-argument S shape. -/
theorem sss_zero_triple_payload_spine_arity :
    let lift := app s SSS
    let zero := app (app s SSS) lift
    let p1 := app lift zero
    let p2 := app lift p1
    (spineArgs (app zero p2)).length = 3 := by
  simp [spineArgs]

theorem sss_zero_triple_payload_ne_two_argument (c d : Tpl) :
    let lift := app s SSS
    let zero := app (app s SSS) lift
    let p1 := app lift zero
    let p2 := app lift p1
    app zero p2 ≠ app (app s c) d := by
  intro lift zero p1 p2 h
  have hlength := congrArg (fun t => (spineArgs t).length) h
  rw [sss_zero_triple_payload_spine_arity] at hlength
  simp [spineArgs] at hlength

theorem headStepSafe_to_loStep {a b : Tpl} (h : HeadStepSafe a b) :
    LOStep a b := by
  induction h with
  | root x y z => exact LOStep.root x y z
  | left r hroot hs ih => exact LOStep.left r hroot ih

theorem headStepsSafe_to_loSteps {a b : Tpl} (h : HeadStepsSafe a b) :
    LOSteps a b := by
  induction h with
  | refl t => exact LOSteps.refl t
  | next hs ht ih => exact LOSteps.next (headStepSafe_to_loStep hs) ih

theorem selector_positive_adapter_lo_trace (k : Nat) :
    LOSteps (substitute adapterSubstitution (select (k + 1)))
      (positiveAdapterConfig k) :=
  headStepsSafe_to_loSteps (selector_positive_adapter_safe_trace k)

theorem selector_zero_adapter_lo_trace :
    LOSteps (substitute adapterSubstitution (select 0)) zeroAdapterConfig :=
  headStepsSafe_to_loSteps selector_zero_adapter_safe_trace

theorem passiveRegisterFrame_lo_step {register a b : Tpl}
    (hn : NoRedex register) (h : LOStep a b) :
    LOStep (passiveRegisterFrame register a) (passiveRegisterFrame register b) := by
  have hleft : NoRedex (app s register) := by
    refine ⟨trivial, hn, ?_⟩
    intro x y z h
    cases h
  have hroot : ∀ x y z,
      app (app s register) a ≠ app (app (app s x) y) z := by
    intro x y z h
    cases h
  exact LOStep.right (app s register) hroot hleft h

theorem passiveRegisterFrame_lo_steps {register a b : Tpl}
    (hn : NoRedex register) (h : LOSteps a b) :
    LOSteps (passiveRegisterFrame register a) (passiveRegisterFrame register b) := by
  induction h with
  | refl t => exact LOSteps.refl _
  | next hs ht ih => exact LOSteps.next (passiveRegisterFrame_lo_step hn hs) ih

theorem tower_positive_s_control_push_framed_lo (register : Tpl)
    (hn : NoRedex register) (k : Nat) (a b c d : Tpl) :
    LOSteps
      (passiveRegisterFrame register
        (app (app (tower (k + 1)) (towerSControlStep a b)) (app (app s c) d)))
      (passiveRegisterFrame register
        (towerSPositivePushedResidual k a b c d)) :=
  passiveRegisterFrame_lo_steps hn (tower_positive_s_control_push_lo k a b c d)

theorem tower_zero_s_control_push_framed_lo (register : Tpl)
    (hn : NoRedex register) (a b c d : Tpl) :
    LOSteps
      (passiveRegisterFrame register
        (app (app (tower 0) (towerSControlStep a b)) (app (app s c) d)))
      (passiveRegisterFrame register (towerSZeroPushedResidual a b c d)) :=
  passiveRegisterFrame_lo_steps hn (tower_zero_s_control_push_lo a b c d)

/-- The tower iterator recurrence remains a strict LO trace with an inert
register stored in the outer frame. -/
theorem tower_positive_iterator_framed_lo (register : Tpl)
    (hn : NoRedex register) (k : Nat) (step seed : Tpl) :
    LOSteps
      (passiveRegisterFrame register (app (app (tower (k + 1)) step) seed))
      (passiveRegisterFrame register
        (app (app step seed) (app (app (tower k) step) seed))) :=
  passiveRegisterFrame_lo_steps hn (tower_positive_iterator_lo k step seed)

theorem tower_positive_s_dispatch_framed_lo (register : Tpl)
    (hn : NoRedex register) (k : Nat) (x y : Tpl) :
    LOSteps
      (passiveRegisterFrame register
        (app (app (tower (k + 1)) (app s x)) y))
      (passiveRegisterFrame register
        (app (app x (app (app (tower k) (app s x)) y))
          (app y (app (app (tower k) (app s x)) y)))) :=
  passiveRegisterFrame_lo_steps hn (tower_positive_s_dispatch_lo k x y)

/-- The distinct zero-tower base trace also retains the passive outer field. -/
theorem tower_zero_iterator_framed_lo (register : Tpl)
    (hn : NoRedex register) (step seed : Tpl) :
    LOSteps
      (passiveRegisterFrame register (app (app (tower 0) step) seed))
      (passiveRegisterFrame register
        (app (app seed (towerZeroIteratorTail step seed))
          (app (app step seed) (towerZeroIteratorTail step seed)))) :=
  passiveRegisterFrame_lo_steps hn (tower_zero_iterator_lo step seed)

/-- The partial prefix B=S S is normal and cannot form a root redex after
adding one argument. -/
theorem b_frame_lo_step {a b : Tpl} (h : LOStep a b) :
    LOStep (app B a) (app B b) := by
  apply LOStep.right B ?_ (by simp [B, NoRedex]) h
  intro x y z hroot
  simp [B] at hroot

theorem b_frame_lo_steps {a b : Tpl} (h : LOSteps a b) :
    LOSteps (app B a) (app B b) := by
  induction h with
  | refl t => exact LOSteps.refl _
  | next hs ht ih => exact LOSteps.next (b_frame_lo_step hs) ih

/-- Base residual after the zero-tower iterator trace at step=seed=S. -/
def towerSSZeroResidual : Tpl :=
  let tail := app (app s (app B s)) s
  app (app s tail) (app (app s s) tail)

/-- The `n`-fold B-frame around the fixed zero residual. -/
def towerSSIteratedOutput : Nat → Tpl
  | 0 => towerSSZeroResidual
  | n + 1 => app B (towerSSIteratedOutput n)

theorem towerSSIteratedOutput_no_redex (n : Nat) :
    NoRedex (towerSSIteratedOutput n) := by
  induction n with
  | zero => simp [towerSSIteratedOutput, towerSSZeroResidual, NoRedex, B]
  | succ n ih => simp [towerSSIteratedOutput, NoRedex, B, ih]

/-- At step=seed=S, every tower completely reduces under strict LO to the
explicit zero residual nested under exactly n inert B frames. -/
theorem tower_ss_lo_iterates (n : Nat) :
    LOSteps (app (app (tower n) s) s) (towerSSIteratedOutput n) := by
  induction n with
  | zero =>
      simpa [towerSSIteratedOutput, towerSSZeroResidual,
        towerZeroIteratorTail] using tower_zero_iterator_lo s s
  | succ n ih =>
      have hpositive := tower_positive_iterator_lo n s s
      have hwrapped := b_frame_lo_steps ih
      simpa [tower, B, towerSSIteratedOutput] using
        loSteps_trans hpositive hwrapped

theorem selector_positive_adapter_framed_lo_trace (register : Tpl)
    (hn : NoRedex register) (k : Nat) :
    LOSteps
      (passiveRegisterFrame register
        (substitute adapterSubstitution (select (k + 1))))
      (passiveRegisterFrame register (positiveAdapterConfig k)) :=
  passiveRegisterFrame_lo_steps hn (selector_positive_adapter_lo_trace k)

theorem selector_zero_adapter_framed_lo_trace (register : Tpl)
    (hn : NoRedex register) :
    LOSteps
      (passiveRegisterFrame register
        (substitute adapterSubstitution (select 0)))
      (passiveRegisterFrame register zeroAdapterConfig) :=
  passiveRegisterFrame_lo_steps hn selector_zero_adapter_lo_trace

theorem zero_adapter_no_register : occurrences 2 zeroAdapterConfig = 0 := by
  simp [zeroAdapterConfig, adapterZ, adapterW, adapterU, B, occurrences]

theorem positive_adapter_no_register (k : Nat) :
    occurrences 2 (positiveAdapterConfig k) = 0 := by
  simp [positiveAdapterConfig, adapterV, adapterU, B, occurrences,
    tower_has_no_holes]

theorem passiveRegisterFrame_occurrences (i : Nat) (body : Tpl) :
    occurrences i (passiveRegisterFrame (hole i) body) = 1 + occurrences i body := by
  simp [passiveRegisterFrame, occurrences]

theorem zero_framed_register_occurrences :
    occurrences 2 (passiveRegisterFrame (hole 2) zeroAdapterConfig) = 1 := by
  rw [passiveRegisterFrame_occurrences, zero_adapter_no_register]

theorem positive_framed_register_occurrences (k : Nat) :
    occurrences 2 (passiveRegisterFrame (hole 2) (positiveAdapterConfig k)) = 1 := by
  rw [passiveRegisterFrame_occurrences, positive_adapter_no_register]

def tplLeft : Tpl → Tpl
  | .app l _ => l
  | t => t

def tplRight : Tpl → Tpl
  | .app _ r => r
  | t => t

theorem framed_adapter_config_injective :
    Function.Injective (fun p : Tpl × AdapterBranch =>
      passiveRegisterFrame p.1 (adapterBranchBody p.2)) := by
  intro p q h
  have hLeft := congrArg tplLeft h
  have hBody := congrArg tplRight h
  simp [passiveRegisterFrame, tplLeft] at hLeft
  simp [passiveRegisterFrame, tplRight] at hBody
  have hBranch := adapterBranchBody_injective hBody
  exact Prod.ext hLeft hBranch

/-- Two passive fields, such as a program label and the untested counter,
wrapped around the active selector body. -/
def passiveRegisterPair (register label body : Tpl) : Tpl :=
  passiveRegisterFrame register (passiveRegisterFrame label body)

theorem passiveRegisterPair_lo_steps {register label a b : Tpl}
    (hregister : NoRedex register) (hlabel : NoRedex label)
    (h : LOSteps a b) :
    LOSteps (passiveRegisterPair register label a)
      (passiveRegisterPair register label b) := by
  exact passiveRegisterFrame_lo_steps hregister
    (passiveRegisterFrame_lo_steps hlabel h)

theorem lo_step_is_step {a b : Tpl} (h : LOStep a b) : Step a b := by
  induction h with
  | root x y z => exact Step.root x y z
  | left r _ hs ih => exact Step.left r ih
  | right l _ _ hs ih => exact Step.right l ih

theorem no_redex_no_lo_step {a b : Tpl} (h : NoRedex a) :
    ¬ LOStep a b := by
  intro hs
  exact no_redex_no_step h (lo_step_is_step hs)

theorem passiveRegisterFrame_lo_step_decompose {register body out : Tpl}
    (hn : NoRedex register)
    (h : LOStep (passiveRegisterFrame register body) out) :
    ∃ body', LOStep body body' ∧ out = passiveRegisterFrame register body' := by
  have hleft : NoRedex (app s register) := by
    refine ⟨trivial, hn, ?_⟩
    intro x y z h
    cases h
  cases h with
  | left r hroot hs =>
      exact False.elim (no_redex_no_lo_step hleft hs)
  | right l hroot hl hs =>
      exact ⟨_, hs, rfl⟩

theorem passiveRegisterPair_lo_step_decompose
    {register label body out : Tpl}
    (hregister : NoRedex register) (hlabel : NoRedex label)
    (h : LOStep (passiveRegisterPair register label body) out) :
    ∃ body', LOStep body body' ∧
      out = passiveRegisterPair register label body' := by
  have hleft : NoRedex (app s register) := by
    refine ⟨trivial, hregister, ?_⟩
    intro x y z h
    cases h
  cases h with
  | left r hroot hs =>
      exact False.elim (no_redex_no_lo_step hleft hs)
  | right l hroot hl hs =>
      obtain ⟨body', hbody, hout⟩ :=
        passiveRegisterFrame_lo_step_decompose hlabel hs
      exact ⟨body', hbody, congrArg (passiveRegisterFrame register) hout⟩

theorem passiveRegisterPair_injective :
    Function.Injective (fun p : (Tpl × Tpl) × Tpl =>
      passiveRegisterPair p.1.1 p.1.2 p.2) := by
  intro p q h
  have hOuterRegister := congrArg (fun t => tplRight (tplLeft t)) h
  have hInnerRegister := congrArg (fun t => tplRight (tplLeft (tplRight t))) h
  have hBody := congrArg (fun t => tplRight (tplRight t)) h
  simp [passiveRegisterPair, passiveRegisterFrame, tplLeft, tplRight]
    at hOuterRegister hInnerRegister hBody
  exact Prod.ext (Prod.ext hOuterRegister hInnerRegister) hBody

theorem passiveTowerPair_lo_steps (m n : Nat) {a b : Tpl}
    (h : LOSteps a b) :
    LOSteps (passiveRegisterPair (tower m) (tower n) a)
      (passiveRegisterPair (tower m) (tower n) b) :=
  passiveRegisterPair_lo_steps (tower_no_redex m) (tower_no_redex n) h

#print axioms selector_positive_trace
#print axioms selector_zero_trace
#print axioms selector_positive_safe_trace
#print axioms selector_zero_safe_trace
#print axioms headStepSafe_substitute
#print axioms selector_positive_adapter_safe_trace
#print axioms selector_zero_adapter_safe_trace
#print axioms selector_positive_adapter_lo_trace
#print axioms selector_zero_adapter_lo_trace
#print axioms selector_positive_adapter_framed_lo_trace
#print axioms selector_zero_adapter_framed_lo_trace
#print axioms passiveRegisterPair_lo_steps
#print axioms passiveRegisterFrame_lo_step_decompose
#print axioms passiveRegisterPair_lo_step_decompose
#print axioms passiveRegisterPair_injective
#print axioms tower_positive_iterator_lo
#print axioms tower_zero_iterator_lo
#print axioms tower_positive_s_dispatch_lo
#print axioms tower_s_dispatch_selects_marker
#print axioms tower_positive_s_dispatch_residual_lo
#print axioms tower_zero_s_dispatch_residual_lo
#print axioms tower_s_dispatch_two_args
#print axioms tower_s_dispatch_marker_counts
#print axioms s_continuation_push_lo
#print axioms s_continuation_push_suffix_lo
#print axioms tower_positive_s_dispatch_suffix_lo
#print axioms tower_zero_iterator_suffix_lo
#print axioms b03_queue_cell_step_suffix_lo
#print axioms b03_queue_tag_advance_suffix_lo
#print axioms b03_queue_word_advance_suffix_lo
#print axioms b03_relative_queue_context_replays_old_head
#print axioms b03_zero_tower_queue_advance_suffix_lo
#print axioms b03_positive_tower_queue_advance_suffix_lo
#print axioms b03_positive_suffix_terms_contain_end
#print axioms sss_three_argument_expand_lo
#print axioms sss_control_peel_s_payload_suffix_lo
#print axioms sss_positive_active_decrement_lo
#print axioms sss_positive_active_descent_lo
#print axioms tower_positive_s_control_push_lo
#print axioms tower_zero_s_control_push_lo
#print axioms tower_zero_s_control_push_suffix_lo
#print axioms sss_zero_boundary_transition_lo
#print axioms sss_zero_payload_unfold_suffix_lo
#print axioms sss_zero_rearm_lo
#print axioms sss_zero_cycle_lo
#print axioms sss_zero_double_cycle_lo
#print axioms sss_zero_triple_cycle_lo
#print axioms sss_zero_triple_payload_spine_arity
#print axioms sss_zero_triple_payload_ne_two_argument
#print axioms sss_zero_rearm_payload_ne_tower_counter
#print axioms sss_zero_cycle_payload_ne_tower_counter
#print axioms sss_zero_cycle_state_ne_positive_active
#print axioms tower_positive_s_control_push_framed_lo
#print axioms tower_zero_s_control_push_framed_lo
#print axioms tower_positive_iterator_framed_lo
#print axioms tower_positive_s_dispatch_framed_lo
#print axioms tower_zero_iterator_framed_lo
#print axioms b_frame_lo_steps
#print axioms tower_ss_lo_iterates
#print axioms towerSSIteratedOutput_no_redex
#print axioms passiveTowerPair_lo_steps
#print axioms head_steps_are_s_steps
#print axioms selector_zero_trace_substitutes
#print axioms selector_positive_trace_substitutes
#print axioms zero_residual_occurrences
#print axioms positive_residual_occurrences
#print axioms zero_call_signature
#print axioms positive_call_signature
#print axioms zero_retains_register_copies
#print axioms selector_zero_register_trace
#print axioms selector_positive_register_trace
#print axioms substituted_tower_has_no_register_data
#print axioms positive_retains_register_copies
#print axioms selector_zero_adapter_trace
#print axioms selector_positive_adapter_trace
#print axioms tower_tpl_leaves
#print axioms positive_adapter_leaves
#print axioms adapter_leaf_mod_four_distinguishes
#print axioms positive_adapter_config_injective
#print axioms zero_adapter_ne_positive_adapter
#print axioms adapterBranchBody_injective
#print axioms no_head_step_s_one
#print axioms twoRailFrame_head_irreducible
#print axioms selector_zero_framed_trace
#print axioms selector_positive_framed_trace
#print axioms passiveRegisterFrame_head_irreducible
#print axioms passiveRegisterFrame_lo_step
#print axioms passiveRegisterFrame_lo_steps
#print axioms tower_no_redex
#print axioms no_redex_no_step
#print axioms zero_framed_register_occurrences
#print axioms positive_framed_register_occurrences
#print axioms framed_adapter_config_injective

end Lemora.PureS.A01
