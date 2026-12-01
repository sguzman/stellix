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

#print axioms selector_positive_trace
#print axioms selector_zero_trace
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
