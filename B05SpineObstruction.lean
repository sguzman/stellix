import Mathlib

namespace Lemora.PureS.B05

inductive Term where
  | s : Term
  | app : Term → Term → Term

open Term

inductive Step : Term → Term → Prop where
  | root (x y z : Term) :
      Step (app (app (app s x) y) z) (app (app x z) (app y z))
  | left {a b : Term} (r : Term) : Step a b → Step (app a r) (app b r)
  | right (l : Term) {a b : Term} : Step a b → Step (app l a) (app l b)

inductive Steps : Term → Term → Prop where
  | refl (t : Term) : Steps t t
  | next {a b c : Term} : Step a b → Steps b c → Steps a c

def spine : Term → Nat
  | s => 0
  | app l _ => spine l + 1

theorem step_spine_under_three {a b : Term} (h : Step a b)
    (ha : spine a < 3) : spine b = spine a := by
  induction h with
  | root x y z => simp [spine] at ha
  | left r hs ih =>
    simp only [spine] at ha ⊢
    rw [ih (by omega)]
  | right l hs ih => rfl

/-- Every S contraction preserves the predicate that the left spine
has length at least two. -/
theorem step_spine_ge_two {a b : Term} (h : Step a b)
    (ha : 2 ≤ spine a) : 2 ≤ spine b := by
  induction h with
  | root x y z => simp [spine]
  | left r hs ih =>
    rename_i ca cb
    simp only [spine] at ha ⊢
    by_cases hx : 2 ≤ spine ca
    · have hb := ih hx
      omega
    · have heq := step_spine_under_three hs (by omega)
      rw [heq]
      exact ha
  | right l hs ih => exact ha

theorem steps_spine_ge_two {a b : Term} (h : Steps a b)
    (ha : 2 ≤ spine a) : 2 ≤ spine b := by
  induction h with
  | refl t => exact ha
  | next hs ht ih => exact ih (step_spine_ge_two hs ha)

/-- A term applied to three arguments cannot reduce to the one-argument
shape `S w`, regardless of its arguments or reduction order. -/
theorem no_steps_to_single_s_application (G x y z w : Term) :
    ¬ Steps (app (app (app G x) y) z) (app s w) := by
  intro h
  have hstart : 2 ≤ spine (app (app (app G x) y) z) := by simp [spine]
  have hend := steps_spine_ge_two h hstart
  simp [spine] at hend

/-- The published finite-algebra Rule 110 polynomial has exactly this
one-argument S output shape, so it cannot be the result of an S-reduction
from any three-argument gate application. -/
def rule110Term (x y z : Term) : Term :=
  app s (app (app s (app y x))
    (app (app s (app y z)) (app (app s (app z y)) s)))

theorem no_steps_to_rule110Term (G x y z : Term) :
    ¬ Steps (app (app (app G x) y) z) (rule110Term x y z) := by
  unfold rule110Term
  exact no_steps_to_single_s_application G x y z _

inductive StateDNAND where
  | d0 | d1 | d2 | d3
  deriving DecidableEq, Repr

def deltaDNAND : StateDNAND → StateDNAND → StateDNAND
  | .d0, .d3 => .d2
  | .d0, _   => .d1
  | .d2, .d0 => .d1
  | .d2, .d1 => .d1
  | _,   _   => .d3

def evalDNAND : Term → StateDNAND
  | .s => .d0
  | .app l r => deltaDNAND (evalDNAND l) (evalDNAND r)

theorem deltaDNAND_ne_d0 (x y : StateDNAND) : deltaDNAND x y ≠ .d0 := by
  cases x <;> cases y <;> simp [deltaDNAND]

theorem spine_pos_eval_ne_d0 (t : Term) (h : 0 < spine t) :
    evalDNAND t ≠ .d0 := by
  cases t with
  | s => simp [spine] at h
  | app l r =>
    simp only [evalDNAND]
    exact deltaDNAND_ne_d0 _ _

/-- In this algebra, no term with two or more left-spine arguments can
represent the `true` state d2. The d2 branch of delta requires a d0 left
state, while any nontrivial left subtree has a nonzero state. -/
theorem spine_ge_two_eval_ne_d2 (t : Term) (h : 2 ≤ spine t) :
    evalDNAND t ≠ .d2 := by
  cases t with
  | s => simp [spine] at h
  | app l r =>
    have hl : 0 < spine l := by simp [spine] at h; omega
    have hleft := spine_pos_eval_ne_d0 l hl
    cases el : evalDNAND l <;> cases er : evalDNAND r <;>
      simp [evalDNAND, deltaDNAND, el, er] at hleft ⊢

#print axioms step_spine_ge_two
#print axioms steps_spine_ge_two
#print axioms no_steps_to_single_s_application
#print axioms no_steps_to_rule110Term
#print axioms spine_pos_eval_ne_d0
#print axioms spine_ge_two_eval_ne_d2

end Lemora.PureS.B05
