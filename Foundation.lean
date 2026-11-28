import Mathlib

namespace Lemora.PureS

inductive Term where
  | s : Term
  | app : Term → Term → Term
  deriving DecidableEq, Repr

open Term

def leaves : Term → ℕ
  | s => 1
  | app l r => leaves l + leaves r

inductive Step : Term → Term → Prop where
  | root (x y z : Term) :
      Step (app (app (app s x) y) z) (app (app x z) (app y z))
  | left {a b : Term} (r : Term) : Step a b → Step (app a r) (app b r)
  | right (l : Term) {a b : Term} : Step a b → Step (app l a) (app l b)

inductive Steps : Term → Term → Prop where
  | refl (t : Term) : Steps t t
  | next {a b c : Term} : Step a b → Steps b c → Steps a c

theorem leaves_pos (t : Term) : 0 < leaves t := by
  induction t with
  | s => decide
  | app l r hl hr => simp only [leaves]; omega

theorem root_leaf_delta (x y z : Term) :
    leaves (app (app x z) (app y z)) + 1 =
      leaves (app (app (app s x) y) z) + leaves z := by
  simp only [leaves]
  omega

theorem step_leaves_mono {a b : Term} (h : Step a b) :
    leaves a ≤ leaves b := by
  induction h with
  | root x y z =>
    have hz := leaves_pos z
    simp only [leaves]
    omega
  | left r _ ih => simp only [leaves]; omega
  | right l _ ih => simp only [leaves]; omega

theorem steps_leaves_mono {a b : Term} (h : Steps a b) :
    leaves a ≤ leaves b := by
  induction h with
  | refl t => exact le_rfl
  | next hstep _ ih => exact le_trans (step_leaves_mono hstep) ih

/-- Any intermediate term on a path to a bounded target is itself bounded. -/
theorem intermediate_bound {a b c : Term} (_ : Steps a b) (h : Steps b c)
    (N : ℕ) (hc : leaves c ≤ N) : leaves b ≤ N :=
  le_trans (steps_leaves_mono h) hc

inductive Split : Term → Term → Prop where
  | root : Split s (app s s)
  | left {a b : Term} (r : Term) : Split a b → Split (app a r) (app b r)
  | right (l : Term) {a b : Term} : Split a b → Split (app l a) (app l b)

inductive Splits : Term → Term → Prop where
  | refl (t : Term) : Splits t t
  | next {a b c : Term} : Split a b → Splits b c → Splits a c

theorem split_adds_one {a b : Term} (h : Split a b) :
    leaves b = leaves a + 1 := by
  induction h with
  | root => decide
  | left r _ ih => simp only [leaves]; omega
  | right l _ ih => simp only [leaves]; omega

theorem splits_trans {a b c : Term} (h : Splits a b) (k : Splits b c) :
    Splits a c := by
  induction h with
  | refl _ => exact k
  | next hstep _ ih => exact Splits.next hstep (ih k)

theorem splits_left {a b : Term} (h : Splits a b) (r : Term) :
    Splits (app a r) (app b r) := by
  induction h with
  | refl _ => exact Splits.refl _
  | next hstep _ ih => exact Splits.next (Split.left r hstep) ih

theorem splits_right (l : Term) {a b : Term} (h : Splits a b) :
    Splits (app l a) (app l b) := by
  induction h with
  | refl _ => exact Splits.refl _
  | next hstep _ ih => exact Splits.next (Split.right l hstep) ih

theorem split_leaf_reaches_all (t : Term) : Splits s t := by
  induction t with
  | s => exact Splits.refl _
  | app l r hl hr =>
    exact Splits.next Split.root (splits_trans (splits_left hl s) (splits_right l hr))

#print axioms leaves_pos
#print axioms root_leaf_delta
#print axioms step_leaves_mono
#print axioms steps_leaves_mono
#print axioms intermediate_bound
#print axioms split_adds_one
#print axioms splits_trans
#print axioms splits_left
#print axioms splits_right
#print axioms split_leaf_reaches_all

end Lemora.PureS
