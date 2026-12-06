import Mathlib

namespace Lemora.PureS.B06NativeCopy

inductive Term where
  | s : Term
  | app : Term → Term → Term
  deriving DecidableEq, Repr

open Term

def leaves : Term → Nat
  | .s => 1
  | .app l r => leaves l + leaves r

inductive Step : Term → Term → Prop where
  | root (x y z : Term) :
      Step (app (app (app s x) y) z) (app (app x z) (app y z))
  | left {a b : Term} (r : Term) : Step a b → Step (app a r) (app b r)
  | right (l : Term) {a b : Term} : Step a b → Step (app l a) (app l b)

inductive Steps : Term → Term → Prop where
  | refl (t : Term) : Steps t t
  | next {a b c : Term} : Step a b → Steps b c → Steps a c

theorem steps_trans {a b c : Term} (h : Steps a b) (k : Steps b c) :
    Steps a c := by
  induction h with
  | refl _ => exact k
  | next hs _ ih => exact Steps.next hs (ih k)

theorem steps_left {a b : Term} (h : Steps a b) (r : Term) :
    Steps (app a r) (app b r) := by
  induction h with
  | refl _ => exact Steps.refl _
  | next hs _ ih => exact Steps.next (Step.left r hs) ih

theorem steps_right (l : Term) {a b : Term} (h : Steps a b) :
    Steps (app l a) (app l b) := by
  induction h with
  | refl _ => exact Steps.refl _
  | next hs _ ih => exact Steps.next (Step.right l hs) ih

/-- The exact one-step interface used by a live queue cell: applying the
cell to its tail copies that tail into two different continuations. -/
theorem queue_cell_copies_tail (x v tail : Term) :
    Step (app (app (app s x) (app v x)) tail)
      (app (app x tail) (app (app v x) tail)) := by
  exact Step.root x (app v x) tail

theorem queue_cell_leaf_delta (x v tail : Term) :
    leaves (app (app x tail) (app (app v x) tail)) + 1 =
      leaves (app (app (app s x) (app v x)) tail) + leaves tail := by
  simp only [leaves]
  omega

/-- After the copying contraction, each tail-bearing continuation can follow
its own reduction path. -/
theorem queue_cell_components_independent {x v tail left right : Term}
    (hl : Steps (app x tail) left)
    (hr : Steps (app (app v x) tail) right) :
    Steps (app (app (app s x) (app v x)) tail) (app left right) := by
  have hcopy := queue_cell_copies_tail x v tail
  have hleft := steps_left hl (app (app v x) tail)
  have hright := steps_right left hr
  exact Steps.next hcopy (steps_trans hleft hright)

/-- Both copies created by `S S S` can subsequently evolve independently. -/
theorem sss_copies_evolve_independently {tail left right : Term}
    (hl : Steps tail left) (hr : Steps tail right) :
    Steps (app (app (app s s) s) tail)
      (app (app s left) (app s right)) := by
  have hleft : Steps (app s tail) (app s left) := steps_right s hl
  have hright : Steps (app s tail) (app s right) := steps_right s hr
  have hpair : Steps (app (app s tail) (app s tail))
      (app (app s left) (app s right)) := by
    exact steps_trans (steps_left hleft (app s tail))
      (steps_right (app s left) hright)
  exact Steps.next (Step.root s s tail) hpair

def zB : Term := app s s

def zTower : Nat → Term
  | 0 => app (app s zB) zB
  | n + 1 => app zB (zTower n)

def spine : Term → Nat
  | .s => 0
  | .app l _ => spine l + 1

def Normal (t : Term) : Prop := ∀ u, ¬ Step t u

theorem normal_s : Normal s := by
  intro u h
  cases h

theorem normal_app {a b : Term} (ha : Normal a) (hb : Normal b)
    (hsp : spine (app a b) < 3) : Normal (app a b) := by
  intro u h
  cases h with
  | root x y z => simp [spine] at hsp
  | left _ hleft => exact ha _ hleft
  | right _ hright => exact hb _ hright

theorem zB_normal : Normal zB := by
  exact normal_app normal_s normal_s (by decide)

theorem zTower_spine (n : Nat) : spine (zTower n) = 2 := by
  induction n with
  | zero => rfl
  | succ _ => simp [zTower, zB, spine]

theorem zTower_leaves (n : Nat) : leaves (zTower n) = 5 + 2 * n := by
  induction n with
  | zero => simp [zTower, zB, leaves]
  | succ n ih => simp [zTower, zB, leaves, ih]; omega

theorem zTower_ne_succ (n : Nat) : zTower n ≠ zTower (n + 1) := by
  intro h
  have hsize := congrArg leaves h
  rw [zTower_leaves, zTower_leaves] at hsize
  omega

theorem zTower_normal (n : Nat) : Normal (zTower n) := by
  induction n with
  | zero =>
      have hleft : Normal (app s zB) :=
        normal_app normal_s zB_normal (by decide)
      exact normal_app hleft zB_normal (by decide)
  | succ n ih =>
      apply normal_app zB_normal ih
      simp [spine, zB]

/-- One native S contraction increments a Zachos tower while retaining the
old and new towers in an under-applied S frame. -/
theorem archive_increment_step (n : Nat) :
    Step (app (app (app s s) zB) (zTower n))
      (app (app s (zTower n)) (zTower (n + 1))) := by
  simpa [zB, zTower] using Step.root s zB (zTower n)

theorem archive_increment_result_normal (n : Nat) :
    Normal (app (app s (zTower n)) (zTower (n + 1))) := by
  have hleftSpine : spine (app s (zTower n)) < 3 := by
    change 1 < 3
    decide
  have hleft := normal_app normal_s (zTower_normal n) hleftSpine
  have hframeSpine : spine (app (app s (zTower n)) (zTower (n + 1))) < 3 := by
    change 2 < 3
    decide
  exact normal_app hleft (zTower_normal (n + 1)) hframeSpine

#print axioms queue_cell_copies_tail
#print axioms queue_cell_leaf_delta
#print axioms queue_cell_components_independent
#print axioms sss_copies_evolve_independently
#print axioms normal_app
#print axioms zTower_normal
#print axioms zTower_spine
#print axioms zTower_leaves
#print axioms zTower_ne_succ
#print axioms archive_increment_step
#print axioms archive_increment_result_normal

end Lemora.PureS.B06NativeCopy
