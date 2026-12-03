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


/-- A deterministic bottom-up algebra on the closed S trees. -/
def eval {Q : Type} (s0 : Q) (op : Q → Q → Q) : Term → Q
  | s => s0
  | app l r => op (eval s0 op l) (eval s0 op r)

/-- Contextual closure of the diagonal root-state pairs, using realizable
    states as siblings. Terms in these constructors witness realizability. -/
inductive StateStep {Q : Type} (s0 : Q) (op : Q → Q → Q) : Q → Q → Prop where
  | root (x y z : Term) :
      StateStep s0 op
        (op (op (op s0 (eval s0 op x)) (eval s0 op y)) (eval s0 op z))
        (op (op (eval s0 op x) (eval s0 op z))
            (op (eval s0 op y) (eval s0 op z)))
  | left {a b : Q} (r : Term) : StateStep s0 op a b →
      StateStep s0 op (op a (eval s0 op r)) (op b (eval s0 op r))
  | right (l : Term) {a b : Q} : StateStep s0 op a b →
      StateStep s0 op (op (eval s0 op l) a) (op (eval s0 op l) b)

theorem state_step_sound {Q : Type} (s0 : Q) (op : Q → Q → Q)
    {a b : Term} (h : Step a b) :
    StateStep s0 op (eval s0 op a) (eval s0 op b) := by
  induction h with
  | root x y z => exact StateStep.root x y z
  | left r _ ih => exact StateStep.left r ih
  | right l _ ih => exact StateStep.right l ih

theorem state_step_complete {Q : Type} (s0 : Q) (op : Q → Q → Q)
    {a b : Q} (h : StateStep s0 op a b) :
    ∃ t u : Term, Step t u ∧ eval s0 op t = a ∧ eval s0 op u = b := by
  induction h with
  | root x y z =>
    exact ⟨app (app (app s x) y) z, app (app x z) (app y z), Step.root x y z, rfl, rfl⟩
  | left r _ ih =>
    obtain ⟨t,u,hs,ht,hu⟩ := ih
    exact ⟨app t r, app u r, Step.left r hs, by simp only [eval, ht], by simp only [eval, hu]⟩
  | right l _ ih =>
    obtain ⟨t,u,hs,ht,hu⟩ := ih
    exact ⟨app l t, app l u, Step.right l hs, by simp only [eval, ht], by simp only [eval, hu]⟩

theorem regular_invariant {Q : Type} (s0 : Q) (op : Q → Q → Q)
    (P : Q → Prop) (hc : ∀ a b, StateStep s0 op a b → P a → P b)
    {t u : Term} (h : Steps t u) :
    P (eval s0 op t) → P (eval s0 op u) := by
  induction h with
  | refl _ => exact fun hp => hp
  | next hs _ ih =>
    exact fun hp => ih (hc _ _ (state_step_sound s0 op hs) hp)

#print axioms state_step_sound
#print axioms state_step_complete
#print axioms regular_invariant


/-- Number of arguments on the left application spine. -/
def spine : Term → ℕ
  | s => 0
  | app l _ => spine l + 1

/-- Underapplied head skeletons cannot change their head arity. -/
theorem step_spine_under_three {a b : Term} (h : Step a b)
    (ha : spine a < 3) : spine b = spine a := by
  induction h with
  | root x y z => simp [spine] at ha
  | left r hs ih =>
    simp only [spine] at ha ⊢
    rw [ih (by omega)]
  | right l hs ih => rfl

theorem steps_spine_under_three {a b : Term} (h : Steps a b)
    (ha : spine a < 3) : spine b = spine a := by
  induction h with
  | refl t => rfl
  | next hs ht ih =>
    have he := step_spine_under_three hs ha
    exact (ih (by omega)).trans he

#print axioms step_spine_under_three
#print axioms steps_spine_under_three


def Normal (t : Term) : Prop := ∀ u, ¬ Step t u

/-- Strict leftmost-outermost reduction: contract a root redex first, otherwise
search the left child before entering a right child, which must be normal. -/
inductive LOStep : Term → Term → Prop where
  | root (x y z : Term) :
      LOStep (app (app (app s x) y) z) (app (app x z) (app y z))
  | left {a b : Term} (r : Term) :
      (∀ x y z, app a r ≠ app (app (app s x) y) z) →
      LOStep a b → LOStep (app a r) (app b r)
  | right (l : Term) {a b : Term} :
      (∀ x y z, app l a ≠ app (app (app s x) y) z) →
      Normal l → LOStep a b → LOStep (app l a) (app l b)

inductive LOSteps : Term → Term → Prop where
  | refl (t : Term) : LOSteps t t
  | next {a b c : Term} : LOStep a b → LOSteps b c → LOSteps a c

theorem normal_leaf : Normal s := by
  intro u h
  cases h

theorem loSteps_trans {a b c : Term} (h : LOSteps a b) (k : LOSteps b c) :
    LOSteps a c := by
  induction h with
  | refl _ => exact k
  | next hs ht ih => exact LOSteps.next hs (ih k)

theorem lo_not_root_of_spine_lt_three {t : Term} (ht : spine t < 3) :
    ∀ x y z, t ≠ app (app (app s x) y) z := by
  intro x y z he
  have hs := congrArg spine he
  simp [spine] at hs
  omega

theorem loStep_under_s_with_suffix {a b r : Term} (h : LOStep a b) :
    LOStep (app (app s a) r) (app (app s b) r) := by
  cases h with
  | root x y z =>
    apply LOStep.left r
    · exact lo_not_root_of_spine_lt_three (by simp [spine])
    · apply LOStep.right s
      · exact lo_not_root_of_spine_lt_three (by simp [spine])
      · exact normal_leaf
      · exact LOStep.root x y z
  | left r' hguard hstep =>
    apply LOStep.left r
    · exact lo_not_root_of_spine_lt_three (by simp [spine])
    · apply LOStep.right s
      · exact lo_not_root_of_spine_lt_three (by simp [spine])
      · exact normal_leaf
      · exact LOStep.left r' hguard hstep
  | right l hguard hnormal hstep =>
    apply LOStep.left r
    · exact lo_not_root_of_spine_lt_three (by simp [spine])
    · apply LOStep.right s
      · exact lo_not_root_of_spine_lt_three (by simp [spine])
      · exact normal_leaf
      · exact LOStep.right l hguard hnormal hstep

theorem loSteps_under_s_with_suffix {a b r : Term} (h : LOSteps a b) :
    LOSteps (app (app s a) r) (app (app s b) r) := by
  induction h with
  | refl _ => exact LOSteps.refl _
  | next hs ht ih => exact LOSteps.next (loStep_under_s_with_suffix hs) ih

/-- Apply a term to a finite list of retained arguments, from left to right. -/
def zApplyArgs (t : Term) : List Term → Term
  | [] => t
  | arg :: args => zApplyArgs (app t arg) args

/-- A strict-LO step whose source spine already has at least three arguments
remains strict LO beneath any finite list of further right arguments. -/
theorem loStep_under_apply_args (args : List Term) {a b : Term}
    (ha : 3 ≤ spine a) (h : LOStep a b) :
    LOSteps (zApplyArgs a args) (zApplyArgs b args) := by
  induction args generalizing a b with
  | nil => exact LOSteps.next h (LOSteps.refl _)
  | cons arg args ih =>
    have hstep : LOStep (app a arg) (app b arg) := by
      apply LOStep.left arg
      · intro x y z he
        have hsp := congrArg spine he
        simp [spine] at hsp
        omega
      · exact h
    have hspine : 3 ≤ spine (app a arg) := by simp [spine]; omega
    change LOSteps (zApplyArgs (app a arg) args)
      (zApplyArgs (app b arg) args)
    exact ih hspine hstep

#print axioms loStep_under_apply_args

#print axioms lo_not_root_of_spine_lt_three
#print axioms loStep_under_s_with_suffix

theorem normal_one {t : Term} (ht : Normal t) : Normal (app s t) := by
  intro u h
  cases h with
  | left r hs => cases hs
  | right l hs => exact ht _ hs

theorem normal_two {t u : Term} (ht : Normal t) (hu : Normal u) :
    Normal (app (app s t) u) := by
  intro v h
  cases h with
  | left r hs => exact normal_one ht _ hs
  | right l hs => exact hu _ hs

def zB : Term := app s s
def zA : Term := app (app s zB) zB
def zTower : ℕ → Term
  | 0 => zA
  | n+1 => app zB (zTower n)

theorem ztower_leaves (n : ℕ) : leaves (zTower n) = 5 + 2 * n := by
  induction n with
  | zero => simp [zTower, zA, zB, leaves]
  | succ n ih => simp [zTower, zB, leaves, ih]; omega

theorem ztower_normal (n : ℕ) : Normal (zTower n) := by
  induction n with
  | zero => exact normal_two (normal_one normal_leaf) (normal_one normal_leaf)
  | succ n ih => exact normal_two normal_leaf ih

theorem ztower_grow (n : ℕ) :
    Step (app zA (zTower n)) (app (zTower (n+1)) (zTower (n+1))) :=
  Step.root zB zB (zTower n)

theorem ztower_countdown (n : ℕ) (t : Term) :
    Step (app (zTower (n+1)) t)
      (app (app s t) (app (zTower n) t)) :=
  Step.root s (zTower n) t

def zFrame (r t : Term) : Term := app (app s r) t

def zFrameIter (r : Term) : ℕ → Term → Term
  | 0, t => t
  | n+1, t => zFrame r (zFrameIter r n t)

theorem ztower_injective : ∀ {k l : ℕ}, zTower k = zTower l → k = l := by
  intro k l h
  have hsizes := congrArg leaves h
  simp only [ztower_leaves] at hsizes
  omega

theorem ztower_ne_frame_head (k r : ℕ) :
    zTower k ≠ app s (zTower r) := by
  intro h
  have hsizes := congrArg leaves h
  simp only [leaves, ztower_leaves] at hsizes
  omega

def zConfigCode : List ℕ → ℕ → ℕ → Term
  | [], k, l => app (zTower k) (zTower l)
  | r :: rs, k, l => zFrame (zTower r) (zConfigCode rs k l)

theorem ztower_applied_has_step (n : ℕ) (t : Term) :
    ∃ u, Step (app (zTower n) t) u := by
  cases n with
  | zero => exact ⟨app (app zB t) (app zB t), Step.root zB zB t⟩
  | succ n => exact ⟨app (app s t) (app (zTower n) t), ztower_countdown n t⟩

/-- The complete archive plus active tower pair is an injective syntax-level
configuration encoding. This does not establish that frames can be popped. -/
theorem zConfigCode_injective {rs ss : List ℕ} {k l k' l' : ℕ}
    (h : zConfigCode rs k l = zConfigCode ss k' l') :
    rs = ss ∧ k = k' ∧ l = l' := by
  induction rs generalizing ss k l k' l' with
  | nil =>
      cases ss with
      | nil =>
          simp only [zConfigCode] at h
          injection h with hk hl
          exact ⟨rfl, ztower_injective hk, ztower_injective hl⟩
      | cons r ss =>
          simp only [zConfigCode, zFrame] at h
          injection h with hleft hright
          exact False.elim (ztower_ne_frame_head k r hleft)
  | cons r rs ih =>
      cases ss with
      | nil =>
          simp only [zConfigCode, zFrame] at h
          injection h with hleft hright
          exact False.elim (ztower_ne_frame_head k' r hleft.symm)
      | cons r' ss =>
          simp only [zConfigCode, zFrame] at h
          injection h with hleft hbody
          injection hleft with _ hr
          have hindex := ztower_injective hr
          rcases ih hbody with ⟨hlist, hleftIndex, hrightIndex⟩
          have hfront : r :: rs = r' :: ss := by simp [hindex, hlist]
          exact ⟨hfront, ⟨hleftIndex, hrightIndex⟩⟩

#print axioms ztower_injective
#print axioms ztower_ne_frame_head
#print axioms zConfigCode_injective

#print axioms normal_leaf
#print axioms normal_one
#print axioms normal_two
#print axioms ztower_normal
#print axioms ztower_grow
#print axioms ztower_countdown


/-- A root redex with three normal arguments has no alternative contraction. -/
theorem normal_args_root_unique {x y z v : Term}
    (hx : Normal x) (hy : Normal y) (hz : Normal z)
    (h : Step (app (app (app s x) y) z) v) :
    v = app (app x z) (app y z) := by
  cases h with
  | root => rfl
  | left r hs => exact False.elim (normal_two hx hy _ hs)
  | right l hs => exact False.elim (hz _ hs)

inductive ZConfig : Term → Prop where
  | active (k l : ℕ) : ZConfig (app (zTower k) (zTower l))
  | wrap (r : ℕ) {t : Term} : ZConfig t → ZConfig (app (app s (zTower r)) t)

theorem zconfig_step_closed {t u : Term} (hc : ZConfig t) (hs : Step t u) :
    ZConfig u := by
  induction hc generalizing u with
  | active k l =>
    cases k with
    | zero =>
      have he := normal_args_root_unique
        (normal_one normal_leaf) (normal_one normal_leaf) (ztower_normal l) hs
      rw [he]
      exact ZConfig.active (l+1) (l+1)
    | succ k =>
      have he := normal_args_root_unique normal_leaf (ztower_normal k) (ztower_normal l) hs
      rw [he]
      exact ZConfig.wrap l (ZConfig.active k l)
  | wrap r ht ih =>
    cases hs with
    | left v hleft => exact False.elim (normal_one (ztower_normal r) _ hleft)
    | right v hright => exact ZConfig.wrap r (ih hright)

theorem zconfig_has_step {t : Term} (hc : ZConfig t) : ∃ u, Step t u := by
  induction hc with
  | active k l =>
    cases k with
    | zero => exact ⟨_, ztower_grow l⟩
    | succ k => exact ⟨_, ztower_countdown k (zTower l)⟩
  | wrap r ht ih =>
    obtain ⟨u,hs⟩ := ih
    exact ⟨_, Step.right _ hs⟩

theorem zConfigCode_is_zconfig (rs : List ℕ) (k l : ℕ) :
    ZConfig (zConfigCode rs k l) := by
  induction rs with
  | nil => exact ZConfig.active k l
  | cons r rs ih => exact ZConfig.wrap r ih

theorem zConfigCode_has_step (rs : List ℕ) (k l : ℕ) :
    ∃ u, Step (zConfigCode rs k l) u :=
  zconfig_has_step (zConfigCode_is_zconfig rs k l)

/-- Applying a frozen frame duplicates its argument into both the stored
tower and the body. For an encoded body, each resulting component has a
contextual S reduction. This `Step` statement does not specify which path LO
selects. -/
theorem zConfigCode_frame_application_exposes_two_steps
    (r : ℕ) (rs : List ℕ) (k l : ℕ) (a : Term) :
    ∃ u v,
      let target := app (app (zTower r) a) (app (zConfigCode rs k l) a)
      Step (app (zFrame (zTower r) (zConfigCode rs k l)) a) target ∧
        Step target (app u (app (zConfigCode rs k l) a)) ∧
        Step target (app (app (zTower r) a) (app v a)) := by
  let code := zConfigCode rs k l
  let target := app (app (zTower r) a) (app code a)
  have hframe : Step (app (zFrame (zTower r) code) a) target := by
    exact Step.root (zTower r) code a
  obtain ⟨u, hu⟩ := ztower_applied_has_step r a
  obtain ⟨v, hv⟩ := zConfigCode_has_step rs k l
  refine ⟨u, v, ?_, ?_⟩
  · simpa [code, target] using hframe
  · constructor
    · simpa [code, target] using Step.left (app code a) hu
    · simpa [code, target] using Step.right (app (zTower r) a) (Step.left a hv)

/-- The zero tower does not merely expose the archived body in a right
branch: after five steps the same applied body has moved into function
position in the leftmost continuation. This exact macro is independent of
the body and supplied argument. -/
theorem zA_frame_reactivation_steps (code a : Term) :
    let p := app zB a
    let q := app code a
    let d := app (app a p) q
    Steps (app (app zA a) q) (app (app q d) (app (app a q) d)) := by
  let p := app zB a
  let q := app code a
  let d := app (app a p) q
  change Steps (app (app zA a) q) (app (app q d) (app (app a q) d))
  refine Steps.next (Step.left q (Step.root zB zB a)) ?_
  refine Steps.next (Step.left q (Step.root s a p)) ?_
  refine Steps.next (Step.root p (app a p) q) ?_
  refine Steps.next (Step.left d (Step.root s a q)) ?_
  exact Steps.next (Step.root q (app a q) d) (Steps.refl _)

#print axioms zA_frame_reactivation_steps

/-- The exact zero-frame activation macro is also the strict leftmost-outermost
path. Competing redexes in `code` and `a` do not interfere: each contraction
is selected in the left spine before those arguments are visited. -/
theorem zA_frame_reactivation_lo (code a : Term) :
    let p := app zB a
    let q := app code a
    let d := app (app a p) q
    LOSteps (app (app zA a) q) (app (app q d) (app (app a q) d)) := by
  let p := app zB a
  let q := app code a
  let d := app (app a p) q
  change LOSteps (app (app zA a) q) (app (app q d) (app (app a q) d))
  have noRootOfSpineFour {t : Term} (ht : spine t = 4) :
      ∀ x y z, t ≠ app (app (app s x) y) z := by
    intro x y z he
    have hs := congrArg spine he
    rw [ht] at hs
    norm_num [spine] at hs
  have h1 : LOStep (app (app zA a) q) (app (app p p) q) := by
    apply LOStep.left q
    · exact noRootOfSpineFour (by simp [spine, zA, zB])
    · exact LOStep.root zB zB a
  have h2 : LOStep (app (app p p) q)
      (app (app (app s p) (app a p)) q) := by
    apply LOStep.left q
    · exact noRootOfSpineFour (by simp [spine, p, zB])
    · exact LOStep.root s a p
  have h3 : LOStep (app (app (app s p) (app a p)) q)
      (app (app p q) d) := by
    exact LOStep.root p (app a p) q
  have h4 : LOStep (app (app p q) d)
      (app (app (app s q) (app a q)) d) := by
    apply LOStep.left d
    · exact noRootOfSpineFour (by simp [spine, p, zB])
    · exact LOStep.root s a q
  have h5 : LOStep (app (app (app s q) (app a q)) d)
      (app (app q d) (app (app a q) d)) := by
    exact LOStep.root q (app a q) d
  exact LOSteps.next h1 (LOSteps.next h2 (LOSteps.next h3
    (LOSteps.next h4 (LOSteps.next h5 (LOSteps.refl _)))))

#print axioms zA_frame_reactivation_lo

/-- A positive-labelled frame first consumes its iterator layer, then passes
the applied body to the frame argument as an active application. -/
theorem zPositive_frame_reactivation_steps (n : ℕ) (code a : Term) :
    let q := app code a
    Steps (app (app (zTower (n + 1)) a) q)
      (app (app a q) (app (app (zTower n) a) q)) := by
  let q := app code a
  change Steps (app (app (zTower (n + 1)) a) q)
    (app (app a q) (app (app (zTower n) a) q))
  refine Steps.next (Step.left q (ztower_countdown n a)) ?_
  exact Steps.next (Step.root a (app (zTower n) a) q) (Steps.refl _)

#print axioms zPositive_frame_reactivation_steps

/-- The positive-label macro follows strict leftmost-outermost reduction for
all bodies and arguments: first unfold the iterator layer under its trailing
argument, then contract the resulting root S redex. -/
theorem zPositive_frame_reactivation_lo (n : ℕ) (code a : Term) :
    let q := app code a
    LOSteps (app (app (zTower (n + 1)) a) q)
      (app (app a q) (app (app (zTower n) a) q)) := by
  let q := app code a
  change LOSteps
    (app (app (app (app s s) (zTower n)) a) q)
    (app (app a q) (app (app (zTower n) a) q))
  refine LOSteps.next ?_ (LOSteps.next (LOStep.root a (app (zTower n) a) q)
    (LOSteps.refl _))
  apply LOStep.left q
  · intro x y z h
    have hs := congrArg spine h
    simp [spine] at hs
  · exact LOStep.root s (zTower n) a

#print axioms zPositive_frame_reactivation_lo

/-- A positive archive frame includes one outer S contraction before the
two-step leftmost-outermost iterator macro. -/
theorem zPositive_frame_full_reactivation_lo (n : ℕ) (code a : Term) :
    let q := app code a
    LOSteps (app (zFrame (zTower (n + 1)) code) a)
      (app (app a q) (app (app (zTower n) a) q)) := by
  let q := app code a
  change LOSteps (app (app (app s (zTower (n + 1))) code) a)
    (app (app a q) (app (app (zTower n) a) q))
  exact LOSteps.next (LOStep.root (zTower (n + 1)) code a)
    (zPositive_frame_reactivation_lo n code a)

#print axioms zPositive_frame_full_reactivation_lo

/-- With the two-S continuation, the next LO contraction after positive
reactivation still lies in the saved zero iterator. Its right argument,
containing the activated body, is postponed at this step. -/
theorem zPositive_SS_continuation_prefers_iterator (code : Term) :
    let q := app code zB
    let h := app (app zA zB) q
    let h' := app (app (app zB zB) (app zB zB)) q
    LOStep (app (app s h) (app q h)) (app (app s h') (app q h)) := by
  let q := app code zB
  let h := app (app zA zB) q
  let h' := app (app (app zB zB) (app zB zB)) q
  change LOStep (app (app s h) (app q h)) (app (app s h') (app q h))
  have houter : ∀ x y z, app (app s h) (app q h) ≠
      app (app (app s x) y) z := by
    intro x y z he
    have hs := congrArg spine he
    simp [spine] at hs
  have hmiddle : ∀ x y z, app s h ≠ app (app (app s x) y) z := by
    intro x y z he
    have hs := congrArg spine he
    simp [spine] at hs
  have hinner : ∀ x y z, app (app zA zB) q ≠
      app (app (app s x) y) z := by
    intro x y z he
    have hs := congrArg spine he
    simp [spine, zA, zB] at hs
  refine LOStep.left (app q h) houter ?_
  apply LOStep.right s hmiddle normal_leaf
  apply LOStep.left q hinner
  exact LOStep.root zB zB zB

#print axioms zPositive_SS_continuation_prefers_iterator

/-- For every remaining iterator index, `SS` sends the body into a right
continuation while leaving a reducible `S h` in the left child. Therefore
strict LO cannot yet enter that right continuation. -/
theorem zPositive_SS_body_postponement (n : ℕ) (code : Term) :
    let q := app code zB
    let h := app (app (zTower n) zB) q
    LOSteps (app (zFrame (zTower (n + 1)) code) zB)
      (app (app s h) (app q h)) ∧ ¬ Normal (app s h) := by
  let q := app code zB
  let h := app (app (zTower n) zB) q
  constructor
  · have hmacro := zPositive_frame_full_reactivation_lo n code zB
    change LOSteps (app (zFrame (zTower (n + 1)) code) zB)
      (app (app s h) (app q h))
    exact loSteps_trans hmacro
      (LOSteps.next (LOStep.root s q h) (LOSteps.refl _))
  · intro hnormal
    obtain ⟨v, hv⟩ := ztower_applied_has_step n zB
    exact hnormal (app s (app v q)) (Step.right s (Step.left q hv))

#print axioms zPositive_SS_body_postponement

/-- Wait state produced by the SS continuation at a positive frame. -/
def zPositiveWait (n : ℕ) (code : Term) : Term :=
  let q := app code zB
  let h := app (app (zTower n) zB) q
  app (app s h) (app q h)

/-- At the zero endpoint, the wait state's left iterator performs the exact
five-step zero-frame activation while strict LO keeps the saved right
continuation untouched. This identifies the first zero-boundary macro but
does not yet decode the subsequent orbit. -/
theorem zZero_wait_boundary_lo (code : Term) :
    let q := app code zB
    let h := app (app zA zB) q
    let p := app zB zB
    let d := app (app zB p) q
    LOSteps (zPositiveWait 0 code)
      (app (app s (app (app q d) (app (app zB q) d))) (app q h)) := by
  let q := app code zB
  let h := app (app zA zB) q
  let p := app zB zB
  let d := app (app zB p) q
  change LOSteps (app (app s h) (app q h))
    (app (app s (app (app q d) (app (app zB q) d))) (app q h))
  exact loSteps_under_s_with_suffix (zA_frame_reactivation_lo code zB)

#print axioms zZero_wait_boundary_lo

/-- After applying a positive archive frame to the SS continuation, the
iterator activation remains strict LO even with an additional saved
continuation on the right. This is the first decoder-relevant step for the
zero-wait residual when its code begins with a positive frame. -/
theorem zPositive_frame_application_with_suffix_lo
    (n : ℕ) (code argument suffix : Term) :
    let q := app code zB
    LOSteps
      (app (app (app (zFrame (zTower (n + 1)) code) zB) argument) suffix)
      (app (app (app (app zB q) (app (app (zTower n) zB) q)) argument) suffix) := by
  let q := app code zB
  change LOSteps
    (app (app (app (zFrame (zTower (n + 1)) code) zB) argument) suffix)
    (app (app (app (app zB q) (app (app (zTower n) zB) q)) argument) suffix)
  have noRoot {t : Term} (ht : spine t ≠ 3) :
      ∀ x y z, t ≠ app (app (app s x) y) z := by
    intro x y z he
    apply ht
    rw [he]
    simp [spine]
  have hfirst : LOStep
      (app (app (app (zFrame (zTower (n + 1)) code) zB) argument) suffix)
      (app (app (app (app (zTower (n + 1)) zB) q) argument) suffix) := by
    apply LOStep.left suffix (noRoot (by simp [spine, zFrame]))
    apply LOStep.left argument (noRoot (by simp [spine, zFrame]))
    exact LOStep.root (zTower (n + 1)) code zB
  have hsecond : LOStep
      (app (app (app (app (zTower (n + 1)) zB) q) argument) suffix)
      (app (app (app (app (app s zB) (app (zTower n) zB)) q) argument) suffix) := by
    apply LOStep.left suffix (noRoot (by simp [spine, zTower, zB]))
    apply LOStep.left argument (noRoot (by simp [spine, zTower, zB]))
    apply LOStep.left q (noRoot (by simp [spine, zTower, zB]))
    exact LOStep.root s (zTower n) zB
  have hthird : LOStep
      (app (app (app (app (app s zB) (app (zTower n) zB)) q) argument) suffix)
      (app (app (app (app zB q) (app (app (zTower n) zB) q)) argument) suffix) := by
    apply LOStep.left suffix (noRoot (by simp [spine]))
    apply LOStep.left argument (noRoot (by simp [spine]))
    exact LOStep.root zB (app (zTower n) zB) q
  exact LOSteps.next hfirst (LOSteps.next hsecond
    (LOSteps.next hthird (LOSteps.refl _)))

#print axioms zPositive_frame_application_with_suffix_lo

/-- At the zero endpoint, a positive outer archive frame has a quantified
eight-step LO macro: after the five-step zero boundary, its body and the
decremented frame iterator are both exposed in the active left continuation,
while the two generated suffixes are retained. This is a local archive
transition, not yet a decoded machine instruction. -/
theorem zZero_wait_positive_archive_unfold_lo (n : ℕ) (body : Term) :
    let code := zFrame (zTower (n + 1)) body
    let q := app code zB
    let qBody := app body zB
    let h := app (app zA zB) q
    let p := app zB zB
    let d := app (app zB p) q
    let r := app (app zB q) d
    LOSteps (zPositiveWait 0 code)
      (app (app s
        (app (app (app (app zB qBody)
          (app (app (zTower n) zB) qBody)) d) r))
        (app q h)) := by
  let code := zFrame (zTower (n + 1)) body
  let q := app code zB
  let qBody := app body zB
  let h := app (app zA zB) q
  let p := app zB zB
  let d := app (app zB p) q
  let r := app (app zB q) d
  have hboundary := zZero_wait_boundary_lo code
  have hunfold := zPositive_frame_application_with_suffix_lo n body d r
  have hunfold' : LOSteps (app (app q d) r)
      (app (app (app (app zB qBody)
        (app (app (zTower n) zB) qBody)) d) r) := by
    change LOSteps
      (app (app (app (zFrame (zTower (n + 1)) body) zB) d) r)
      (app (app (app (app zB (app body zB))
        (app (app (zTower n) zB) (app body zB))) d) r)
    exact hunfold
  change LOSteps (zPositiveWait 0 code)
    (app (app s
      (app (app (app (app zB qBody)
        (app (app (zTower n) zB) qBody)) d) r))
      (app q h))
  apply loSteps_trans hboundary
  change LOSteps
    (app (app s (app (app q d) r)) (app q h))
    (app (app s
      (app (app (app (app zB qBody)
        (app (app (zTower n) zB) qBody)) d) r))
      (app q h))
  exact loSteps_under_s_with_suffix hunfold'

#print axioms zZero_wait_positive_archive_unfold_lo

/-- The next two strict-LO contractions after positive-frame unfolding expose
the decremented iterator as the active function. Both the applied body copy
and the existing continuations remain in the residual. -/
theorem zPositive_wait_active_push_lo
    (bodyArg iterator argument suffix continuation : Term) :
    let seed := app (app zB bodyArg) iterator
    let pushed := app (app iterator argument) (app (app bodyArg iterator) argument)
    LOSteps (app (app s (app (app seed argument) suffix)) continuation)
      (app (app s (app pushed suffix)) continuation) := by
  have liftRight {a b r : Term} (ha : 3 ≤ spine a) (hs : LOStep a b) :
      LOStep (app a r) (app b r) := by
    apply LOStep.left r
    · intro x y z he
      have hsp := congrArg spine he
      simp [spine] at hsp
      omega
    · exact hs
  let seed := app (app zB bodyArg) iterator
  let next := app (app s iterator) (app bodyArg iterator)
  let pushed := app (app iterator argument) (app (app bodyArg iterator) argument)
  have hfirstRoot : LOStep seed next :=
    LOStep.root s bodyArg iterator
  have hfirstArg : LOStep (app seed argument) (app next argument) :=
    liftRight (by simp [seed, spine, zB]) hfirstRoot
  have hfirstSuffix : LOStep (app (app seed argument) suffix)
      (app (app next argument) suffix) :=
    liftRight (by simp [seed, spine, zB]) hfirstArg
  have hfirst : LOStep
      (app (app s (app (app seed argument) suffix)) continuation)
      (app (app s (app (app next argument) suffix)) continuation) :=
    loStep_under_s_with_suffix hfirstSuffix
  have hsecondRoot : LOStep (app next argument) pushed :=
    LOStep.root iterator (app bodyArg iterator) argument
  have hsecondSuffix : LOStep (app (app next argument) suffix)
      (app pushed suffix) :=
    liftRight (by simp [next, spine]) hsecondRoot
  have hsecond : LOStep
      (app (app s (app (app next argument) suffix)) continuation)
      (app (app s (app pushed suffix)) continuation) :=
    loStep_under_s_with_suffix hsecondSuffix
  change LOSteps (app (app s (app (app seed argument) suffix)) continuation)
    (app (app s (app pushed suffix)) continuation)
  exact LOSteps.next hfirst (LOSteps.next hsecond (LOSteps.refl _))

#print axioms zPositive_wait_active_push_lo

/-- The positive outer archive's zero-endpoint residual next exposes its
decremented iterator as the active function, while retaining the applied
body, the generated suffixes, and the original code continuation. -/
theorem zZero_wait_positive_archive_push_lo (n : ℕ) (body : Term) :
    let code := zFrame (zTower (n + 1)) body
    let q := app code zB
    let qBody := app body zB
    let h := app (app zA zB) q
    let p := app zB zB
    let d := app (app zB p) q
    let r := app (app zB q) d
    let iterator := app (app (zTower n) zB) qBody
    let pushed := app (app iterator d) (app (app qBody iterator) d)
    LOSteps (zPositiveWait 0 code)
      (app (app s (app pushed r)) (app q h)) := by
  let code := zFrame (zTower (n + 1)) body
  let q := app code zB
  let qBody := app body zB
  let h := app (app zA zB) q
  let p := app zB zB
  let d := app (app zB p) q
  let r := app (app zB q) d
  let iterator := app (app (zTower n) zB) qBody
  let pushed := app (app iterator d) (app (app qBody iterator) d)
  have hunfold := zZero_wait_positive_archive_unfold_lo n body
  have hpush := zPositive_wait_active_push_lo qBody iterator d r (app q h)
  change LOSteps (zPositiveWait 0 code)
    (app (app s (app pushed r)) (app q h))
  apply loSteps_trans hunfold
  change LOSteps
    (app (app s (app (app (app (app zB qBody) iterator) d) r)) (app q h))
    (app (app s (app pushed r)) (app q h))
  exact hpush

#print axioms zZero_wait_positive_archive_push_lo

/-- A positive tower layer in the active iterator can be drained under all
saved arguments. Four strict-LO steps lower the iterator and append the
application of the body to the lower iterator to the retained history. -/
theorem zPositive_active_iterator_drain_lo
    (n : ℕ) (code argument saved suffix continuation : Term) :
    let q := app code zB
    let nextIterator := app (app (zTower (n + 1)) zB) q
    let iterator := app (app (zTower n) zB) q
    let seed := app (app (app nextIterator argument) saved) suffix
    let pushed := app
      (app (app (app iterator argument) (app (app q iterator) argument)) saved)
      suffix
    LOSteps (app (app s seed) continuation)
      (app (app s pushed) continuation) := by
  let q := app code zB
  let nextIterator := app (app (zTower (n + 1)) zB) q
  let iterator := app (app (zTower n) zB) q
  let seed := app (app (app nextIterator argument) saved) suffix
  let pushed := app
    (app (app (app iterator argument) (app (app q iterator) argument)) saved)
    suffix
  let middle := app (app (app s zB) (app (zTower n) zB)) q
  have hfirst : LOStep nextIterator middle := by
    apply LOStep.left q
    · intro x y z he
      have hsp := congrArg spine he
      have hsize : spine nextIterator = 4 := by
        simp [nextIterator, spine, zTower, zB]
      rw [hsize] at hsp
      simp [spine] at hsp
    · exact LOStep.root s (zTower n) zB
  have hsecond : LOStep middle (app (app zB q) iterator) := by
    exact LOStep.root zB (app (zTower n) zB) q
  have liftTail {a b : Term} (ha : 3 ≤ spine a) (hs : LOStep a b) :
      LOStep (app (app s (app (app (app a argument) saved) suffix)) continuation)
        (app (app s (app (app (app b argument) saved) suffix)) continuation) := by
    have liftRight {u v r : Term} (hu : 3 ≤ spine u) (h : LOStep u v) :
        LOStep (app u r) (app v r) := by
      apply LOStep.left r
      · intro x y z he
        have hsp := congrArg spine he
        simp [spine] at hsp
        omega
      · exact h
    have hd : LOStep (app a argument) (app b argument) := liftRight ha hs
    have hsaved : LOStep (app (app a argument) saved)
        (app (app b argument) saved) :=
      liftRight (by simp [spine]; omega) hd
    have hsuffix : LOStep (app (app (app a argument) saved) suffix)
        (app (app (app b argument) saved) suffix) :=
      liftRight (by simp [spine]; omega) hsaved
    exact loStep_under_s_with_suffix hsuffix
  have liftRest {a b : Term} (ha : 3 ≤ spine a) (hs : LOStep a b) :
      LOStep (app (app s (app (app a saved) suffix)) continuation)
        (app (app s (app (app b saved) suffix)) continuation) := by
    have liftRight {u v r : Term} (hu : 3 ≤ spine u) (h : LOStep u v) :
        LOStep (app u r) (app v r) := by
      apply LOStep.left r
      · intro x y z he
        have hsp := congrArg spine he
        simp [spine] at hsp
        omega
      · exact h
    have hsaved : LOStep (app a saved) (app b saved) := liftRight ha hs
    have hsuffix : LOStep (app (app a saved) suffix)
        (app (app b saved) suffix) :=
      liftRight (by simp [spine]; omega) hsaved
    exact loStep_under_s_with_suffix hsuffix
  have hfirstLift := liftTail (by simp [nextIterator, spine, zTower, zB]) hfirst
  have hsecondLift := liftTail (by simp [middle, spine]) hsecond
  have hpushFirst : LOStep (app (app zB q) iterator)
      (app (app s iterator) (app q iterator)) :=
    LOStep.root s q iterator
  have hpushSecond : LOStep
      (app (app (app s iterator) (app q iterator)) argument)
      (app (app iterator argument) (app (app q iterator) argument)) :=
    LOStep.root iterator (app q iterator) argument
  have hpushFirstLift := liftTail (by simp [spine, zB]) hpushFirst
  have hpushSecondLift := liftRest (by simp [spine]) hpushSecond
  change LOSteps (app (app s seed) continuation)
    (app (app s pushed) continuation)
  exact LOSteps.next hfirstLift (LOSteps.next hsecondLift
    (LOSteps.next hpushFirstLift (LOSteps.next hpushSecondLift (LOSteps.refl _))))

#print axioms zPositive_active_iterator_drain_lo

/-- The positive active-iterator drain is uniform under an arbitrary finite
list of retained right arguments. -/
theorem zPositive_active_iterator_drain_args_lo
    (n : ℕ) (code argument : Term) (args : List Term) (continuation : Term) :
    let q := app code zB
    let nextIterator := app (app (zTower (n + 1)) zB) q
    let iterator := app (app (zTower n) zB) q
    let generated := app (app q iterator) argument
    LOSteps
      (app (app s (zApplyArgs (app nextIterator argument) args)) continuation)
      (app (app s
        (zApplyArgs (app (app iterator argument) generated) args)) continuation) := by
  let q := app code zB
  let nextIterator := app (app (zTower (n + 1)) zB) q
  let iterator := app (app (zTower n) zB) q
  let generated := app (app q iterator) argument
  let middle := app (app (app s zB) (app (zTower n) zB)) q
  let selected := app (app zB q) iterator
  let expanded := app (app s iterator) (app q iterator)
  have h1 : LOStep nextIterator middle := by
    apply LOStep.left q
    · intro x y z he
      have hsp := congrArg spine he
      have hsize : spine nextIterator = 4 := by
        simp [nextIterator, spine, zTower, zB]
      rw [hsize] at hsp
      simp [spine] at hsp
    · exact LOStep.root s (zTower n) zB
  have h2 : LOStep middle selected :=
    LOStep.root zB (app (zTower n) zB) q
  have h3 : LOStep selected expanded := LOStep.root s q iterator
  have h4 : LOStep (app expanded argument)
      (app (app iterator argument) generated) :=
    LOStep.root iterator (app q iterator) argument
  have h1' := loStep_under_apply_args (argument :: args)
    (by simp [nextIterator, spine, zTower, zB]) h1
  have h2' := loStep_under_apply_args (argument :: args)
    (by simp [middle, spine]) h2
  have h3' := loStep_under_apply_args (argument :: args)
    (by simp [selected, spine, zB]) h3
  have h4' := loStep_under_apply_args args
    (by simp [expanded, spine]) h4
  have h1'' := loSteps_under_s_with_suffix (r := continuation) h1'
  have h2'' := loSteps_under_s_with_suffix (r := continuation) h2'
  have h3'' := loSteps_under_s_with_suffix (r := continuation) h3'
  have h4'' := loSteps_under_s_with_suffix (r := continuation) h4'
  change LOSteps
    (app (app s (zApplyArgs (app nextIterator argument) args)) continuation)
    (app (app s (zApplyArgs (app (app iterator argument) generated) args)) continuation)
  exact loSteps_trans h1'' (loSteps_trans h2'' (loSteps_trans h3'' h4''))

#print axioms zPositive_active_iterator_drain_args_lo

/-- At iterator index zero, the active archive copy can still be followed
under an arbitrary finite retained argument list. This identifies the exact
five-step zero macro while preserving the outer strict-LO context. -/
theorem zZero_active_iterator_drain_args_lo
    (code : Term) (args : List Term) (continuation : Term) :
    let q := app code zB
    let p := app zB zB
    let d := app (app zB p) q
    let iterator := app (app zA zB) q
    let activated := app (app q d) (app (app zB q) d)
    LOSteps (app (app s (zApplyArgs iterator args)) continuation)
      (app (app s (zApplyArgs activated args)) continuation) := by
  let q := app code zB
  let p := app zB zB
  let d := app (app zB p) q
  let iterator := app (app zA zB) q
  let activated := app (app q d) (app (app zB q) d)
  let t1 := app (app p p) q
  let t2 := app (app (app s p) (app zB p)) q
  let t3 := app (app p q) d
  let t4 := app (app (app s q) (app zB q)) d
  have noRootOfSpineFour {t : Term} (ht : spine t = 4) :
      ∀ x y z, t ≠ app (app (app s x) y) z := by
    intro x y z he
    have hsp := congrArg spine he
    rw [ht] at hsp
    norm_num [spine] at hsp
  have h1 : LOStep iterator t1 := by
    apply LOStep.left q
    · exact noRootOfSpineFour (by simp [zA, zB, spine])
    · exact LOStep.root zB zB zB
  have h2 : LOStep t1 t2 := by
    apply LOStep.left q
    · exact noRootOfSpineFour (by simp [p, zB, spine])
    · exact LOStep.root s zB p
  have h3 : LOStep t2 t3 := by
    exact LOStep.root p (app zB p) q
  have h4 : LOStep t3 t4 := by
    apply LOStep.left d
    · exact noRootOfSpineFour (by simp [p, zB, spine])
    · exact LOStep.root s zB q
  have h5 : LOStep t4 (app (app q d) (app (app zB q) d)) := by
    exact LOStep.root q (app zB q) d
  have h1' := loStep_under_apply_args args
    (by simp [iterator, zA, zB, spine]) h1
  have h2' := loStep_under_apply_args args
    (by simp [t1, p, zB, spine]) h2
  have h3' := loStep_under_apply_args args
    (by simp [t2, spine]) h3
  have h4' := loStep_under_apply_args args
    (by simp [t3, p, zB, spine]) h4
  have h5' := loStep_under_apply_args args
    (by simp [t4, spine]) h5
  have h1'' := loSteps_under_s_with_suffix (r := continuation) h1'
  have h2'' := loSteps_under_s_with_suffix (r := continuation) h2'
  have h3'' := loSteps_under_s_with_suffix (r := continuation) h3'
  have h4'' := loSteps_under_s_with_suffix (r := continuation) h4'
  have h5'' := loSteps_under_s_with_suffix (r := continuation) h5'
  change LOSteps
    (app (app s (zApplyArgs iterator args)) continuation)
    (app (app s (zApplyArgs activated args)) continuation)
  exact loSteps_trans h1'' (loSteps_trans h2'' (loSteps_trans h3''
    (loSteps_trans h4'' h5'')))

#print axioms zZero_active_iterator_drain_args_lo

/-- The retained arguments generated while a positive iterator descends to
zero, listed in the order in which the zero-level body receives them. -/
def zPositiveActiveHistory : ℕ → Term → Term → List Term → List Term
  | 0, _, _, args => args
  | n + 1, code, argument, args =>
      let q := app code zB
      let lower := app (app (zTower n) zB) q
      zPositiveActiveHistory n code argument
        (app (app q lower) argument :: args)

theorem zApplyArgs_spine (t : Term) (args : List Term) :
    spine (zApplyArgs t args) = spine t + args.length := by
  induction args generalizing t with
  | nil => simp [zApplyArgs]
  | cons arg args ih =>
      change spine (zApplyArgs (app t arg) args) =
        spine t + (arg :: args).length
      rw [ih (app t arg)]
      simp only [List.length_cons, spine]
      omega

#print axioms zApplyArgs_spine

theorem zPositiveActiveHistory_length
    (n : ℕ) (code argument : Term) (args : List Term) :
    (zPositiveActiveHistory n code argument args).length = n + args.length := by
  induction n generalizing args with
  | zero => simp [zPositiveActiveHistory]
  | succ n ih =>
      simp [zPositiveActiveHistory, ih, Nat.add_comm, Nat.add_left_comm]

#print axioms zPositiveActiveHistory_length

/-- Active head exposed by the five-step zero macro. -/
def zZeroActiveBase (code : Term) : Term :=
  let q := app code zB
  let p := app zB zB
  let d := app (app zB p) q
  app (app q d) (app (app zB q) d)

/-- The active left term after the positive iterator history reaches zero. -/
def zZeroActiveResidual (code argument : Term) (n : ℕ) (args : List Term) : Term :=
  zApplyArgs (zZeroActiveBase code)
    (argument :: zPositiveActiveHistory n code argument args)

theorem zZeroActiveResidual_spine
    (n : ℕ) (code argument : Term) (args : List Term) :
    spine (zZeroActiveResidual code argument n args) =
      spine (zZeroActiveBase code) + n + args.length + 1 := by
  simp [zZeroActiveResidual, zApplyArgs_spine, zPositiveActiveHistory_length]
  omega

#print axioms zZeroActiveResidual_spine

/-- Decode the starting tower index from a zero-endpoint residual, with its
code and original retained-argument list fixed. -/
def zZeroActiveResidualIndex
    (code : Term) (args : List Term) (candidate : Term) : ℕ :=
  spine candidate - spine (zZeroActiveBase code) - args.length - 1

theorem zZeroActiveResidualIndex_correct
    (n : ℕ) (code argument : Term) (args : List Term) :
    zZeroActiveResidualIndex code args
      (zZeroActiveResidual code argument n args) = n := by
  rw [zZeroActiveResidualIndex, zZeroActiveResidual_spine]
  omega

#print axioms zZeroActiveResidualIndex_correct

/-- On the concrete empty-archive code `A A`, the fixed endpoint spine
decoder is not preserved by subsequent strict-LO evolution. The code's applied
head has two LO contractions that lower its spine by one while the generated
arguments remain on the outer application spine. -/
theorem zZeroActiveResidual_two_lo_steps
    (n : ℕ) (argument : Term) (args : List Term) :
    let code := app zA zA
    let q := app code zB
    let p := app zB zB
    let d := app (app zB p) q
    let e := app (app zB q) d
    LOSteps (zZeroActiveResidual code argument n args)
      (zApplyArgs
        (app (app (app s (app zB zA)) (app zA (app zB zA))) zB)
        (d :: e :: argument :: zPositiveActiveHistory n code argument args)) := by
  let code := app zA zA
  let q := app code zB
  let p := app zB zB
  let d := app (app zB p) q
  let e := app (app zB q) d
  let q1 := app (app (app zB zA) (app zB zA)) zB
  let ba := app zB zA
  let q2 := app (app (app s ba) (app zA ba)) zB
  have noRootOfSpineFour {t : Term} (ht : spine t = 4) :
      ∀ x y z, t ≠ app (app (app s x) y) z := by
    intro x y z he
    have hsp := congrArg spine he
    rw [ht] at hsp
    norm_num [spine] at hsp
  have hq : spine q = 4 := by
    simp [q, code, zA, zB, spine]
  have hq1 : spine q1 = 4 := by
    simp [q1, zB, spine]
  have h1 : LOStep q q1 := by
    change LOStep (app (app zA zA) zB) q1
    exact LOStep.left zB (noRootOfSpineFour hq)
      (LOStep.root zB zB zA)
  have h2 : LOStep q1 q2 := by
    exact LOStep.left zB (noRootOfSpineFour hq1)
      (LOStep.root s zA ba)
  have hctx1 := loStep_under_apply_args
    (d :: e :: argument :: zPositiveActiveHistory n code argument args)
    (by simp [hq]) h1
  have hctx2 := loStep_under_apply_args
    (d :: e :: argument :: zPositiveActiveHistory n code argument args)
    (by simp [hq1]) h2
  have hctx := loSteps_trans hctx1 hctx2
  simpa [zZeroActiveResidual, zZeroActiveBase, zApplyArgs,
    code, q, p, d, e, q1, ba, q2, zA, zB] using hctx

theorem zZeroActiveResidual_two_lo_steps_spine_drop
    (n : ℕ) (argument : Term) (args : List Term) :
    spine (zApplyArgs
      (app (app (app s (app zB zA)) (app zA (app zB zA))) zB)
      (let code := app zA zA
       let q := app code zB
       let p := app zB zB
       let d := app (app zB p) q
       let e := app (app zB q) d
       d :: e :: argument :: zPositiveActiveHistory n (app zA zA) argument args)) + 1 =
      spine (zZeroActiveResidual (app zA zA) argument n args) := by
  rw [zApplyArgs_spine, zZeroActiveResidual_spine]
  simp [zZeroActiveBase, zPositiveActiveHistory_length, zA, zB, spine]
  omega

theorem zZeroActiveResidual_two_lo_steps_index
    (n : ℕ) (hn : 0 < n) (argument : Term) (args : List Term) :
    zZeroActiveResidualIndex (app zA zA) args
      (zApplyArgs
        (app (app (app s (app zB zA)) (app zA (app zB zA))) zB)
        (let code := app zA zA
         let q := app code zB
         let p := app zB zB
         let d := app (app zB p) q
         let e := app (app zB q) d
         d :: e :: argument :: zPositiveActiveHistory n code argument args)) + 1 = n := by
  simp only [zZeroActiveResidualIndex, zApplyArgs_spine]
  simp [zZeroActiveBase, zPositiveActiveHistory_length, zA, zB, spine]
  omega

/-- A third strict-LO step in the same concrete body restores the endpoint
spine index. This is a finite phase recurrence, not a reusable counter
instruction: the returned head syntax differs from the initial head. -/
theorem zZeroActiveResidual_three_lo_steps
    (n : ℕ) (argument : Term) (args : List Term) :
    let code := app zA zA
    let q := app code zB
    let p := app zB zB
    let d := app (app zB p) q
    let e := app (app zB q) d
    LOSteps (zZeroActiveResidual code argument n args)
      (zApplyArgs
        (app (app (app zB zA) zB)
          (app (app zA (app zB zA)) zB))
        (d :: e :: argument :: zPositiveActiveHistory n code argument args)) := by
  let code := app zA zA
  let q := app code zB
  let p := app zB zB
  let d := app (app zB p) q
  let e := app (app zB q) d
  let ba := app zB zA
  let q2 := app (app (app s ba) (app zA ba)) zB
  let q3 := app (app ba zB) (app (app zA ba) zB)
  have hfirst := zZeroActiveResidual_two_lo_steps n argument args
  have hthird : LOSteps
      (zApplyArgs q2 (d :: e :: argument ::
        zPositiveActiveHistory n code argument args))
      (zApplyArgs q3 (d :: e :: argument ::
        zPositiveActiveHistory n code argument args)) :=
    loStep_under_apply_args _ (by simp [q2, spine])
      (LOStep.root ba (app zA ba) zB)
  change LOSteps (zZeroActiveResidual code argument n args)
    (zApplyArgs q3 (d :: e :: argument ::
      zPositiveActiveHistory n code argument args))
  exact loSteps_trans hfirst hthird

theorem zZeroActiveResidual_three_lo_steps_index
    (n : ℕ) (argument : Term) (args : List Term) :
    zZeroActiveResidualIndex (app zA zA) args
      (zApplyArgs
        (app (app (app zB zA) zB)
          (app (app zA (app zB zA)) zB))
        (let code := app zA zA
         let q := app code zB
         let p := app zB zB
         let d := app (app zB p) q
         let e := app (app zB q) d
         d :: e :: argument :: zPositiveActiveHistory n code argument args)) = n := by
  simp only [zZeroActiveResidualIndex, zApplyArgs_spine]
  simp [zZeroActiveBase, zPositiveActiveHistory_length, zA, zB, spine]
  omega

/-- After the first six contractions lower the left-head spine to arity two,
the next strict-LO contraction consumes the first retained argument and
raises the same spine-based index by one. The output is not asserted to be a
member of the original residual family. -/
theorem zZeroActiveResidual_seven_lo_steps
    (n : ℕ) (argument : Term) (args : List Term) :
    let code := app zA zA
    let q := app code zB
    let p := app zB zB
    let d := app (app zB p) q
    let e := app (app zB q) d
    let ba := app zB zA
    let u := app (app zA ba) zB
    let v := app (app zA zB) u
    LOSteps (zZeroActiveResidual code argument n args)
      (zApplyArgs (app (app v d) (app (app u v) d))
        (e :: argument :: zPositiveActiveHistory n code argument args)) := by
  let code := app zA zA
  let q := app code zB
  let p := app zB zB
  let d := app (app zB p) q
  let e := app (app zB q) d
  let ba := app zB zA
  let q2 := app (app (app s ba) (app zA ba)) zB
  let q3 := app (app ba zB) (app (app zA ba) zB)
  let u := app (app zA ba) zB
  let v := app (app zA zB) u
  let q4 := app (app (app s zB) (app zA zB)) u
  let q5 := app (app zB u) v
  let q6 := app (app s v) (app u v)
  have noRootOfSpineFour {t : Term} (ht : spine t = 4) :
      ∀ x y z, t ≠ app (app (app s x) y) z := by
    intro x y z he
    have hsp := congrArg spine he
    rw [ht] at hsp
    norm_num [spine] at hsp
  let suffix := d :: e :: argument :: zPositiveActiveHistory n code argument args
  have hstart := zZeroActiveResidual_two_lo_steps n argument args
  have h3 : LOSteps (zApplyArgs q2 suffix) (zApplyArgs q3 suffix) :=
    loStep_under_apply_args suffix (by simp [q2, spine])
      (LOStep.root ba (app zA ba) zB)
  have hq3 : spine q3 = 4 := by simp [q3, ba, zB, spine]
  have h4 : LOSteps (zApplyArgs q3 suffix) (zApplyArgs q4 suffix) :=
    loStep_under_apply_args suffix (by simp [hq3])
      (LOStep.left u (noRootOfSpineFour hq3)
        (LOStep.root s zA zB))
  have h5 : LOSteps (zApplyArgs q4 suffix) (zApplyArgs q5 suffix) :=
    loStep_under_apply_args suffix (by simp [q4, spine])
      (LOStep.root zB (app zA zB) u)
  have h6 : LOSteps (zApplyArgs q5 suffix) (zApplyArgs q6 suffix) :=
    loStep_under_apply_args suffix (by simp [q5, zB, spine])
      (LOStep.root s u v)
  let tail := e :: argument :: zPositiveActiveHistory n code argument args
  have h7 : LOSteps (zApplyArgs q6 suffix)
      (zApplyArgs (app (app v d) (app (app u v) d)) tail) := by
    change LOSteps (zApplyArgs (app q6 d) tail)
      (zApplyArgs (app (app v d) (app (app u v) d)) tail)
    exact loStep_under_apply_args tail (by simp [q6, spine])
      (LOStep.root v (app u v) d)
  change LOSteps (zZeroActiveResidual code argument n args)
    (zApplyArgs (app (app v d) (app (app u v) d)) tail)
  exact loSteps_trans hstart (loSteps_trans h3
    (loSteps_trans h4 (loSteps_trans h5 (loSteps_trans h6 h7))))

theorem zZeroActiveResidual_seven_lo_steps_index
    (n : ℕ) (argument : Term) (args : List Term) :
    zZeroActiveResidualIndex (app zA zA) args
      (zApplyArgs
        (let code := app zA zA
         let q := app code zB
         let p := app zB zB
         let d := app (app zB p) q
         let ba := app zB zA
         let u := app (app zA ba) zB
         let v := app (app zA zB) u
         app (app v d) (app (app u v) d))
        (let code := app zA zA
         let q := app code zB
         let p := app zB zB
         let d := app (app zB p) q
         let e := app (app zB q) d
         e :: argument :: zPositiveActiveHistory n code argument args)) = n + 1 := by
  simp only [zZeroActiveResidualIndex, zApplyArgs_spine]
  simp [zZeroActiveBase, zPositiveActiveHistory_length, zA, zB, spine]
  omega

/-- Five more strict-LO contractions after the seven-step head phase expose a
second retained-argument phase. The same fixed-body spine measure then has
index `n + 3`; this is still a finite trace, not a closure theorem. -/
theorem zZeroActiveResidual_twelve_lo_steps
    (n : ℕ) (argument : Term) (args : List Term) :
    let code := app zA zA
    let q := app code zB
    let p := app zB zB
    let d := app (app zB p) q
    let e := app (app zB q) d
    let ba := app zB zA
    let u := app (app zA ba) zB
    let v := app (app zA zB) u
    let r := app (app u v) d
    let w := app (app zB p) u
    LOSteps (zZeroActiveResidual code argument n args)
      (zApplyArgs (app (app u w) (app (app zB u) w))
        (d :: r :: e :: argument :: zPositiveActiveHistory n code argument args)) := by
  let code := app zA zA
  let q := app code zB
  let p := app zB zB
  let d := app (app zB p) q
  let e := app (app zB q) d
  let ba := app zB zA
  let u := app (app zA ba) zB
  let v := app (app zA zB) u
  let r := app (app u v) d
  let w := app (app zB p) u
  let q1 := app p p
  let q2 := app (app s p) (app zB p)
  let q3 := app (app p u) w
  let q4 := app (app (app s u) (app zB u)) w
  let q5 := app (app u w) (app (app zB u) w)
  let history := zPositiveActiveHistory n code argument args
  let suffix1 := u :: d :: r :: e :: argument :: history
  let suffix2 := d :: r :: e :: argument :: history
  have noRootOfSpineFour {t : Term} (ht : spine t = 4) :
      ∀ x y z, t ≠ app (app (app s x) y) z := by
    intro x y z he
    have hsp := congrArg spine he
    rw [ht] at hsp
    norm_num [spine] at hsp
  have hstart := zZeroActiveResidual_seven_lo_steps n argument args
  have h1 : LOSteps (zApplyArgs (app zA zB) suffix1)
      (zApplyArgs q1 suffix1) :=
    loStep_under_apply_args suffix1 (by simp [zA, zB, spine])
      (LOStep.root zB zB zB)
  have h2 : LOSteps (zApplyArgs q1 suffix1)
      (zApplyArgs q2 suffix1) :=
    loStep_under_apply_args suffix1 (by simp [q1, p, zB, spine])
      (LOStep.root s zB p)
  have h3 : LOSteps (zApplyArgs q2 suffix1)
      (zApplyArgs q3 suffix2) := by
    change LOSteps (zApplyArgs (app q2 u) suffix2)
      (zApplyArgs q3 suffix2)
    exact loStep_under_apply_args suffix2 (by simp [q2, spine])
      (LOStep.root p (app zB p) u)
  have h4src : spine q3 = 4 := by simp [q3, p, zB, spine]
  have h4 : LOSteps (zApplyArgs q3 suffix2)
      (zApplyArgs q4 suffix2) :=
    loStep_under_apply_args suffix2 (by simp [h4src])
      (LOStep.left w (noRootOfSpineFour h4src)
        (LOStep.root s zB u))
  have h5 : LOSteps (zApplyArgs q4 suffix2)
      (zApplyArgs q5 suffix2) :=
    loStep_under_apply_args suffix2 (by simp [q4, spine])
      (LOStep.root u (app zB u) w)
  change LOSteps (zZeroActiveResidual code argument n args)
    (zApplyArgs q5 suffix2)
  have hstart' : LOSteps (zZeroActiveResidual code argument n args)
      (zApplyArgs (app zA zB) suffix1) := by
    simpa [zApplyArgs, suffix1, v, r, u, ba] using hstart
  exact loSteps_trans hstart' (loSteps_trans h1
    (loSteps_trans h2 (loSteps_trans h3 (loSteps_trans h4 h5))))

theorem zZeroActiveResidual_twelve_lo_steps_index
    (n : ℕ) (argument : Term) (args : List Term) :
    zZeroActiveResidualIndex (app zA zA) args
      (zApplyArgs
        (let p := app zB zB
         let ba := app zB zA
         let u := app (app zA ba) zB
         let w := app (app zB p) u
         app (app u w) (app (app zB u) w))
        (let code := app zA zA
         let q := app code zB
         let p := app zB zB
         let d := app (app zB p) q
         let e := app (app zB q) d
         let ba := app zB zA
         let u := app (app zA ba) zB
         let v := app (app zA zB) u
         let r := app (app u v) d
         d :: r :: e :: argument :: zPositiveActiveHistory n code argument args)) = n + 3 := by
  simp only [zZeroActiveResidualIndex, zApplyArgs_spine]
  simp [zZeroActiveBase, zPositiveActiveHistory_length, zA, zB, spine]
  omega

/-- The first strict-LO step after the twelve-step endpoint contracts the
leftmost occurrence of `A (B A) B` and preserves the spine decoder. -/
theorem zZeroActiveResidual_thirteen_lo_steps
    (n : ℕ) (argument : Term) (args : List Term) :
    let code := app zA zA
    let q := app code zB
    let p := app zB zB
    let d := app (app zB p) q
    let e := app (app zB q) d
    let ba := app zB zA
    let u := app (app zA ba) zB
    let v := app (app zA zB) u
    let r := app (app u v) d
    let w := app (app zB p) u
    let u1 := app (app (app zB ba) (app zB ba)) zB
    let q6 := app (app u1 w) (app (app zB u) w)
    LOSteps (zZeroActiveResidual code argument n args)
      (zApplyArgs q6
        (d :: r :: e :: argument :: zPositiveActiveHistory n code argument args)) := by
  let code := app zA zA
  let q := app code zB
  let p := app zB zB
  let d := app (app zB p) q
  let e := app (app zB q) d
  let ba := app zB zA
  let u := app (app zA ba) zB
  let v := app (app zA zB) u
  let r := app (app u v) d
  let w := app (app zB p) u
  let q5 := app (app u w) (app (app zB u) w)
  let u1 := app (app (app zB ba) (app zB ba)) zB
  let q6 := app (app u1 w) (app (app zB u) w)
  let suffix := d :: r :: e :: argument :: zPositiveActiveHistory n code argument args
  have noRootOfSpineNotThree {t : Term} (ht : spine t ≠ 3) :
      ∀ x y z, t ≠ app (app (app s x) y) z := by
    intro x y z he
    have hsp := congrArg spine he
    simp [spine] at hsp
    exact ht hsp
  have hu : LOStep u u1 := by
    apply LOStep.left zB
    · exact noRootOfSpineNotThree (by simp [zA, zB, spine])
    · exact LOStep.root zB zB ba
  have hq : LOStep q5 q6 := by
    apply LOStep.left (app (app zB u) w)
    · exact noRootOfSpineNotThree (by simp [u, zA, zB, spine])
    · apply LOStep.left w
      · exact noRootOfSpineNotThree (by simp [u, zA, zB, spine])
      · exact hu
  have h12 : LOSteps (zZeroActiveResidual code argument n args)
      (zApplyArgs q5 suffix) := by
    simpa [q5, suffix] using
      zZeroActiveResidual_twelve_lo_steps n argument args
  have h13 : LOSteps (zApplyArgs q5 suffix) (zApplyArgs q6 suffix) :=
    loStep_under_apply_args suffix (by simp [q5, u, zA, zB, spine]) hq
  change LOSteps (zZeroActiveResidual code argument n args)
    (zApplyArgs q6 suffix)
  exact loSteps_trans h12 h13

theorem zZeroActiveResidual_thirteen_lo_steps_index
    (n : ℕ) (argument : Term) (args : List Term) :
    zZeroActiveResidualIndex (app zA zA) args
      (zApplyArgs
        (let p := app zB zB
         let ba := app zB zA
         let u := app (app zA ba) zB
         let w := app (app zB p) u
         let u1 := app (app (app zB ba) (app zB ba)) zB
         app (app u1 w) (app (app zB u) w))
        (let code := app zA zA
         let q := app code zB
         let p := app zB zB
         let d := app (app zB p) q
         let e := app (app zB q) d
         let ba := app zB zA
         let u := app (app zA ba) zB
         let v := app (app zA zB) u
         let r := app (app u v) d
         d :: r :: e :: argument :: zPositiveActiveHistory n code argument args)) = n + 3 := by
  simp only [zZeroActiveResidualIndex, zApplyArgs_spine]
  simp [zZeroActiveBase, zPositiveActiveHistory_length, zA, zB, spine]
  omega

/-- The next strict-LO step contracts `B (B A) (B (B A))` inside the
leftmost head and lowers the decoded spine index by one. -/
theorem zZeroActiveResidual_fourteen_lo_steps
    (n : ℕ) (argument : Term) (args : List Term) :
    let code := app zA zA
    let q := app code zB
    let p := app zB zB
    let d := app (app zB p) q
    let e := app (app zB q) d
    let ba := app zB zA
    let u := app (app zA ba) zB
    let v := app (app zA zB) u
    let r := app (app u v) d
    let w := app (app zB p) u
    let x := app zB ba
    let u2 := app (app (app s x) (app ba x)) zB
    let q7 := app (app u2 w) (app (app zB u) w)
    LOSteps
      (zZeroActiveResidual code argument n args)
      (zApplyArgs q7
        (d :: r :: e :: argument :: zPositiveActiveHistory n code argument args)) := by
  let code := app zA zA
  let q := app code zB
  let p := app zB zB
  let d := app (app zB p) q
  let e := app (app zB q) d
  let ba := app zB zA
  let u := app (app zA ba) zB
  let v := app (app zA zB) u
  let r := app (app u v) d
  let w := app (app zB p) u
  let x := app zB ba
  let u1 := app (app (app zB ba) x) zB
  let u1' := app (app (app s x) (app ba x)) zB
  let q6 := app (app u1 w) (app (app zB u) w)
  let q7 := app (app u1' w) (app (app zB u) w)
  let suffix := d :: r :: e :: argument :: zPositiveActiveHistory n code argument args
  have noRootOfSpineNotThree {t : Term} (ht : spine t ≠ 3) :
      ∀ x y z, t ≠ app (app (app s x) y) z := by
    intro x y z he
    have hsp := congrArg spine he
    simp [spine] at hsp
    exact ht hsp
  have hu : LOStep u1 u1' := by
    apply LOStep.left zB
    · exact noRootOfSpineNotThree
        (by norm_num [spine, u1, x, ba, zA, zB])
    · exact LOStep.root s ba x
  have hq : LOStep q6 q7 := by
    apply LOStep.left (app (app zB u) w)
    · exact noRootOfSpineNotThree
        (by norm_num [spine, q6, u1, x, ba, zA, zB, w])
    · apply LOStep.left w
      · exact noRootOfSpineNotThree
          (by norm_num [spine, u1, x, ba, zA, zB, w])
      · exact hu
  have h14 := loStep_under_apply_args suffix
    (by norm_num [spine, q6, u1, x, ba, zA, zB, w]) hq
  have h13 : LOSteps (zZeroActiveResidual code argument n args)
      (zApplyArgs q6 suffix) := by
    simpa only [q6, u1, w, x, ba, u, p, suffix] using
      zZeroActiveResidual_thirteen_lo_steps n argument args
  change LOSteps (zZeroActiveResidual code argument n args)
    (zApplyArgs q7 suffix)
  exact loSteps_trans h13 h14

theorem zZeroActiveResidual_fourteen_lo_steps_index
    (n : ℕ) (argument : Term) (args : List Term) :
    zZeroActiveResidualIndex (app zA zA) args
      (zApplyArgs
        (let p := app zB zB
         let ba := app zB zA
         let u := app (app zA ba) zB
         let w := app (app zB p) u
         let x := app zB ba
         let u2 := app (app (app s x) (app ba x)) zB
         app (app u2 w) (app (app zB u) w))
        (let code := app zA zA
         let q := app code zB
         let p := app zB zB
         let d := app (app zB p) q
         let e := app (app zB q) d
         let ba := app zB zA
         let u := app (app zA ba) zB
         let v := app (app zA zB) u
         let r := app (app u v) d
         d :: r :: e :: argument :: zPositiveActiveHistory n code argument args)) = n + 2 := by
  simp only [zZeroActiveResidualIndex, zApplyArgs_spine]
  simp [zZeroActiveBase, zPositiveActiveHistory_length, zA, zB, spine]
  omega

/-- Waldmann's Q class: a term with some application node whose left child
is itself an application (equivalently, a subterm with at least two S-spine
arguments). -/
inductive zQ : Term → Prop where
  | preRedex (a b c : Term) : zQ (app (app a b) c)
  | left {a b : Term} : zQ a → zQ (app a b)
  | right {a b : Term} : zQ b → zQ (app a b)

def zQQQ (t : Term) : Prop :=
  ∃ a b c, t = app (app a b) c ∧ zQ a ∧ zQ b ∧ zQ c

/-- The exact active core at the 14-step `A A` endpoint is in the QQQ
criterion: each of its three left-associated factors contains a pre-redex. -/
theorem zZeroActiveResidual_fourteen_core_qqq :
    let ba := app zB zA
    let u := app (app zA ba) zB
    let p := app zB zB
    let w := app (app zB p) u
    let x := app zB ba
    let u2 := app (app (app s x) (app ba x)) zB
    zQQQ (app (app u2 w) (app (app zB u) w)) := by
  let ba := app zB zA
  let u := app (app zA ba) zB
  let p := app zB zB
  let w := app (app zB p) u
  let x := app zB ba
  let u2 := app (app (app s x) (app ba x)) zB
  change zQQQ (app (app u2 w) (app (app zB u) w))
  refine ⟨u2, w, app (app zB u) w, rfl, ?_, ?_, ?_⟩
  · apply zQ.left
    exact zQ.preRedex s x (app ba x)
  · apply zQ.left
    exact zQ.preRedex s s p
  · apply zQ.left
    exact zQ.preRedex s s u

#print axioms zZeroActiveResidual_two_lo_steps
#print axioms zZeroActiveResidual_two_lo_steps_spine_drop
#print axioms zZeroActiveResidual_two_lo_steps_index
#print axioms zZeroActiveResidual_three_lo_steps
#print axioms zZeroActiveResidual_three_lo_steps_index
#print axioms zZeroActiveResidual_seven_lo_steps
#print axioms zZeroActiveResidual_seven_lo_steps_index
#print axioms zZeroActiveResidual_twelve_lo_steps
#print axioms zZeroActiveResidual_twelve_lo_steps_index
#print axioms zZeroActiveResidual_thirteen_lo_steps
#print axioms zZeroActiveResidual_thirteen_lo_steps_index
#print axioms zZeroActiveResidual_fourteen_lo_steps
#print axioms zZeroActiveResidual_fourteen_lo_steps_index

theorem zZeroActiveResidual_injective
    (code argument : Term) (args : List Term) {m n : ℕ}
    (h : zZeroActiveResidual code argument m args =
      zZeroActiveResidual code argument n args) : m = n := by
  have hs := congrArg spine h
  rw [zZeroActiveResidual_spine, zZeroActiveResidual_spine] at hs
  omega

#print axioms zZeroActiveResidual_injective

/-- Every positive tower iterator descends by strict LO to its zero iterator,
while each generated continuation is retained as a new leftmost argument. -/
theorem zPositive_active_iterator_descends_to_zero_lo
    (n : ℕ) (code argument : Term) (args : List Term) (continuation : Term) :
    let q := app code zB
    let iterator := app (app (zTower n) zB) q
    let zeroIterator := app (app zA zB) q
    LOSteps
      (app (app s (zApplyArgs (app iterator argument) args)) continuation)
      (app (app s
        (zApplyArgs (app zeroIterator argument)
          (zPositiveActiveHistory n code argument args))) continuation) := by
  induction n generalizing args with
  | zero => exact LOSteps.refl _
  | succ n ih =>
      let q := app code zB
      let lower := app (app (zTower n) zB) q
      let generated := app (app q lower) argument
      have hstep := zPositive_active_iterator_drain_args_lo
        n code argument args continuation
      have hrest := ih (generated :: args)
      change LOSteps
        (app (app s (zApplyArgs
          (app (app (app (zTower (n + 1)) zB) (app code zB)) argument)
          args)) continuation)
        (app (app s
          (zApplyArgs
            (app (app (app zA zB) (app code zB)) argument)
            (zPositiveActiveHistory (n + 1) code argument args))) continuation)
      exact loSteps_trans hstep hrest

#print axioms zPositive_active_iterator_descends_to_zero_lo

/-- Composing the uniform positive descent with the zero-frame macro yields a
single exact strict-LO characterization of the active iterator at its zero
endpoint, with every generated argument retained. -/
theorem zPositive_active_iterator_to_zero_activation_lo
    (n : ℕ) (code argument : Term) (args : List Term) (continuation : Term) :
    let q := app code zB
    let iterator := app (app (zTower n) zB) q
    let p := app zB zB
    let d := app (app zB p) q
    let activated := app (app q d) (app (app zB q) d)
    LOSteps
      (app (app s (zApplyArgs (app iterator argument) args)) continuation)
      (app (app s
        (zApplyArgs activated
          (argument :: zPositiveActiveHistory n code argument args))) continuation) := by
  let q := app code zB
  let iterator := app (app (zTower n) zB) q
  let p := app zB zB
  let d := app (app zB p) q
  let activated := app (app q d) (app (app zB q) d)
  have hdescent := zPositive_active_iterator_descends_to_zero_lo
    n code argument args continuation
  have hzero := zZero_active_iterator_drain_args_lo code
    (argument :: zPositiveActiveHistory n code argument args) continuation
  change LOSteps
    (app (app s (zApplyArgs (app iterator argument) args)) continuation)
    (app (app s
      (zApplyArgs activated
        (argument :: zPositiveActiveHistory n code argument args))) continuation)
  exact loSteps_trans hdescent hzero

#print axioms zPositive_active_iterator_to_zero_activation_lo

/-- The composed strict-LO path lands in the named zero-residual family whose
left-spine length decodes the starting iterator index. -/
theorem zPositive_active_iterator_to_zero_residual_lo
    (n : ℕ) (code argument : Term) (args : List Term) (continuation : Term) :
    let q := app code zB
    let iterator := app (app (zTower n) zB) q
    LOSteps
      (app (app s (zApplyArgs (app iterator argument) args)) continuation)
      (app (app s (zZeroActiveResidual code argument n args)) continuation) := by
  simpa [zZeroActiveResidual, zZeroActiveBase] using
    zPositive_active_iterator_to_zero_activation_lo
      n code argument args continuation

#print axioms zPositive_active_iterator_to_zero_residual_lo

/-- One positive tower layer peels from the left continuation, while the
previous wait residual is wrapped under S and the older body application is
retained as a trailing argument. This is an exact strict-LO recurrence. -/
theorem zPositive_wait_recurrence (n : ℕ) (code : Term) :
    let q := app code zB
    let h := app (app (zTower (n + 1)) zB) q
    LOSteps (zPositiveWait (n + 1) code)
      (app (app s (zPositiveWait n code)) (app q h)) := by
  let q := app code zB
  let h := app (app (zTower (n + 1)) zB) q
  change LOSteps (app (app s h) (app q h))
    (app (app s (zPositiveWait n code)) (app q h))
  have hiterator := zPositive_frame_reactivation_lo n code zB
  have hlift : LOSteps
      (app (app s h) (app q h))
      (app (app s (app (app zB q) (app (app (zTower n) zB) q))) (app q h)) := by
    exact loSteps_under_s_with_suffix hiterator
  have hroot : LOStep
      (app (app s (app (app zB q) (app (app (zTower n) zB) q))) (app q h))
      (app (app s (app (app s (app (app (zTower n) zB) q))
        (app q (app (app (zTower n) zB) q)))) (app q h)) := by
    exact loStep_under_s_with_suffix
      (LOStep.root s q (app (app (zTower n) zB) q))
  refine loSteps_trans hlift ?_
  refine LOSteps.next hroot (LOSteps.refl _)

#print axioms zPositive_wait_recurrence

/-- The finite archive-shaped residual after peeling the positive iterator.
At each layer the older body application is retained as a new right suffix. -/
def zPositiveWaitHistory : ℕ → Term → Term
  | 0, code => zPositiveWait 0 code
  | n + 1, code =>
      let q := app code zB
      let h := app (app (zTower (n + 1)) zB) q
      app (app s (zPositiveWaitHistory n code)) (app q h)

theorem zPositive_wait_unwind (n : ℕ) (code : Term) :
    LOSteps (zPositiveWait n code) (zPositiveWaitHistory n code) := by
  induction n with
  | zero => exact LOSteps.refl _
  | succ n ih =>
    let q := app code zB
    let h := app (app (zTower (n + 1)) zB) q
    change LOSteps (zPositiveWait (n + 1) code)
      (app (app s (zPositiveWaitHistory n code)) (app q h))
    exact loSteps_trans (zPositive_wait_recurrence n code)
      (loSteps_under_s_with_suffix ih)

#print axioms zPositive_wait_unwind

theorem zPositive_wait_history_leaves (n : ℕ) (code : Term) :
    leaves (zPositiveWaitHistory n code) =
      n * n + (2 * leaves code + 13) * n + 3 * leaves code + 21 := by
  induction n with
  | zero =>
    simp [zPositiveWaitHistory, zPositiveWait, leaves, zTower, zA, zB]
    ring
  | succ n ih =>
    simp [zPositiveWaitHistory, leaves, zTower, zB, ztower_leaves, ih]
    ring

#print axioms zPositive_wait_history_leaves

theorem zPositive_wait_history_leaves_succ_gt (n : ℕ) (code : Term) :
    leaves (zPositiveWaitHistory n code) <
      leaves (zPositiveWaitHistory (n + 1) code) := by
  rw [zPositive_wait_history_leaves, zPositive_wait_history_leaves]
  nlinarith [leaves_pos code]

theorem zPositive_wait_history_size_strictMono (code : Term) {m n : ℕ}
    (h : m < n) :
    leaves (zPositiveWaitHistory m code) <
      leaves (zPositiveWaitHistory n code) := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hsucc := zPositive_wait_history_leaves_succ_gt n code
    by_cases he : m = n
    · subst m
      exact hsucc
    · have hmn : m < n := by omega
      exact lt_trans (ih hmn) hsucc

theorem zPositive_wait_history_injective (code : Term) :
    Function.Injective (fun n => zPositiveWaitHistory n code) := by
  intro m n h
  by_contra hne
  have hsizes := congrArg leaves h
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hlt' := zPositive_wait_history_size_strictMono code hlt
    rw [hsizes] at hlt'
    exact Nat.lt_irrefl _ hlt'
  · have hgt' := zPositive_wait_history_size_strictMono code hgt
    rw [hsizes] at hgt'
    exact Nat.lt_irrefl _ hgt'

#print axioms zPositive_wait_history_injective

#print axioms normal_args_root_unique
#print axioms zconfig_step_closed
#print axioms zconfig_has_step
#print axioms zConfigCode_frame_application_exposes_two_steps


theorem steps_trans {a b c : Term} (h : Steps a b) (k : Steps b c) :
    Steps a c := by
  induction h with
  | refl _ => exact k
  | next hs ht ih => exact Steps.next hs (ih k)

theorem steps_left {a b : Term} (h : Steps a b) (r : Term) :
    Steps (app a r) (app b r) := by
  induction h with
  | refl _ => exact Steps.refl _
  | next hs ht ih => exact Steps.next (Step.left r hs) ih

theorem steps_right (l : Term) {a b : Term} (h : Steps a b) :
    Steps (app l a) (app l b) := by
  induction h with
  | refl _ => exact Steps.refl _
  | next hs ht ih => exact Steps.next (Step.right l hs) ih

/-- The tower pair is a one-counter loop with a frozen garbage frame.
    Each countdown step decrements the left tower index and adds one frame;
    at zero, `A` resets both active indices to the successor of the right one. -/
theorem ztower_counter_macro (k l : ℕ) :
    Steps (app (zTower k) (zTower l))
      (zFrameIter (zTower l) k
        (app (zTower (l+1)) (zTower (l+1)))) := by
  induction k with
  | zero =>
      exact Steps.next (ztower_grow l) (Steps.refl _)
  | succ k ih =>
      simpa [zFrameIter, zFrame] using
        (Steps.next (ztower_countdown k (zTower l))
          (steps_right (app s (zTower l)) ih))

theorem ztower_counter_macro_has_injective_code (k l : ℕ) :
    zFrameIter (zTower l) k
      (app (zTower (l+1)) (zTower (l+1))) =
        zConfigCode (List.replicate k l) (l+1) (l+1) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [zFrameIter, zFrame, zConfigCode, List.replicate, ih]

#print axioms ztower_counter_macro
#print axioms ztower_counter_macro_has_injective_code

/-- One countdown/reset step leaves different observable output shapes in the
    zero and positive cases. This is a branch signal, not yet a dispatcher. -/
theorem ztower_zero_succ_outputs_ne (k l : ℕ) :
    app (zTower (l+1)) (zTower (l+1)) ≠
      app (app s (zTower l)) (app (zTower k) (zTower l)) := by
  intro h
  have hsizes := congrArg leaves h
  simp only [leaves, ztower_leaves] at hsizes
  omega

/-! The raw active-pair interpretation `(left tower, right tower)` does not
preserve the right coordinate at the zero reset. This rules out that direct
two-register reading; an archive-aware or different decoder is still open. -/
theorem ztower_reset_does_not_preserve_right_rail (l : ℕ) :
    app (zTower (l+1)) (zTower (l+1)) ≠
      app (zTower (l+1)) (zTower l) := by
  intro h
  have hsizes := congrArg leaves h
  simp only [leaves, ztower_leaves] at hsizes
  omega

#print axioms ztower_leaves
#print axioms ztower_zero_succ_outputs_ne
#print axioms ztower_reset_does_not_preserve_right_rail

theorem independent_pair {a b c d : Term} (ha : Steps a b) (hc : Steps c d) :
    Steps (app (app s a) c) (app (app s b) d) :=
  steps_trans (steps_left (steps_right s ha) c) (steps_right (app s b) hc)

/-- After one root contraction the copies can evolve independently. -/
theorem duplicator_independent {z u v : Term}
    (hu : Steps z u) (hv : Steps z v) :
    Steps (app (app (app s s) s) z)
      (app (app s u) (app s v)) :=
  Steps.next (Step.root s s z) (independent_pair hu (steps_right s hv))

#print axioms steps_trans
#print axioms steps_left
#print axioms steps_right
#print axioms independent_pair
#print axioms duplicator_independent


/-- A root contraction can create a second active head without inspecting
    either of its two input subtrees. -/
theorem activate_first (y z : Term) :
    Step (app (app (app s (app s s)) y) z)
      (app (app (app s s) z) (app y z)) :=
  Step.root (app s s) y z

theorem activate_second (y z : Term) :
    Step (app (app (app s s) z) (app y z))
      (app (app s (app y z)) (app z (app y z))) :=
  Step.root s z (app y z)

theorem activation_two_steps (y z : Term) :
    Steps (app (app (app s (app s s)) y) z)
      (app (app s (app y z)) (app z (app y z))) :=
  Steps.next (activate_first y z) (Steps.next (activate_second y z) (Steps.refl _))

#print axioms activate_first
#print axioms activate_second
#print axioms activation_two_steps


/-- Symbolic syntax with inert labeled holes. -/
inductive Template where
  | s : Template
  | hole : ℕ → Template
  | app : Template → Template → Template

def eraseTemplate : Template → Term
  | .s => s
  | .hole _ => s
  | .app l r => app (eraseTemplate l) (eraseTemplate r)

inductive SymbolicStep : Template → Template → Prop where
  | root (x y z : Template) :
      SymbolicStep (.app (.app (.app .s x) y) z) (.app (.app x z) (.app y z))
  | left {a b : Template} (r : Template) :
      SymbolicStep a b → SymbolicStep (.app a r) (.app b r)
  | right (l : Template) {a b : Template} :
      SymbolicStep a b → SymbolicStep (.app l a) (.app l b)

theorem erase_symbolic_step {a b : Template} (h : SymbolicStep a b) :
    Step (eraseTemplate a) (eraseTemplate b) := by
  induction h with
  | root x y z => exact Step.root (eraseTemplate x) (eraseTemplate y) (eraseTemplate z)
  | left r hs ih => exact Step.left (eraseTemplate r) ih
  | right l hs ih => exact Step.right (eraseTemplate l) ih

def depthSum : Term → ℕ
  | s => 0
  | app l r => depthSum l + depthSum r + leaves l + leaves r

/-- At fixed leaf count a contraction strictly decreases total leaf depth. -/
theorem equal_size_depth_decreases {a b : Term} (h : Step a b)
    (he : leaves a = leaves b) : depthSum b < depthSum a := by
  induction h with
  | root x y z =>
    have hx := leaves_pos x
    cases z with
    | s =>
      simp only [depthSum, leaves] at *
      omega
    | app l r =>
      have hl := leaves_pos l
      have hr := leaves_pos r
      simp only [leaves] at he
      omega
  | left r hs ih =>
    simp only [leaves, depthSum] at he ⊢
    have hh := ih (by omega)
    omega
  | right l hs ih =>
    simp only [leaves, depthSum] at he ⊢
    have hh := ih (by omega)
    omega

#print axioms erase_symbolic_step
#print axioms equal_size_depth_decreases


/-- A hole is an inert leaf, never a symbolic redex source. -/
def isHole : Template → Prop
  | .hole _ => True
  | _ => False

def Unsafe : Template → Prop
  | .s => False
  | .hole _ => False
  | .app l r => isHole l ∨ Unsafe l ∨ Unsafe r

theorem symbolic_source_not_hole {a b : Template} (h : SymbolicStep a b) :
    ¬ isHole a := by
  cases h <;> simp [isHole]

/-- An exposed inert function-position hole cannot be erased by S rewriting. -/
theorem symbolic_unsafe_persists {a b : Template} (h : SymbolicStep a b) :
    Unsafe a → Unsafe b := by
  induction h with
  | root x y z =>
    simp only [Unsafe, isHole]
    tauto
  | left r hs ih =>
    intro hu
    simp only [Unsafe] at hu ⊢
    rcases hu with hh | hh | hh
    · exact False.elim (symbolic_source_not_hole hs hh)
    · exact Or.inr (Or.inl (ih hh))
    · exact Or.inr (Or.inr hh)
  | right l hs ih =>
    intro hu
    simp only [Unsafe] at hu ⊢
    rcases hu with hh | hh | hh
    · exact Or.inl hh
    · exact Or.inr (Or.inl hh)
    · exact Or.inr (Or.inr (ih hh))

inductive SymbolicSteps : Template → Template → Prop where
  | refl (t : Template) : SymbolicSteps t t
  | next {a b c : Template} : SymbolicStep a b → SymbolicSteps b c → SymbolicSteps a c

theorem symbolic_unsafe_steps {a b : Template} (h : SymbolicSteps a b) :
    Unsafe a → Unsafe b := by
  induction h with
  | refl t => exact id
  | next hs ht ih => exact fun hu => ih (symbolic_unsafe_persists hs hu)

/-- Confluence toward a common normal form is an explicit hypothesis here;
    the orthogonality theorem is not formalized by this declaration. -/
theorem protected_common_descendant {a n : Template}
    (hc : ∀ b, SymbolicSteps a b → SymbolicSteps b n)
    (hn : ¬ Unsafe n) {b : Template} (hb : SymbolicSteps a b) :
    ¬ Unsafe b := by
  intro hu
  exact hn (symbolic_unsafe_steps (hc b hb) hu)

#print axioms symbolic_source_not_hole
#print axioms symbolic_unsafe_persists
#print axioms symbolic_unsafe_steps
#print axioms protected_common_descendant


/-- Parallel reduction: reduce subterms, optionally contracting a root
    redex with the same reduced argument in both copies. -/
inductive Parallel : Template → Template → Prop where
  | s : Parallel .s .s
  | hole (i : ℕ) : Parallel (.hole i) (.hole i)
  | app {a b c d : Template} : Parallel a b → Parallel c d →
      Parallel (.app a c) (.app b d)
  | root {x y z x' y' z' : Template} :
      Parallel x x' → Parallel y y' → Parallel z z' →
      Parallel (.app (.app (.app .s x) y) z) (.app (.app x' z') (.app y' z'))

theorem parallel_refl (t : Template) : Parallel t t := by
  induction t with
  | s => exact Parallel.s
  | hole i => exact Parallel.hole i
  | app l r hl hr => exact Parallel.app hl hr

theorem symbolic_step_parallel {a b : Template} (h : SymbolicStep a b) :
    Parallel a b := by
  induction h with
  | root x y z => exact Parallel.root (parallel_refl x) (parallel_refl y) (parallel_refl z)
  | left r hs ih => exact Parallel.app ih (parallel_refl r)
  | right l hs ih => exact Parallel.app (parallel_refl l) ih

theorem symbolic_steps_trans {a b c : Template}
    (h : SymbolicSteps a b) (k : SymbolicSteps b c) : SymbolicSteps a c := by
  induction h with
  | refl t => exact k
  | next hs ht ih => exact SymbolicSteps.next hs (ih k)

theorem symbolic_steps_left {a b : Template} (h : SymbolicSteps a b)
    (r : Template) : SymbolicSteps (.app a r) (.app b r) := by
  induction h with
  | refl t => exact SymbolicSteps.refl _
  | next hs ht ih => exact SymbolicSteps.next (SymbolicStep.left r hs) ih

theorem symbolic_steps_right (l : Template) {a b : Template}
    (h : SymbolicSteps a b) : SymbolicSteps (.app l a) (.app l b) := by
  induction h with
  | refl t => exact SymbolicSteps.refl _
  | next hs ht ih => exact SymbolicSteps.next (SymbolicStep.right l hs) ih

theorem parallel_sequential {a b : Template} (h : Parallel a b) :
    SymbolicSteps a b := by
  induction h with
  | s => exact SymbolicSteps.refl _
  | hole i => exact SymbolicSteps.refl _
  | app hl hr il ir =>
    exact symbolic_steps_trans (symbolic_steps_left il _) (symbolic_steps_right _ ir)
  | root hx hy hz ix iy iz =>
    exact symbolic_steps_trans
      (symbolic_steps_left (symbolic_steps_left (symbolic_steps_right .s ix) _) _)
      (symbolic_steps_trans (symbolic_steps_left (symbolic_steps_right _ iy) _)
        (symbolic_steps_trans (symbolic_steps_right _ iz)
          (SymbolicSteps.next (SymbolicStep.root _ _ _) (SymbolicSteps.refl _))))

#print axioms parallel_refl
#print axioms symbolic_step_parallel
#print axioms symbolic_steps_trans
#print axioms symbolic_steps_left
#print axioms symbolic_steps_right
#print axioms parallel_sequential



/-- The root S contraction or its lift along the left spine. -/
inductive HeadStep : Template → Template → Prop where
  | root (x y z : Template) :
      HeadStep (.app (.app (.app .s x) y) z) (.app (.app x z) (.app y z))
  | left {a b : Template} (r : Template) : HeadStep a b → HeadStep (.app a r) (.app b r)

inductive HeadSteps : Template → Template → Prop where
  | refl (t : Template) : HeadSteps t t
  | next {a b c : Template} : HeadStep a b → HeadSteps b c → HeadSteps a c

theorem head_step_symbolic {a b : Template} (h : HeadStep a b) : SymbolicStep a b := by
  induction h with
  | root x y z => exact SymbolicStep.root x y z
  | left r hs ih => exact SymbolicStep.left r ih

theorem head_steps_left {a b : Template} (h : HeadSteps a b) (r : Template) :
    HeadSteps (.app a r) (.app b r) := by
  induction h with
  | refl _ => exact HeadSteps.refl _
  | next hs ht ih => exact HeadSteps.next (HeadStep.left r hs) ih

/-- Identical atomic head and arity, with parallel-related spine arguments. -/
inductive SpineParallel : Template → Template → Prop where
  | s : SpineParallel .s .s
  | hole (i : ℕ) : SpineParallel (.hole i) (.hole i)
  | append {a b r q : Template} : SpineParallel a b → Parallel r q →
      SpineParallel (.app a r) (.app b q)

/-- W2-AG: parallel reduction factors into a finite head prefix followed
    by parallel reduction of the spine arguments. -/
theorem parallel_head_factor {t u : Template} (h : Parallel t u) :
    ∃ v, HeadSteps t v ∧ SpineParallel v u := by
  induction h with
  | s => exact ⟨_, HeadSteps.refl _, SpineParallel.s⟩
  | hole i => exact ⟨_, HeadSteps.refl _, SpineParallel.hole i⟩
  | app hl hr il ir =>
    obtain ⟨v, hv, hp⟩ := il
    exact ⟨_, head_steps_left hv _, SpineParallel.append hp hr⟩
  | root hx hy hz ix iy iz =>
    obtain ⟨v, hv, hp⟩ := ix
    exact ⟨_, HeadSteps.next (HeadStep.root _ _ _)
        (head_steps_left (head_steps_left hv _) _),
      SpineParallel.append (SpineParallel.append hp hz) (Parallel.app hy hz)⟩

inductive SpineArgument : Template → Template → Prop where
  | last (l r : Template) : SpineArgument (.app l r) r
  | earlier {l a : Template} (r : Template) : SpineArgument l a →
      SpineArgument (.app l r) a

inductive BadHead : Template → Prop where
  | applied (i : ℕ) (r : Template) : BadHead (.app (.hole i) r)
  | more {l : Template} (r : Template) : BadHead l → BadHead (.app l r)

theorem spine_parallel_argument {v u a : Template}
    (h : SpineParallel v u) (ha : SpineArgument u a) :
    ∃ b, SpineArgument v b ∧ Parallel b a := by
  induction h generalizing a with
  | s => cases ha
  | hole i => cases ha
  | append hl hr ih =>
    cases ha with
    | last => exact ⟨_, SpineArgument.last _ _, hr⟩
    | earlier r harg =>
      obtain ⟨b, hb, hp⟩ := ih harg
      exact ⟨b, SpineArgument.earlier _ hb, hp⟩

theorem spine_parallel_bad {v u : Template} (h : SpineParallel v u)
    (hu : BadHead u) : BadHead v := by
  induction h with
  | s => cases hu
  | hole i => cases hu
  | append hl hr ih =>
    cases hu with
    | applied i r =>
      cases hl
      exact BadHead.applied _ _
    | more r hb => exact BadHead.more _ (ih hb)

/-- A head step in the parallel-related spine can be matched on the source,
    with parallel-related results. -/
theorem spine_parallel_head {v u u' : Template} (hs : HeadStep u u')
    (h : SpineParallel v u) : ∃ v', HeadStep v v' ∧ Parallel v' u' := by
  induction hs generalizing v with
  | root x y z =>
    cases h with
    | append h1 hz =>
      cases h1 with
      | append h2 hy =>
        cases h2 with
        | append h3 hx =>
          cases h3
          exact ⟨_, HeadStep.root _ _ _, Parallel.app (Parallel.app hx hz) (Parallel.app hy hz)⟩
  | left r hs ih =>
    cases h with
    | append hl hr =>
      obtain ⟨v', hv, hp⟩ := ih hl
      exact ⟨_, HeadStep.left _ hv, Parallel.app hp hr⟩

def ObservationClosed (P : Template → Prop) : Prop :=
  (∀ t, P t → ¬ BadHead t) ∧
  (∀ t u, P t → HeadStep t u → P u) ∧
  (∀ t a, P t → SpineArgument t a → P a)

/-- The union of all good observation-closed predicates. -/
def ObservationSafe (t : Template) : Prop :=
  ∃ P : Template → Prop, ObservationClosed P ∧ P t

theorem observation_safe_closed : ObservationClosed ObservationSafe := by
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨P, hc, hp⟩ := ht
    exact hc.1 t hp
  · intro t u ht hs
    obtain ⟨P, hc, hp⟩ := ht
    exact ⟨P, hc, hc.2.1 t u hp hs⟩
  · intro t a ht ha
    obtain ⟨P, hc, hp⟩ := ht
    exact ⟨P, hc, hc.2.2 t a hp ha⟩

theorem observation_head_steps {t u : Template} (h : HeadSteps t u)
    (ht : ObservationSafe t) : ObservationSafe u := by
  induction h with
  | refl _ => exact ht
  | next hs ht' ih =>
    exact ih (observation_safe_closed.2.1 _ _ ht hs)

/-- The parallel image of the greatest observation-closed predicate is
    itself observation closed. Hence the greatest predicate is parallel closed. -/
theorem observation_parallel_closed {t u : Template} (h : Parallel t u)
    (ht : ObservationSafe t) : ObservationSafe u := by
  let R : Template → Prop := fun w => ∃ v, ObservationSafe v ∧ Parallel v w
  have hc : ObservationClosed R := by
    refine ⟨?_, ?_, ?_⟩
    · intro w hw hb
      obtain ⟨v, hv, hp⟩ := hw
      obtain ⟨q, hq, hsp⟩ := parallel_head_factor hp
      exact observation_safe_closed.1 q (observation_head_steps hq hv) (spine_parallel_bad hsp hb)
    · intro w w' hw hs
      obtain ⟨v, hv, hp⟩ := hw
      obtain ⟨q, hq, hsp⟩ := parallel_head_factor hp
      obtain ⟨q', hstep, hpar⟩ := spine_parallel_head hs hsp
      exact ⟨q', observation_safe_closed.2.1 _ _ (observation_head_steps hq hv) hstep, hpar⟩
    · intro w a hw ha
      obtain ⟨v, hv, hp⟩ := hw
      obtain ⟨q, hq, hsp⟩ := parallel_head_factor hp
      obtain ⟨b, hb, hpar⟩ := spine_parallel_argument hsp ha
      exact ⟨b, observation_safe_closed.2.2 _ _ (observation_head_steps hq hv) hb, hpar⟩
  exact ⟨R, hc, t, ht, h⟩

#print axioms head_step_symbolic
#print axioms head_steps_left
#print axioms parallel_head_factor
#print axioms spine_parallel_argument
#print axioms spine_parallel_bad
#print axioms spine_parallel_head
#print axioms observation_safe_closed
#print axioms observation_head_steps
#print axioms observation_parallel_closed



/-- A left prefix inherits observation safety: its head steps lift through
    the final argument and all its arguments are also arguments of the whole. -/
theorem observation_safe_left {l r : Template}
    (h : ObservationSafe (.app l r)) : ObservationSafe l := by
  let R : Template → Prop := fun t => ObservationSafe t ∨ ∃ a, ObservationSafe (.app t a)
  have hc : ObservationClosed R := by
    refine ⟨?_, ?_, ?_⟩
    · intro t ht hb
      rcases ht with ht | ⟨a, ha⟩
      · exact observation_safe_closed.1 t ht hb
      · exact observation_safe_closed.1 _ ha (BadHead.more a hb)
    · intro t u ht hs
      rcases ht with ht | ⟨a, ha⟩
      · exact Or.inl (observation_safe_closed.2.1 _ _ ht hs)
      · exact Or.inr ⟨a, observation_safe_closed.2.1 _ _ ha (HeadStep.left a hs)⟩
    · intro t b ht hb
      rcases ht with ht | ⟨a, ha⟩
      · exact Or.inl (observation_safe_closed.2.2 _ _ ht hb)
      · exact Or.inl (observation_safe_closed.2.2 _ _ ha (SpineArgument.earlier a hb))
  exact ⟨R, hc, Or.inr ⟨r, h⟩⟩

theorem observation_safe_not_unsafe (t : Template) :
    ObservationSafe t → ¬ Unsafe t := by
  induction t with
  | s => simp [Unsafe]
  | hole i => simp [Unsafe]
  | app l r il ir =>
    intro ht hu
    simp only [Unsafe] at hu
    rcases hu with hh | hl | hr
    · cases l with
      | s => simp [isHole] at hh
      | hole i => exact observation_safe_closed.1 _ ht (BadHead.applied i r)
      | app a b => simp [isHole] at hh
    · exact il (observation_safe_left ht) hl
    · exact ir (observation_safe_closed.2.2 _ _ ht (SpineArgument.last l r)) hr

theorem bad_head_unsafe {t : Template} (h : BadHead t) : Unsafe t := by
  induction h with
  | applied i r => exact Or.inl trivial
  | more r hb ih => exact Or.inr (Or.inl ih)

theorem spine_argument_unsafe_lift {t a u : Template}
    (h : SpineArgument t a) (hs : SymbolicSteps a u) (hu : Unsafe u) :
    ∃ v, SymbolicSteps t v ∧ Unsafe v := by
  induction h with
  | last l r => exact ⟨_, symbolic_steps_right l hs, Or.inr (Or.inr hu)⟩
  | earlier r ha ih =>
    obtain ⟨v, hv, hbad⟩ := ih hs
    exact ⟨_, symbolic_steps_left hv r, Or.inr (Or.inl hbad)⟩

def PermanentlyProtected (t : Template) : Prop :=
  ∀ u, SymbolicSteps t u → ¬ Unsafe u

theorem permanently_protected_observation_closed : ObservationClosed PermanentlyProtected := by
  refine ⟨?_, ?_, ?_⟩
  · intro t ht hb
    exact ht t (SymbolicSteps.refl _) (bad_head_unsafe hb)
  · intro t u ht hs v hv
    exact ht v (SymbolicSteps.next (head_step_symbolic hs) hv)
  · intro t a ht ha u hs hu
    obtain ⟨v, hv, hbad⟩ := spine_argument_unsafe_lift ha hs hu
    exact ht v hv hbad

theorem observation_safe_steps {t u : Template} (hs : SymbolicSteps t u)
    (ht : ObservationSafe t) : ObservationSafe u := by
  induction hs with
  | refl _ => exact ht
  | next hstep hrest ih =>
    exact ih (observation_parallel_closed (symbolic_step_parallel hstep) ht)

/-- Exact observation characterization of arbitrary contextual protection. -/
theorem observation_safe_iff_permanently_protected (t : Template) :
    ObservationSafe t ↔ PermanentlyProtected t := by
  constructor
  · intro ht u hs
    exact observation_safe_not_unsafe u (observation_safe_steps hs ht)
  · intro ht
    exact ⟨PermanentlyProtected, permanently_protected_observation_closed, ht⟩

#print axioms observation_safe_left
#print axioms observation_safe_not_unsafe
#print axioms bad_head_unsafe
#print axioms spine_argument_unsafe_lift
#print axioms permanently_protected_observation_closed
#print axioms observation_safe_steps
#print axioms observation_safe_iff_permanently_protected



/-- Bottom-up evaluation with all inert hole labels interpreted uniformly. -/
def symbolicEval {Q : Type} (s0 h0 : Q) (op : Q → Q → Q) : Template → Q
  | .s => s0
  | .hole _ => h0
  | .app l r => op (symbolicEval s0 h0 op l) (symbolicEval s0 h0 op r)

/-- A certificate need only overapproximate contextual steps and unsafe trees.
    No finiteness, exactness, or realizability hypothesis is needed for soundness. -/
structure SymbolicSafetyCertificate (Q : Type) where
  s0 : Q
  h0 : Q
  op : Q → Q → Q
  rel : Q → Q → Prop
  bad : Q → Prop
  accept : Q → Prop
  root : ∀ x y z, rel (op (op (op s0 x) y) z) (op (op x z) (op y z))
  left : ∀ a b r, rel a b → rel (op a r) (op b r)
  right : ∀ a b l, rel a b → rel (op l a) (op l b)
  applied : ∀ r, bad (op h0 r)
  badLeft : ∀ l r, bad l → bad (op l r)
  badRight : ∀ l r, bad r → bad (op l r)
  closed : ∀ a b, rel a b → accept a → accept b
  disjoint : ∀ a, accept a → ¬ bad a

def SymbolicSafetyCertificate.eval {Q : Type} (c : SymbolicSafetyCertificate Q)
    (t : Template) : Q :=
  symbolicEval c.s0 c.h0 c.op t

theorem certificate_step {Q : Type} (c : SymbolicSafetyCertificate Q)
    {t u : Template} (hs : SymbolicStep t u) : c.rel (c.eval t) (c.eval u) := by
  induction hs with
  | root x y z => exact c.root (c.eval x) (c.eval y) (c.eval z)
  | left r h ih => exact c.left _ _ (c.eval r) ih
  | right l h ih => exact c.right _ _ (c.eval l) ih

theorem certificate_unsafe {Q : Type} (c : SymbolicSafetyCertificate Q)
    (t : Template) : Unsafe t → c.bad (c.eval t) := by
  induction t with
  | s => simp [Unsafe]
  | hole i => simp [Unsafe]
  | app l r il ir =>
    intro hu
    simp only [Unsafe] at hu
    rcases hu with hh | hl | hr
    · cases l with
      | s => simp [isHole] at hh
      | hole i => exact c.applied (c.eval r)
      | app a b => simp [isHole] at hh
    · exact c.badLeft (c.eval l) (c.eval r) (il hl)
    · exact c.badRight (c.eval l) (c.eval r) (ir hr)

theorem certificate_steps {Q : Type} (c : SymbolicSafetyCertificate Q)
    {t u : Template} (hs : SymbolicSteps t u) (ht : c.accept (c.eval t)) :
    c.accept (c.eval u) := by
  induction hs with
  | refl _ => exact ht
  | next hstep hrest ih => exact ih (c.closed _ _ (certificate_step c hstep) ht)

theorem symbolic_certificate_sound {Q : Type} (c : SymbolicSafetyCertificate Q)
    {t : Template} (ht : c.accept (c.eval t)) : PermanentlyProtected t := by
  intro u hs hu
  exact c.disjoint _ (certificate_steps c hs ht) (certificate_unsafe c u hu)

#print axioms certificate_step
#print axioms certificate_unsafe
#print axioms certificate_steps
#print axioms symbolic_certificate_sound


/-- Independently determinized 23-state F3 recurrence certificate (W2-AE). -/
def f3Table : Array (Array (Fin 23)) := #[
  #[2, 4, 6, 3, 8, 9, 8, 8, 8, 8, 8, 12, 8, 14, 17, 8, 20, 8, 3, 20, 20, 8, 17],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[5, 7, 7, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 15, 7, 7, 16, 7, 3, 16, 16, 7, 7],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[7, 7, 7, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 16, 7, 3, 16, 16, 7, 7],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 18, 3, 3, 3, 3, 3, 3, 3, 18],
  #[10, 7, 7, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 16, 7, 3, 16, 16, 7, 7],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[7, 7, 7, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 16, 7, 3, 16, 16, 7, 7],
  #[11, 7, 7, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 16, 7, 3, 16, 16, 7, 7],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 16, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 19, 3, 3, 3, 3, 3, 3, 3, 19],
  #[7, 7, 7, 3, 13, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 16, 7, 3, 16, 16, 7, 7],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 19, 3, 3, 3, 3, 3, 3, 3, 19],
  #[7, 7, 7, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 16, 21, 3, 16, 16, 7, 7],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 16, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[7, 7, 7, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 16, 22, 3, 16, 16, 7, 7],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 19, 3, 3, 3, 3, 3],
  #[19, 19, 19, 3, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 3, 19, 3, 3, 3, 19, 19],
  #[16, 16, 16, 3, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 3, 16, 3, 3, 3, 16, 16],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 19, 3, 3, 3, 3, 3, 3, 3, 19],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 19, 3, 3, 3, 3, 3]
]

def f3Op (x y : Fin 23) : Fin 23 := (f3Table[x.val]!)[y.val]!
def f3PairMask : Array Nat := #[0, 0, 0, 8323464, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 65536, 0, 4194304, 524288, 1048576, 0, 0]
abbrev f3Rel (x y : Fin 23) : Prop := (f3PairMask[x.val]!).testBit y.val = true
abbrev f3Bad (x : Fin 23) : Prop := (8 : Nat).testBit x.val = true
abbrev f3Accept (x : Fin 23) : Prop := (8126455 : Nat).testBit x.val = true

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def f3Certificate : SymbolicSafetyCertificate (Fin 23) where
  s0 := 0
  h0 := 1
  op := f3Op
  rel := f3Rel
  bad := f3Bad
  accept := f3Accept
  root := by decide
  left := by decide
  right := by decide
  applied := by decide
  badLeft := by decide
  badRight := by decide
  closed := by decide
  disjoint := by decide

def f3A : Template := .app (.app .s .s) .s
def f3P : Template := .app (.app .s f3A) .s
def f3D : Template := .app (.app .s f3P) (.app .s (.hole 0))
def f3Seed : Template := .app (.app (.app .s (.app .s .s)) .s) f3D

/-- The explicit twelve-leaf F3 term is permanently protected.
    This does not yet formalize its exclusion from Pre*(G). -/
theorem f3_permanently_protected : PermanentlyProtected f3Seed := by
  apply symbolic_certificate_sound f3Certificate
  change f3Accept (symbolicEval 0 1 f3Op f3Seed)
  decide

#print axioms f3Certificate
#print axioms f3_permanently_protected


/-- The minimized 26-state G table, independently reconstructed from the
    Rust compositional recognizer. The theorem below concerns this literal
    table; correspondence to the high-level recognizer is a separate audit. -/
def gTable : Array (Array (Fin 26)) := #[
  #[2, 4, 6, 3, 4, 7, 11, 16, 16, 16, 16, 21, 16, 4, 16, 16, 16, 16, 4, 16, 16, 21, 16, 16, 16, 4],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[5, 1, 5, 3, 4, 5, 12, 17, 8, 14, 10, 22, 12, 13, 14, 23, 24, 17, 18, 14, 20, 24, 22, 23, 24, 1],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[1, 1, 1, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  #[5, 1, 8, 3, 1, 9, 14, 9, 9, 9, 9, 14, 9, 1, 9, 9, 9, 9, 1, 9, 9, 14, 9, 9, 9, 1],
  #[10, 1, 8, 3, 13, 8, 8, 8, 8, 14, 8, 8, 8, 13, 14, 14, 8, 8, 18, 14, 8, 8, 8, 14, 8, 1],
  #[15, 1, 9, 3, 18, 9, 9, 9, 9, 9, 9, 9, 9, 18, 9, 9, 9, 9, 18, 9, 9, 9, 9, 9, 9, 1],
  #[14, 3, 14, 3, 1, 9, 14, 9, 9, 9, 9, 14, 9, 3, 9, 9, 9, 9, 3, 9, 9, 14, 9, 9, 9, 3],
  #[14, 3, 14, 3, 3, 19, 14, 19, 19, 19, 19, 14, 19, 3, 19, 19, 19, 19, 3, 19, 19, 14, 19, 19, 19, 3],
  #[8, 3, 14, 3, 1, 9, 14, 9, 9, 9, 9, 14, 9, 1, 9, 9, 9, 9, 3, 9, 9, 14, 9, 9, 9, 3],
  #[20, 1, 8, 3, 1, 14, 14, 14, 14, 14, 14, 14, 14, 1, 14, 14, 14, 14, 1, 14, 14, 14, 14, 14, 14, 1],
  #[10, 1, 8, 3, 1, 9, 14, 9, 9, 9, 9, 14, 9, 1, 9, 9, 9, 9, 1, 9, 9, 14, 9, 9, 9, 1],
  #[1, 3, 1, 3, 1, 1, 1, 1, 3, 3, 3, 1, 1, 3, 3, 3, 1, 1, 3, 3, 3, 1, 1, 3, 1, 3],
  #[14, 3, 14, 3, 3, 9, 14, 9, 9, 9, 9, 14, 9, 3, 9, 9, 9, 9, 3, 9, 9, 14, 9, 9, 9, 3],
  #[8, 3, 14, 3, 3, 19, 14, 19, 19, 19, 19, 14, 19, 3, 19, 19, 19, 19, 3, 19, 19, 14, 19, 19, 19, 3],
  #[9, 1, 9, 3, 1, 9, 9, 9, 9, 9, 9, 9, 9, 1, 9, 9, 9, 9, 1, 9, 9, 9, 9, 9, 9, 1],
  #[23, 1, 14, 3, 1, 9, 14, 9, 9, 9, 9, 14, 9, 1, 9, 9, 9, 9, 1, 9, 9, 14, 9, 9, 9, 1],
  #[1, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[19, 25, 19, 3, 25, 19, 19, 19, 19, 19, 19, 19, 19, 25, 19, 19, 19, 19, 25, 19, 19, 19, 19, 19, 19, 25],
  #[14, 3, 14, 3, 1, 9, 14, 9, 9, 9, 9, 14, 9, 1, 9, 9, 9, 9, 3, 9, 9, 14, 9, 9, 9, 3],
  #[14, 1, 14, 3, 1, 14, 14, 14, 14, 14, 14, 14, 14, 1, 14, 14, 14, 14, 1, 14, 14, 14, 14, 14, 14, 1],
  #[20, 1, 8, 3, 1, 9, 14, 9, 9, 9, 9, 14, 9, 1, 9, 9, 9, 9, 1, 9, 9, 14, 9, 9, 9, 1],
  #[8, 3, 14, 3, 3, 9, 14, 9, 9, 9, 9, 14, 9, 3, 9, 9, 9, 9, 3, 9, 9, 14, 9, 9, 9, 3],
  #[14, 1, 14, 3, 1, 9, 14, 9, 9, 9, 9, 14, 9, 1, 9, 9, 9, 9, 1, 9, 9, 14, 9, 9, 9, 1],
  #[25, 25, 25, 3, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25]
]
def gOp (x y : Fin 26) : Fin 26 := (gTable[x.val]!)[y.val]!
abbrev gAccept (x : Fin 26) : Prop := (67108855 : Nat).testBit x.val = true

def exclusionTable : Array (Array (Fin 60)) := #[
  #[2, 4, 6, 3, 9, 12, 17, 9, 22, 9, 9, 23, 25, 29, 30, 30, 25, 34, 25, 25, 9, 30, 25, 30, 42, 25, 25, 25, 9, 29, 30, 30, 25, 25, 34, 25, 25, 30, 25, 30, 30, 29, 25, 25, 25, 30, 29, 30, 29, 30, 51, 54, 9, 57, 9, 29, 57, 57, 9, 54],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[5, 7, 8, 3, 10, 8, 19, 7, 8, 10, 10, 11, 27, 13, 14, 21, 32, 35, 18, 19, 20, 21, 27, 40, 43, 44, 36, 27, 28, 29, 47, 21, 32, 33, 44, 35, 36, 37, 43, 45, 40, 41, 44, 43, 44, 45, 46, 47, 13, 49, 52, 10, 7, 53, 10, 13, 53, 53, 7, 7],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[7, 7, 7, 3, 7, 7, 7, 7, 7, 7, 7, 13, 7, 13, 13, 13, 7, 7, 7, 7, 7, 13, 7, 13, 7, 7, 7, 7, 7, 13, 13, 13, 7, 7, 7, 7, 7, 13, 7, 13, 13, 13, 7, 7, 7, 13, 13, 13, 13, 13, 7, 7, 7, 53, 7, 13, 53, 53, 7, 7],
  #[11, 13, 14, 3, 13, 15, 21, 13, 15, 13, 13, 15, 15, 13, 15, 15, 15, 21, 15, 15, 13, 15, 15, 15, 15, 15, 15, 15, 13, 13, 15, 15, 15, 15, 21, 15, 15, 15, 15, 15, 15, 13, 15, 15, 15, 15, 13, 15, 13, 15, 13, 55, 13, 3, 13, 13, 3, 3, 13, 55],
  #[16, 7, 18, 3, 20, 18, 18, 7, 18, 20, 20, 14, 18, 13, 14, 21, 18, 18, 18, 18, 20, 21, 18, 14, 36, 18, 36, 18, 28, 46, 14, 21, 18, 18, 18, 18, 36, 14, 36, 21, 14, 41, 18, 36, 18, 21, 46, 14, 13, 14, 7, 20, 7, 53, 20, 13, 53, 53, 7, 7],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[11, 13, 14, 3, 13, 15, 21, 13, 15, 13, 13, 15, 15, 13, 15, 15, 15, 21, 15, 15, 13, 15, 15, 15, 15, 15, 15, 15, 13, 13, 15, 15, 15, 15, 21, 15, 15, 15, 15, 15, 15, 13, 15, 15, 15, 15, 13, 15, 13, 15, 13, 13, 13, 3, 13, 13, 3, 3, 13, 13],
  #[7, 7, 7, 3, 7, 7, 7, 7, 7, 7, 7, 13, 7, 13, 13, 13, 7, 7, 7, 7, 7, 13, 7, 13, 7, 7, 7, 7, 7, 13, 13, 13, 7, 7, 7, 7, 7, 13, 7, 13, 13, 13, 7, 7, 7, 13, 13, 13, 13, 13, 7, 7, 7, 53, 7, 13, 53, 53, 7, 7],
  #[13, 13, 13, 3, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 3, 13, 13, 3, 3, 13, 13],
  #[11, 13, 14, 3, 13, 15, 21, 13, 15, 13, 13, 15, 15, 13, 15, 15, 15, 21, 15, 15, 13, 15, 15, 15, 15, 15, 15, 15, 13, 13, 15, 15, 15, 15, 21, 15, 15, 15, 15, 15, 15, 13, 15, 15, 15, 15, 13, 15, 13, 15, 13, 13, 13, 3, 13, 13, 3, 3, 13, 13],
  #[24, 7, 26, 3, 28, 26, 26, 7, 26, 28, 28, 15, 26, 13, 15, 15, 26, 26, 26, 26, 28, 15, 26, 15, 26, 26, 26, 26, 28, 41, 15, 15, 26, 26, 26, 26, 26, 15, 26, 15, 15, 41, 26, 26, 26, 15, 41, 15, 13, 15, 7, 28, 7, 53, 28, 13, 53, 53, 7, 7],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[21, 3, 21, 3, 13, 15, 21, 3, 15, 13, 13, 15, 15, 3, 15, 15, 15, 21, 15, 15, 3, 15, 15, 15, 15, 15, 15, 15, 3, 13, 15, 15, 15, 15, 21, 15, 15, 15, 15, 15, 15, 3, 15, 15, 15, 15, 3, 15, 3, 15, 3, 13, 3, 3, 13, 3, 3, 3, 3, 3],
  #[21, 3, 21, 3, 3, 31, 21, 3, 31, 3, 3, 31, 31, 3, 31, 31, 31, 21, 31, 31, 3, 31, 31, 31, 31, 31, 31, 31, 3, 3, 31, 31, 31, 31, 21, 31, 31, 31, 31, 31, 31, 3, 31, 31, 31, 31, 3, 31, 3, 31, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[14, 3, 21, 3, 13, 15, 21, 3, 15, 13, 13, 15, 15, 3, 15, 15, 15, 21, 15, 15, 13, 15, 15, 15, 15, 15, 15, 15, 3, 13, 15, 15, 15, 15, 21, 15, 15, 15, 15, 15, 15, 3, 15, 15, 15, 15, 13, 15, 3, 15, 53, 13, 3, 3, 13, 3, 3, 3, 3, 3],
  #[33, 7, 18, 3, 7, 36, 36, 7, 36, 7, 7, 21, 36, 13, 21, 21, 36, 36, 36, 36, 7, 21, 36, 21, 36, 36, 36, 36, 7, 13, 21, 21, 36, 36, 36, 36, 36, 21, 36, 21, 21, 13, 36, 36, 36, 21, 13, 21, 13, 21, 7, 7, 7, 53, 7, 13, 53, 53, 7, 7],
  #[21, 3, 21, 3, 13, 15, 21, 3, 15, 13, 13, 15, 15, 3, 15, 15, 15, 21, 15, 15, 3, 15, 15, 15, 15, 15, 15, 15, 3, 13, 15, 15, 15, 15, 21, 15, 15, 15, 15, 15, 15, 3, 15, 15, 15, 15, 3, 15, 3, 15, 3, 13, 3, 3, 13, 3, 3, 3, 3, 3],
  #[37, 13, 14, 3, 13, 15, 21, 13, 15, 13, 13, 15, 15, 13, 15, 15, 15, 21, 15, 15, 13, 15, 15, 15, 15, 15, 15, 15, 13, 13, 15, 15, 15, 15, 21, 15, 15, 15, 15, 15, 15, 13, 15, 15, 15, 15, 13, 15, 13, 15, 13, 13, 13, 3, 13, 13, 3, 3, 13, 13],
  #[13, 3, 13, 3, 13, 13, 13, 3, 13, 13, 13, 13, 13, 3, 3, 3, 3, 13, 3, 13, 3, 3, 13, 13, 3, 13, 3, 13, 3, 13, 13, 3, 3, 3, 13, 13, 3, 3, 3, 3, 13, 3, 13, 3, 13, 3, 3, 13, 3, 3, 3, 13, 3, 3, 13, 3, 3, 3, 3, 3],
  #[21, 3, 21, 3, 3, 15, 21, 3, 15, 3, 3, 15, 15, 3, 15, 15, 15, 21, 15, 15, 3, 15, 15, 15, 15, 15, 15, 15, 3, 3, 15, 15, 15, 15, 21, 15, 15, 15, 15, 15, 15, 3, 15, 15, 15, 15, 3, 15, 3, 15, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[38, 7, 26, 3, 28, 26, 26, 7, 26, 28, 28, 15, 26, 13, 15, 15, 26, 26, 26, 26, 28, 15, 26, 15, 26, 26, 26, 26, 28, 41, 15, 15, 26, 26, 26, 26, 26, 15, 26, 15, 15, 41, 26, 26, 26, 15, 41, 15, 13, 15, 7, 28, 7, 53, 28, 13, 53, 53, 7, 7],
  #[39, 13, 15, 3, 41, 15, 15, 13, 15, 41, 41, 15, 15, 13, 15, 15, 15, 15, 15, 15, 41, 15, 15, 15, 15, 15, 15, 15, 41, 41, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 41, 15, 15, 15, 15, 41, 15, 13, 15, 13, 41, 13, 3, 41, 13, 3, 3, 13, 13],
  #[14, 3, 21, 3, 3, 31, 21, 3, 31, 3, 3, 31, 31, 3, 31, 31, 31, 21, 31, 31, 3, 31, 31, 31, 31, 31, 31, 31, 3, 3, 31, 31, 31, 31, 21, 31, 31, 31, 31, 31, 31, 3, 31, 31, 31, 31, 3, 31, 3, 31, 3, 56, 3, 3, 3, 3, 3, 3, 3, 56],
  #[26, 7, 26, 3, 7, 26, 26, 7, 26, 7, 7, 15, 26, 13, 15, 15, 26, 26, 26, 26, 7, 15, 26, 15, 26, 26, 26, 26, 7, 13, 15, 15, 26, 26, 26, 26, 26, 15, 26, 15, 15, 13, 26, 26, 26, 15, 13, 15, 13, 15, 7, 7, 7, 53, 7, 13, 53, 53, 7, 7],
  #[21, 3, 21, 3, 3, 31, 21, 3, 31, 3, 3, 31, 31, 3, 31, 31, 31, 21, 31, 31, 3, 31, 31, 31, 31, 31, 31, 31, 3, 3, 31, 31, 31, 31, 21, 31, 31, 31, 31, 31, 31, 3, 31, 31, 31, 31, 3, 31, 3, 31, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[45, 13, 21, 3, 13, 15, 21, 13, 15, 13, 13, 15, 15, 13, 15, 15, 15, 21, 15, 15, 13, 15, 15, 15, 15, 15, 15, 15, 13, 13, 15, 15, 15, 15, 21, 15, 15, 15, 15, 15, 15, 13, 15, 15, 15, 15, 13, 15, 13, 15, 13, 13, 13, 3, 13, 13, 3, 3, 13, 13],
  #[13, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[13, 13, 13, 3, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 3, 13, 13, 3, 3, 13, 13],
  #[15, 13, 15, 3, 13, 15, 15, 13, 15, 13, 13, 15, 15, 13, 15, 15, 15, 15, 15, 15, 13, 15, 15, 15, 15, 15, 15, 15, 13, 13, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 13, 15, 15, 15, 15, 13, 15, 13, 15, 13, 13, 13, 3, 13, 13, 3, 3, 13, 13],
  #[31, 48, 31, 3, 48, 31, 31, 48, 31, 48, 48, 31, 31, 48, 31, 31, 31, 31, 31, 31, 48, 31, 31, 31, 31, 31, 31, 31, 48, 48, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 48, 31, 31, 31, 31, 48, 31, 48, 31, 48, 48, 48, 3, 48, 48, 3, 3, 48, 48],
  #[14, 3, 21, 3, 13, 15, 21, 3, 15, 13, 13, 15, 15, 3, 15, 15, 15, 21, 15, 15, 13, 15, 15, 15, 15, 15, 15, 15, 3, 13, 15, 15, 15, 15, 21, 15, 15, 15, 15, 15, 15, 3, 15, 15, 15, 15, 13, 15, 3, 15, 3, 13, 3, 3, 13, 3, 3, 3, 3, 3],
  #[21, 3, 21, 3, 13, 15, 21, 3, 15, 13, 13, 15, 15, 3, 15, 15, 15, 21, 15, 15, 13, 15, 15, 15, 15, 15, 15, 15, 3, 13, 15, 15, 15, 15, 21, 15, 15, 15, 15, 15, 15, 3, 15, 15, 15, 15, 13, 15, 3, 15, 3, 13, 3, 3, 13, 3, 3, 3, 3, 3],
  #[36, 7, 36, 3, 7, 36, 36, 7, 36, 7, 7, 21, 36, 13, 21, 21, 36, 36, 36, 36, 7, 21, 36, 21, 36, 36, 36, 36, 7, 13, 21, 21, 36, 36, 36, 36, 36, 21, 36, 21, 21, 13, 36, 36, 36, 21, 13, 21, 13, 21, 7, 7, 7, 53, 7, 13, 53, 53, 7, 7],
  #[49, 13, 14, 3, 13, 15, 21, 13, 15, 13, 13, 15, 15, 13, 15, 15, 15, 21, 15, 15, 13, 15, 15, 15, 15, 15, 15, 15, 13, 13, 15, 15, 15, 15, 21, 15, 15, 15, 15, 15, 15, 13, 15, 15, 15, 15, 13, 15, 13, 15, 13, 13, 13, 3, 13, 13, 3, 3, 13, 13],
  #[21, 3, 21, 3, 3, 15, 21, 3, 15, 3, 3, 15, 15, 3, 15, 15, 15, 21, 15, 15, 3, 15, 15, 15, 15, 15, 15, 15, 3, 3, 15, 15, 15, 15, 21, 15, 15, 15, 15, 15, 15, 3, 15, 15, 15, 15, 3, 15, 3, 15, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[14, 3, 21, 3, 13, 15, 21, 3, 15, 13, 13, 15, 15, 3, 15, 15, 15, 21, 15, 15, 13, 15, 15, 15, 15, 15, 15, 15, 3, 13, 15, 15, 15, 15, 21, 15, 15, 15, 15, 15, 15, 3, 15, 15, 15, 15, 13, 15, 3, 15, 3, 13, 3, 3, 13, 3, 3, 3, 3, 3],
  #[14, 3, 21, 3, 3, 31, 21, 3, 31, 3, 3, 31, 31, 3, 31, 31, 31, 21, 31, 31, 3, 31, 31, 31, 31, 31, 31, 31, 3, 3, 31, 31, 31, 31, 21, 31, 31, 31, 31, 31, 31, 3, 31, 31, 31, 31, 3, 31, 3, 31, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[14, 3, 21, 3, 3, 31, 21, 3, 31, 3, 3, 31, 31, 3, 31, 31, 31, 21, 31, 31, 3, 31, 31, 31, 31, 31, 31, 31, 3, 3, 31, 31, 31, 31, 21, 31, 31, 31, 31, 31, 31, 3, 31, 31, 31, 31, 3, 31, 3, 31, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[45, 13, 21, 3, 13, 15, 21, 13, 15, 13, 13, 15, 15, 13, 15, 15, 15, 21, 15, 15, 13, 15, 15, 15, 15, 15, 15, 15, 13, 13, 15, 15, 15, 15, 21, 15, 15, 15, 15, 15, 15, 13, 15, 15, 15, 15, 13, 15, 13, 15, 13, 13, 13, 3, 13, 13, 3, 3, 13, 13],
  #[13, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[26, 7, 26, 3, 50, 26, 26, 7, 26, 7, 7, 15, 26, 13, 15, 15, 26, 26, 26, 26, 7, 15, 26, 15, 26, 26, 26, 26, 7, 13, 15, 15, 26, 26, 26, 26, 26, 15, 26, 15, 15, 13, 26, 26, 26, 15, 13, 15, 13, 15, 7, 7, 7, 53, 7, 13, 53, 53, 7, 7],
  #[14, 3, 21, 3, 3, 15, 21, 3, 15, 3, 3, 15, 15, 3, 15, 15, 15, 21, 15, 15, 3, 15, 15, 15, 15, 15, 15, 15, 3, 3, 15, 15, 15, 15, 21, 15, 15, 15, 15, 15, 15, 3, 15, 15, 15, 15, 3, 15, 3, 15, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[21, 13, 21, 3, 13, 15, 21, 13, 15, 13, 13, 15, 15, 13, 15, 15, 15, 21, 15, 15, 13, 15, 15, 15, 15, 15, 15, 15, 13, 13, 15, 15, 15, 15, 21, 15, 15, 15, 15, 15, 15, 13, 15, 15, 15, 15, 13, 15, 13, 15, 13, 13, 13, 3, 13, 13, 3, 3, 13, 13],
  #[14, 3, 21, 3, 3, 15, 21, 3, 15, 3, 3, 15, 15, 3, 15, 15, 15, 21, 15, 15, 3, 15, 15, 15, 15, 15, 15, 15, 3, 3, 15, 15, 15, 15, 21, 15, 15, 15, 15, 15, 15, 3, 15, 15, 15, 15, 3, 15, 3, 15, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[13, 3, 13, 3, 13, 13, 13, 3, 13, 13, 13, 13, 13, 3, 3, 3, 3, 13, 3, 13, 3, 3, 13, 13, 3, 13, 3, 13, 3, 13, 13, 3, 3, 3, 13, 13, 3, 3, 3, 3, 13, 3, 13, 3, 13, 3, 3, 13, 3, 3, 3, 13, 3, 3, 13, 3, 3, 3, 3, 3],
  #[21, 13, 21, 3, 13, 15, 21, 13, 15, 13, 13, 15, 15, 13, 15, 15, 15, 21, 15, 15, 13, 15, 15, 15, 15, 15, 15, 15, 13, 13, 15, 15, 15, 15, 21, 15, 15, 15, 15, 15, 15, 13, 15, 15, 15, 15, 13, 15, 13, 15, 13, 13, 13, 3, 13, 13, 3, 3, 13, 13],
  #[48, 48, 48, 3, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 48, 3, 48, 48, 3, 3, 48, 48],
  #[21, 3, 21, 3, 13, 15, 21, 3, 15, 13, 13, 15, 15, 3, 15, 15, 15, 21, 15, 15, 13, 15, 15, 15, 15, 15, 15, 15, 3, 13, 15, 15, 15, 15, 21, 15, 15, 15, 15, 15, 15, 3, 15, 15, 15, 15, 13, 15, 3, 15, 3, 13, 3, 3, 13, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 56, 3, 3, 3, 3, 3, 3, 3, 56],
  #[7, 7, 7, 3, 7, 7, 7, 7, 7, 7, 7, 13, 7, 13, 13, 13, 7, 7, 7, 7, 7, 13, 7, 13, 7, 7, 7, 7, 7, 13, 13, 13, 7, 7, 7, 7, 7, 13, 7, 13, 13, 13, 7, 7, 7, 13, 13, 13, 13, 13, 7, 7, 7, 53, 58, 13, 53, 53, 7, 7],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 53, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[7, 7, 7, 3, 7, 7, 7, 7, 7, 7, 7, 13, 7, 13, 13, 13, 7, 7, 7, 7, 7, 13, 7, 13, 7, 7, 7, 7, 7, 13, 13, 13, 7, 7, 7, 7, 7, 13, 7, 13, 13, 13, 7, 7, 7, 13, 13, 13, 13, 13, 7, 7, 7, 53, 59, 13, 53, 53, 7, 7],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 56, 3, 3, 3, 3, 3],
  #[56, 56, 56, 3, 56, 56, 56, 56, 56, 56, 56, 3, 56, 3, 3, 3, 56, 56, 56, 56, 56, 3, 56, 3, 56, 56, 56, 56, 56, 3, 3, 3, 56, 56, 56, 56, 56, 3, 56, 3, 3, 3, 56, 56, 56, 3, 3, 3, 3, 3, 56, 56, 56, 3, 56, 3, 3, 3, 56, 56],
  #[53, 53, 53, 3, 53, 53, 53, 53, 53, 53, 53, 3, 53, 3, 3, 3, 53, 53, 53, 53, 53, 3, 53, 3, 53, 53, 53, 53, 53, 3, 3, 3, 53, 53, 53, 53, 53, 3, 53, 3, 3, 3, 53, 53, 53, 3, 3, 3, 3, 3, 53, 53, 53, 3, 53, 3, 3, 3, 53, 53],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 56, 3, 3, 3, 3, 3, 3, 3, 56],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 56, 3, 3, 3, 3, 3]
]
def exclusionOp (x y : Fin 60) : Fin 60 := (exclusionTable[x.val]!)[y.val]!
def exclusionGProjection : Array (Fin 26) := #[0, 1, 2, 3, 4, 5, 6, 1, 5, 4, 4, 5, 7, 1, 8, 9, 10, 11, 8, 12, 13, 14, 7, 7, 15, 16, 9, 17, 18, 4, 16, 19, 10, 20, 21, 22, 14, 10, 15, 15, 17, 18, 16, 23, 24, 23, 13, 24, 25, 20, 1, 4, 1, 3, 4, 1, 3, 3, 1, 1]
def exclusionProject (x : Fin 60) : Fin 26 := exclusionGProjection[x.val]!


/-- The product projection to the already verified F3 recurrence table. -/
def exclusionFProjection : Array (Fin 23) := #[0, 1, 2, 3, 4, 5, 6, 7, 7, 8, 7, 3, 9, 3, 3, 3, 10, 8, 7, 7, 7, 3, 8, 3, 11, 8, 7, 7, 7, 3, 3, 3, 7, 7, 8, 7, 7, 3, 7, 3, 3, 3, 12, 7, 7, 3, 3, 3, 3, 3, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]
def exclusionProjectF (x : Fin 60) : Fin 23 := exclusionFProjection[x.val]!
abbrev f3Core (x : Fin 23) : Prop := (1638400 : Nat).testBit x.val = true

theorem symbolic_eval_hom {Q R : Type} (s h : Q) (op : Q → Q → Q)
    (s' h' : R) (op' : R → R → R) (f : Q → R)
    (hs : f s = s') (hh : f h = h')
    (hop : ∀ x y, f (op x y) = op' (f x) (f y)) (t : Template) :
    f (symbolicEval s h op t) = symbolicEval s' h' op' t := by
  induction t with
  | s => exact hs
  | hole i => exact hh
  | app l r il ir => simp only [symbolicEval, hop, il, ir]

theorem f3_core_closed (x y : Fin 23) :
    f3Rel x y → f3Core x → f3Core y := by
  revert x y
  decide

theorem f3_core_steps {t u : Template} (hs : SymbolicSteps t u)
    (ht : f3Core (symbolicEval 0 1 f3Op t)) :
    f3Core (symbolicEval 0 1 f3Op u) := by
  induction hs with
  | refl _ => exact ht
  | next hstep hrest ih =>
    have hr := certificate_step f3Certificate hstep
    change f3Rel (symbolicEval 0 1 f3Op _) (symbolicEval 0 1 f3Op _) at hr
    exact ih (f3_core_closed _ _ hr ht)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exclusion_project_op (x y : Fin 60) :
    exclusionProject (exclusionOp x y) =
      gOp (exclusionProject x) (exclusionProject y) := by
  revert y
  fin_cases x <;> decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exclusion_project_f_op (x y : Fin 60) :
    exclusionProjectF (exclusionOp x y) =
      f3Op (exclusionProjectF x) (exclusionProjectF y) := by
  revert y
  fin_cases x <;> decide

theorem exclusion_project_eval (t : Template) :
    exclusionProject (symbolicEval 0 1 exclusionOp t) =
      symbolicEval 0 1 gOp t := by
  exact symbolic_eval_hom 0 1 exclusionOp 0 1 gOp exclusionProject
    (by decide) (by decide) exclusion_project_op t

theorem exclusion_project_f_eval (t : Template) :
    exclusionProjectF (symbolicEval 0 1 exclusionOp t) =
      symbolicEval 0 1 f3Op t := by
  exact symbolic_eval_hom 0 1 exclusionOp 0 1 f3Op exclusionProjectF
    (by decide) (by decide) exclusion_project_f_op t

theorem exclusion_disjoint (x : Fin 60) :
    f3Core (exclusionProjectF x) → ¬ gAccept (exclusionProject x) := by
  revert x
  decide

/-- F3 cannot reach the language of the literal minimized G table.
    The three-state F3 core is closed by the already checked relation;
    the synchronous product is used only for homomorphism checks. -/
theorem f3_no_g_table_descendant {u : Template} (hs : SymbolicSteps f3Seed u) :
    ¬ gAccept (symbolicEval 0 1 gOp u) := by
  have hseed : f3Core (symbolicEval 0 1 f3Op f3Seed) := by decide
  have hu := f3_core_steps hs hseed
  rw [← exclusion_project_f_eval u] at hu
  rw [← exclusion_project_eval u]
  exact exclusion_disjoint _ hu

#print axioms symbolic_eval_hom
#print axioms f3_core_closed
#print axioms f3_core_steps
#print axioms exclusion_project_op
#print axioms exclusion_project_f_op
#print axioms exclusion_project_eval
#print axioms exclusion_project_f_eval
#print axioms exclusion_disjoint
#print axioms f3_no_g_table_descendant


/- W2-AT: compositional G correspondence. The fixed normalization table
   and reconstructed head kernel are the same finite inputs as Rust.
   The head-kernel construction itself is a separate provenance obligation.
   No native_decide or unproved assumptions are used. -/
def gNormTable : Array (Array Nat) := #[
  #[ 1, 2, 3, 4, 5, 6, 6, 8, 5, 10, 5, 12, 5, 4, 5, 10, 5, 5, 5, 20, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 21, 6, 6, 6, 21, 6 ],
  #[ 7, 9, 11, 13, 14, 5, 6, 15, 16, 15, 17, 11, 18, 13, 14, 15, 16, 17, 18, 19, 21, 21, 23, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37 ],
  #[ 19, 22, 24, 25, 25, 25, 25, 26, 25, 26, 25, 25, 25, 25, 25, 26, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 25, 29, 30, 31, 31, 31, 29, 29, 31, 31 ],
  #[ 27, 28, 29, 29, 30, 30, 30, 29, 30, 29, 30, 29, 30, 29, 30, 29, 30, 30, 30, 29, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 29, 30, 30, 30, 29, 30 ],
  #[ 31, 31, 29, 29, 30, 30, 30, 29, 30, 29, 30, 29, 30, 29, 30, 29, 30, 30, 30, 29, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 29, 30, 30, 30, 29, 30 ],
  #[ 29, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30 ],
  #[ 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30 ],
  #[ 9, 24, 29, 30, 30, 30, 30, 29, 30, 29, 30, 30, 30, 30, 30, 29, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30 ],
  #[ 32, 33, 29, 29, 29, 29, 29, 34, 29, 34, 29, 29, 29, 29, 29, 34, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 30, 29, 29, 29, 29, 29, 29, 29 ],
  #[ 15, 26, 29, 29, 30, 30, 30, 34, 30, 35, 30, 29, 30, 29, 30, 35, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30 ],
  #[ 36, 37, 29, 29, 29, 29, 29, 35, 29, 35, 29, 29, 29, 29, 29, 35, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 30, 29, 29, 29, 29, 29, 29, 29 ],
  #[ 19, 25, 30, 30, 30, 30, 30, 29, 30, 29, 30, 30, 30, 30, 30, 29, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30 ],
  #[ 37, 31, 29, 29, 30, 30, 30, 29, 30, 29, 30, 29, 30, 29, 30, 29, 30, 30, 30, 29, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 29, 30, 30, 30, 29, 30 ],
  #[ 27, 25, 30, 30, 30, 30, 30, 29, 30, 29, 30, 30, 30, 30, 30, 29, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30 ],
  #[ 31, 31, 30, 30, 30, 30, 30, 29, 30, 29, 30, 30, 30, 30, 30, 29, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30 ],
  #[ 15, 25, 30, 30, 30, 30, 30, 29, 30, 29, 30, 30, 30, 30, 30, 29, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30 ],
  #[ 32, 31, 30, 30, 30, 30, 30, 29, 30, 29, 30, 30, 30, 30, 30, 29, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30 ],
  #[ 36, 31, 30, 30, 30, 30, 30, 29, 30, 29, 30, 30, 30, 30, 30, 29, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30 ],
  #[ 37, 31, 30, 30, 30, 30, 30, 29, 30, 29, 30, 30, 30, 30, 30, 29, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30 ],
  #[ 24, 29, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 38, 38, 38, 38, 38, 38, 38, 38, 38 ],
  #[ 29, 29, 29, 29, 30, 30, 30, 29, 30, 29, 30, 29, 30, 29, 30, 29, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30 ],
  #[ 29, 29, 30, 30, 30, 30, 30, 29, 30, 29, 30, 30, 30, 30, 30, 29, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30 ],
  #[ 29, 35, 30, 30, 30, 30, 30, 29, 30, 29, 30, 30, 30, 30, 30, 29, 30, 30, 30, 30, 30, 30, 38, 38, 38, 38, 38, 30, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38 ],
  #[ 29, 29, 30, 30, 30, 30, 30, 29, 30, 29, 30, 30, 30, 30, 30, 29, 30, 30, 30, 30, 30, 30, 38, 38, 38, 38, 38, 30, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38 ],
  #[ 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 38, 38, 38, 38, 38, 30, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38 ],
  #[ 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 38, 30, 30, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38 ],
  #[ 29, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 38, 30, 30, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38 ],
  #[ 29, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 38, 38, 38, 38, 38, 38, 38, 38, 38 ],
  #[ 30, 29, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 38, 30, 30, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38 ],
  #[ 30, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38 ],
  #[ 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38 ],
  #[ 30, 30, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38 ],
  #[ 26, 30, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38 ],
  #[ 34, 30, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38 ],
  #[ 35, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38 ],
  #[ 29, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38 ],
  #[ 25, 30, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38 ],
  #[ 29, 30, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38 ]
]
def gHeadFullTable : Array (Array (Fin 37)) := #[
  #[ 1, 1, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4 ],
  #[ 2, 2, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5 ],
  #[ 3, 3, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6 ],
  #[ 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7 ],
  #[ 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9 ],
  #[ 10, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11 ],
  #[ 12, 12, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13 ],
  #[ 3, 3, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14 ],
  #[ 15, 15, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16 ],
  #[ 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18 ],
  #[ 10, 10, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19, 19 ],
  #[ 20, 20, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21 ],
  #[ 12, 12, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6 ],
  #[ 22, 22, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13 ],
  #[ 23, 23, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14 ],
  #[ 15, 15, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24 ],
  #[ 25, 25, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26 ],
  #[ 17, 17, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27 ],
  #[ 28, 28, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18 ],
  #[ 10, 10, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29 ],
  #[ 20, 20, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11 ],
  #[ 30, 30, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21 ],
  #[ 22, 22, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13 ],
  #[ 23, 23, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14 ],
  #[ 15, 15, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31 ],
  #[ 25, 25, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16 ],
  #[ 32, 32, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26 ],
  #[ 17, 17, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33 ],
  #[ 28, 28, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18 ],
  #[ 34, 34, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29 ],
  #[ 30, 30, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21, 21 ],
  #[ 35, 35, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31 ],
  #[ 32, 32, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26 ],
  #[ 36, 36, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33 ],
  #[ 34, 34, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29, 29 ],
  #[ 35, 35, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31, 31 ],
  #[ 36, 36, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33, 33 ]
]
def gHeadFullAcceptTable : Array Bool := #[ false, false, false, false, false, false, false, false, false, false, false, false, false, true, true, false, true, false, true, false, false, true, true, true, false, true, true, false, true, true, true, true, true, true, true, true, true ]
def gHeadSmallTable : Array (Array (Fin 6)) := #[
  #[ 1, 1, 3, 3, 3, 3 ],
  #[ 2, 2, 2, 2, 2, 2 ],
  #[ 2, 2, 4, 4, 4, 4 ],
  #[ 4, 4, 4, 4, 4, 4 ],
  #[ 2, 2, 5, 5, 5, 5 ],
  #[ 5, 5, 5, 5, 5, 5 ]
]
def gHeadSmallAcceptTable : Array Bool := #[ false, false, false, false, false, true ]
def gHeadProjectionTable : Array (Fin 6) := #[ 0, 1, 2, 2, 3, 2, 4, 4, 4, 4, 2, 4, 2, 5, 5, 2, 5, 2, 5, 4, 2, 5, 5, 5, 4, 5, 5, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5 ]
def gHeadFullOp (x y : Fin 37) : Fin 37 := (gHeadFullTable[x.val]!)[y.val]!
def gHeadFullAccept (x : Fin 37) : Bool := gHeadFullAcceptTable[x.val]!
def gHeadSmallOp (x y : Fin 6) : Fin 6 := (gHeadSmallTable[x.val]!)[y.val]!
def gHeadSmallAccept (x : Fin 6) : Bool := gHeadSmallAcceptTable[x.val]!
def gHeadProjection (x : Fin 37) : Fin 6 := gHeadProjectionTable[x.val]!

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem gHeadProjection_op (x y : Fin 37) :
    gHeadProjection (gHeadFullOp x y) =
      gHeadSmallOp (gHeadProjection x) (gHeadProjection y) := by
  revert y
  fin_cases x <;> decide

theorem gHeadProjection_accept (x : Fin 37) :
    gHeadFullAccept x = gHeadSmallAccept (gHeadProjection x) := by
  revert x
  decide

structure GSummary (H : Type) where
  pure : Bool
  mask : Nat
  head : H
  deriving Inhabited, DecidableEq

def gMaskIndices (m : Nat) : List Nat :=
  (List.range 38).filter (fun i => m.testBit i)

def gRawMaskJoin (xs ys : List Nat) : Nat :=
  xs.foldl (fun acc x => ys.foldl (fun acc' y =>
    let q := (gNormTable[x]!)[y]!
    if q < 38 then acc' ||| (2 ^ q) else acc') acc) 0

def gCombineWith {H : Type} (op : H → H → H) (accept : H → Bool)
    (raw : Nat) (l r : GSummary H) : GSummary H :=
  let p := l.pure && r.pure
  let m := if p || (raw != 0) || ((l.mask != 0) && (r.mask != 0) && accept l.head)
    then raw ||| 1073741824 else raw
  ⟨p, m, op l.head r.head⟩

def gFullCombine (l r : GSummary (Fin 37)) : GSummary (Fin 37) :=
  gCombineWith gHeadFullOp gHeadFullAccept
    (gRawMaskJoin (gMaskIndices l.mask) (gMaskIndices r.mask)) l r

def gSmallCombine (l r : GSummary (Fin 6)) : GSummary (Fin 6) :=
  gCombineWith gHeadSmallOp gHeadSmallAccept
    (gRawMaskJoin (gMaskIndices l.mask) (gMaskIndices r.mask)) l r

def gMapHead (x : GSummary (Fin 37)) : GSummary (Fin 6) :=
  ⟨x.pure, x.mask, gHeadProjection x.head⟩

theorem gMapHead_op (l r : GSummary (Fin 37)) :
    gMapHead (gFullCombine l r) = gSmallCombine (gMapHead l) (gMapHead r) := by
  simp [gMapHead, gFullCombine, gSmallCombine, gCombineWith,
    gHeadProjection_op, gHeadProjection_accept]

def gFullS : GSummary (Fin 37) := ⟨true, 1073741825, 0⟩
def gFullHole : GSummary (Fin 37) := ⟨false, 1073741824, 0⟩
def gSmallS : GSummary (Fin 6) := ⟨true, 1073741825, 0⟩
def gSmallHole : GSummary (Fin 6) := ⟨false, 1073741824, 0⟩

theorem gFullEval_project (t : Template) :
    gMapHead (symbolicEval gFullS gFullHole gFullCombine t) =
      symbolicEval gSmallS gSmallHole gSmallCombine t := by
  exact symbolic_eval_hom gFullS gFullHole gFullCombine
    gSmallS gSmallHole gSmallCombine gMapHead (by decide) (by decide) gMapHead_op t

/-- Factor the expensive normalization-mask join from the summary audit. -/
def gMaskTable : Array Nat := #[ 1073741825, 1073741824, 1073741890, 0, 1073741888, 1073741952, 1073741892, 1073742400, 1073742336, 1073742144, 1090519040, 1073774592, 1610612736, 1074266112, 1073741896, 1111490560, 1073743936, 1107296256, 1140850688, 1124073472, 1073742912, 1073774656, 18253611008, 1174405120, 35433480192, 5368709120, 1073741920, 10200547328, 1073807424, 18790481920, 1074790464, 1207959552, 1073741904, 1342177280, 1073750080, 1115684864, 1073745984, 69793218560, 139049566208, 1073872960, 35970351104, 1075839040, 3221225472, 3758096384, 1073758272, 138512695296, 1074004032 ]
def gMask (i : Fin 47) : Nat := gMaskTable[i.val]!
def gRawJoinTable : Array (Array Nat) := #[
  #[ 66, 64, 68, 0, 64, 320, 72, 1088, 1088, 96, 64, 1088, 64, 1048640, 80, 64, 4160, 64, 64, 64, 96, 1088, 64, 64, 64, 2097216, 64, 64, 96, 64, 64, 64, 96, 64, 80, 64, 96, 2097216, 64, 96, 64, 64, 64, 64, 96, 64, 96 ],
  #[ 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 ],
  #[ 1073741952, 1073741824, 1073742400, 0, 1073741888, 1073774592, 1073743936, 1073774656, 1073774592, 1073807424, 1090519040, 1073774592, 1610612736, 1074266112, 1073750080, 1115684864, 1073743936, 1107296256, 1140850688, 1124073472, 1073872960, 1073774656, 18253611008, 1174405120, 35433480192, 5368709120, 1073741920, 10200547328, 1073807424, 18790481920, 1075839040, 1207959552, 1073758272, 1342177280, 1073750080, 1115684864, 1074004032, 69793218560, 139049566208, 1073872960, 35970351104, 1075839040, 3221225472, 3758096384, 1073758272, 138512695296, 1074004032 ],
  #[ 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 ],
  #[ 1073741824, 1073741824, 1073741824, 0, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824 ],
  #[ 1073742336, 1073741824, 1090519040, 0, 1073741824, 1610612736, 1610612736, 1610612736, 1610612736, 1073741824, 1073741824, 1610612736, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1610612736, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824 ],
  #[ 1074266112, 1073741824, 1111490560, 0, 1107296256, 1140850688, 1124073472, 1174405120, 1140850688, 1107296256, 1107296256, 1140850688, 1610612736, 1107296256, 1107296256, 1107296256, 1107296256, 1107296256, 1107296256, 1107296256, 1107296256, 1174405120, 1610612736, 1107296256, 1610612736, 3221225472, 1107296256, 3758096384, 1107296256, 1610612736, 1107296256, 1107296256, 1107296256, 1107296256, 1107296256, 1107296256, 1107296256, 3221225472, 3758096384, 1107296256, 1610612736, 1107296256, 3221225472, 3758096384, 1107296256, 3221225472, 1107296256 ],
  #[ 1073774592, 1073741824, 1140850688, 0, 1073741824, 18253611008, 1610612736, 35433480192, 35433480192, 1073741824, 1073741824, 35433480192, 1073741824, 1073741824, 1610612736, 1073741824, 1610612736, 1073741824, 1073741824, 1073741824, 1073741824, 35433480192, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1610612736, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824 ],
  #[ 1073774592, 1073741824, 1140850688, 0, 1073741824, 18253611008, 1610612736, 35433480192, 35433480192, 1073741824, 1073741824, 35433480192, 1073741824, 1073741824, 1610612736, 1073741824, 1610612736, 1073741824, 1073741824, 1073741824, 1073741824, 35433480192, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1610612736, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824 ],
  #[ 5368709120, 1073741824, 10200547328, 0, 1610612736, 18253611008, 1610612736, 18790481920, 18253611008, 1610612736, 1610612736, 18253611008, 1610612736, 1610612736, 1610612736, 1610612736, 1610612736, 1610612736, 1610612736, 1610612736, 1610612736, 18790481920, 1610612736, 1610612736, 1610612736, 1610612736, 1610612736, 1610612736, 1610612736, 1610612736, 1610612736, 1610612736, 1610612736, 1610612736, 1610612736, 1610612736, 1610612736, 1610612736, 1610612736, 1610612736, 1610612736, 1610612736, 1610612736, 1610612736, 1610612736, 1610612736, 1610612736 ],
  #[ 1073741824, 0, 1073741824, 0, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 0, 1073741824, 0, 1073741824, 1073741824, 0, 1073741824, 0, 0, 0, 1073741824, 1073741824, 0, 0, 0, 0, 1073741824, 0, 1073741824, 0, 1073741824, 1073741824, 1073741824, 0, 1073741824, 0, 1073741824, 0, 0, 1073741824, 0, 1073741824, 0, 0, 1073741824, 0, 1073741824 ],
  #[ 1073774592, 1073741824, 1107296256, 0, 1073741824, 1610612736, 1073741824, 1610612736, 1610612736, 1073741824, 1073741824, 1610612736, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1610612736, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824 ],
  #[ 1073741824, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 ],
  #[ 16777216, 0, 1610612736, 0, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 0, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 0, 1073741824, 0, 0, 1073741824, 0, 1073741824, 0, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 0, 0, 1073741824, 0, 1073741824, 0, 0, 1073741824, 0, 1073741824 ],
  #[ 1207959552, 1073741824, 1342177280, 0, 1073741824, 1610612736, 1610612736, 1610612736, 1610612736, 1073741824, 1073741824, 1610612736, 1073741824, 1610612736, 1610612736, 1073741824, 1610612736, 1073741824, 1073741824, 1073741824, 1073741824, 1610612736, 1073741824, 1073741824, 1073741824, 1610612736, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1610612736, 1073741824, 1073741824, 1610612736, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824 ],
  #[ 1610612736, 0, 35433480192, 0, 1073741824, 1610612736, 1073741824, 1610612736, 1610612736, 1073741824, 0, 1610612736, 0, 1073741824, 1073741824, 0, 1073741824, 0, 0, 0, 1073741824, 1610612736, 0, 0, 0, 0, 1073741824, 0, 1073741824, 0, 1073741824, 1073741824, 1073741824, 0, 1073741824, 0, 1073741824, 0, 0, 1073741824, 0, 1073741824, 0, 0, 1073741824, 0, 1073741824 ],
  #[ 1074266112, 1073741824, 1107296256, 0, 1073741824, 1610612736, 1073741824, 1610612736, 1610612736, 1073741824, 1073741824, 1610612736, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1610612736, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824 ],
  #[ 1073741824, 0, 1073741824, 0, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 0, 1073741824, 0, 0, 1073741824, 0, 1073741824, 0, 0, 0, 1073741824, 1073741824, 0, 0, 0, 0, 1073741824, 0, 1073741824, 0, 1073741824, 0, 1073741824, 0, 1073741824, 0, 1073741824, 0, 0, 1073741824, 0, 1073741824, 0, 0, 1073741824, 0, 1073741824 ],
  #[ 536870912, 0, 1073741824, 0, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 0, 1073741824, 0, 0, 1073741824, 0, 1073741824, 0, 0, 0, 1073741824, 1073741824, 0, 0, 0, 0, 1073741824, 0, 1073741824, 0, 1073741824, 0, 1073741824, 0, 1073741824, 0, 1073741824, 0, 0, 1073741824, 0, 1073741824, 0, 0, 1073741824, 0, 1073741824 ],
  #[ 1073741824, 0, 1073741824, 0, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 0, 1073741824, 0, 1073741824, 1073741824, 0, 1073741824, 0, 0, 0, 1073741824, 1073741824, 0, 0, 0, 0, 1073741824, 0, 1073741824, 0, 1073741824, 1073741824, 1073741824, 0, 1073741824, 0, 1073741824, 0, 0, 1073741824, 0, 1073741824, 0, 0, 1073741824, 0, 1073741824 ],
  #[ 69793218560, 1073741824, 139049566208, 0, 1610612736, 35433480192, 1610612736, 35970351104, 35433480192, 1610612736, 1610612736, 35433480192, 1610612736, 1610612736, 1610612736, 1610612736, 1610612736, 1610612736, 1610612736, 1610612736, 1610612736, 35970351104, 1610612736, 1610612736, 1610612736, 1610612736, 1610612736, 1610612736, 1610612736, 1610612736, 1610612736, 1610612736, 1610612736, 1610612736, 1610612736, 1610612736, 1610612736, 1610612736, 1610612736, 1610612736, 1610612736, 1610612736, 1610612736, 1610612736, 1610612736, 1610612736, 1610612736 ],
  #[ 1073774592, 1073741824, 1107296256, 0, 1073741824, 1610612736, 1073741824, 1610612736, 1610612736, 1073741824, 1073741824, 1610612736, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1610612736, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824 ],
  #[ 34359738368, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 ],
  #[ 1610612736, 0, 1073741824, 0, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 0, 1073741824, 0, 0, 1073741824, 0, 1073741824, 0, 0, 0, 1073741824, 1073741824, 0, 0, 0, 0, 1073741824, 0, 1073741824, 0, 1073741824, 0, 1073741824, 0, 1073741824, 0, 1073741824, 0, 0, 1073741824, 0, 1073741824, 0, 0, 1073741824, 0, 1073741824 ],
  #[ 536870912, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 ],
  #[ 67108864, 0, 1073741824, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 ],
  #[ 1610612736, 1073741824, 1073741824, 0, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824 ],
  #[ 18253611008, 0, 1073741824, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 ],
  #[ 5368709120, 1073741824, 3221225472, 0, 1073741824, 1610612736, 1073741824, 1610612736, 1610612736, 1073741824, 1073741824, 1610612736, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1610612736, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824 ],
  #[ 35433480192, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 ],
  #[ 1610612736, 1073741824, 1610612736, 0, 1073741824, 1610612736, 1610612736, 1610612736, 1610612736, 1073741824, 1073741824, 1610612736, 1073741824, 1073741824, 1610612736, 1073741824, 1610612736, 1073741824, 1073741824, 1073741824, 1073741824, 1610612736, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1610612736, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824 ],
  #[ 536870912, 0, 1073741824, 0, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 0, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 0, 1073741824, 0, 0, 1073741824, 0, 1073741824, 0, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 0, 0, 1073741824, 0, 1073741824, 0, 0, 1073741824, 0, 1073741824 ],
  #[ 3221225472, 1073741824, 3221225472, 0, 1073741824, 1610612736, 1610612736, 1610612736, 1610612736, 1073741824, 1073741824, 1610612736, 1073741824, 1610612736, 1610612736, 1073741824, 1610612736, 1073741824, 1073741824, 1073741824, 1073741824, 1610612736, 1073741824, 1073741824, 1073741824, 1610612736, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1610612736, 1073741824, 1073741824, 1610612736, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824 ],
  #[ 1073741824, 0, 1610612736, 0, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 0, 1073741824, 0, 0, 1073741824, 0, 1073741824, 0, 0, 0, 1073741824, 1073741824, 0, 0, 0, 0, 1073741824, 0, 1073741824, 0, 1073741824, 0, 1073741824, 0, 1073741824, 0, 1073741824, 0, 0, 1073741824, 0, 1073741824, 0, 0, 1073741824, 0, 1073741824 ],
  #[ 1207959552, 1073741824, 1107296256, 0, 1073741824, 1610612736, 1073741824, 1610612736, 1610612736, 1073741824, 1073741824, 1610612736, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1610612736, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824 ],
  #[ 1610612736, 0, 1610612736, 0, 1073741824, 1610612736, 1073741824, 1610612736, 1610612736, 1073741824, 0, 1610612736, 0, 1073741824, 1073741824, 0, 1073741824, 0, 0, 0, 1073741824, 1610612736, 0, 0, 0, 0, 1073741824, 0, 1073741824, 0, 1073741824, 1073741824, 1073741824, 0, 1073741824, 0, 1073741824, 0, 0, 1073741824, 0, 1073741824, 0, 0, 1073741824, 0, 1073741824 ],
  #[ 138512695296, 1073741824, 3221225472, 0, 1073741824, 1610612736, 1610612736, 1610612736, 1610612736, 1073741824, 1073741824, 1610612736, 1073741824, 1610612736, 1610612736, 1073741824, 1610612736, 1073741824, 1073741824, 1073741824, 1073741824, 1610612736, 1073741824, 1073741824, 1073741824, 1610612736, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1610612736, 1073741824, 1073741824, 1610612736, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824 ],
  #[ 33554432, 0, 1073741824, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 ],
  #[ 1610612736, 0, 1073741824, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 ],
  #[ 69793218560, 1073741824, 3221225472, 0, 1073741824, 1610612736, 1073741824, 1610612736, 1610612736, 1073741824, 1073741824, 1610612736, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1610612736, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824 ],
  #[ 1610612736, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 ],
  #[ 1610612736, 1073741824, 1610612736, 0, 1073741824, 1610612736, 1073741824, 1610612736, 1610612736, 1073741824, 1073741824, 1610612736, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1610612736, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824 ],
  #[ 1073741824, 0, 1073741824, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 ],
  #[ 1073741824, 0, 1073741824, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 ],
  #[ 3221225472, 1073741824, 3221225472, 0, 1073741824, 1610612736, 1073741824, 1610612736, 1610612736, 1073741824, 1073741824, 1610612736, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1610612736, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824 ],
  #[ 536870912, 0, 1073741824, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0 ],
  #[ 138512695296, 1073741824, 3221225472, 0, 1073741824, 1610612736, 1073741824, 1610612736, 1610612736, 1073741824, 1073741824, 1610612736, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1610612736, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824, 1073741824 ]
]
def gFastJoin (i j : Fin 47) : Nat := (gRawJoinTable[i.val]!)[j.val]!

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem gFastJoin_correct (x y : Fin 47) :
    gFastJoin x y = gRawMaskJoin (gMaskIndices (gMask x)) (gMaskIndices (gMask y)) := by
  revert y
  fin_cases x <;> decide

def gSummaryData : Array (Bool × Fin 47 × Fin 6) := #[ (true, 0, 0), (false, 1, 0), (true, 2, 1), (false, 3, 1), (false, 4, 1), (true, 5, 2), (true, 6, 1), (false, 1, 2), (true, 7, 2), (false, 3, 2), (false, 4, 2), (true, 8, 2), (true, 9, 3), (false, 3, 3), (true, 10, 2), (true, 11, 2), (true, 12, 4), (true, 13, 2), (true, 14, 1), (true, 15, 2), (true, 16, 2), (false, 17, 2), (true, 18, 2), (true, 12, 2), (true, 19, 2), (false, 4, 3), (false, 3, 4), (false, 1, 4), (true, 20, 3), (true, 21, 2), (true, 22, 4), (true, 23, 2), (true, 24, 4), (true, 25, 4), (true, 26, 3), (true, 27, 4), (true, 28, 2), (false, 12, 4), (true, 1, 4), (true, 17, 2), (true, 29, 4), (true, 1, 2), (true, 4, 3), (true, 1, 5), (false, 3, 5), (true, 30, 3), (true, 31, 2), (true, 32, 1), (true, 33, 2), (true, 34, 2), (true, 24, 2), (true, 35, 2), (true, 36, 3), (true, 37, 4), (true, 38, 4), (true, 39, 2), (true, 40, 4), (true, 22, 2), (true, 41, 3), (true, 25, 2), (true, 42, 2), (true, 26, 2), (true, 27, 2), (true, 43, 2), (false, 12, 2), (true, 29, 2), (true, 4, 2), (false, 1, 5), (true, 41, 2), (true, 26, 1), (true, 44, 2), (true, 32, 3), (true, 45, 4), (true, 42, 4), (true, 46, 2), (true, 37, 2), (true, 38, 2), (true, 40, 2), (true, 4, 1), (true, 45, 2) ]
def gSummaryMaskId (x : Fin 80) : Fin 47 := gSummaryData[x.val]!.2.1
def gSummaryValue (x : Fin 80) : GSummary (Fin 6) :=
  let v := gSummaryData[x.val]!
  ⟨v.1, gMask v.2.1, v.2.2⟩
def gSummaryTable : Array (Array (Fin 80)) := #[
  #[ 2, 4, 6, 3, 4, 12, 18, 25, 28, 13, 25, 28, 34, 13, 42, 28, 42, 45, 47, 42, 52, 25, 42, 42, 42, 25, 13, 25, 34, 28, 42, 42, 42, 58, 42, 42, 34, 25, 42, 42, 42, 42, 42, 42, 13, 42, 42, 69, 42, 71, 42, 42, 34, 58, 42, 34, 42, 42, 42, 58, 42, 42, 42, 42, 25, 42, 42, 25, 42, 78, 34, 34, 42, 42, 34, 58, 42, 42, 78, 42 ],
  #[ 3, 3, 3, 3, 3, 13, 3, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 3, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 3, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 3, 13, 13, 13, 13, 13, 13, 13, 13, 3, 13 ],
  #[ 5, 7, 8, 9, 10, 15, 20, 7, 29, 9, 10, 15, 36, 9, 14, 15, 23, 17, 49, 51, 20, 21, 22, 23, 24, 10, 9, 7, 55, 29, 57, 31, 50, 59, 61, 62, 36, 64, 41, 39, 65, 41, 66, 41, 9, 68, 46, 70, 48, 49, 50, 51, 74, 75, 76, 55, 77, 57, 68, 59, 60, 61, 62, 63, 64, 65, 66, 7, 68, 61, 70, 70, 79, 60, 74, 75, 76, 77, 66, 79 ],
  #[ 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9 ],
  #[ 7, 7, 7, 9, 7, 7, 7, 7, 7, 9, 7, 7, 7, 9, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 9, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 9, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7 ],
  #[ 11, 7, 14, 9, 7, 16, 23, 27, 16, 26, 27, 16, 38, 26, 38, 16, 38, 38, 41, 38, 38, 27, 38, 38, 38, 27, 26, 27, 38, 16, 38, 38, 38, 38, 38, 38, 38, 27, 38, 38, 38, 38, 38, 38, 26, 38, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 27, 38, 38, 27, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 41, 38 ],
  #[ 17, 7, 19, 9, 21, 22, 24, 7, 31, 9, 21, 22, 39, 9, 39, 22, 23, 39, 39, 39, 39, 21, 39, 23, 39, 21, 9, 7, 39, 31, 23, 39, 23, 60, 39, 63, 39, 64, 41, 39, 23, 41, 39, 41, 9, 39, 39, 39, 39, 39, 23, 39, 39, 60, 63, 39, 23, 23, 39, 60, 60, 39, 63, 63, 64, 23, 39, 7, 39, 39, 39, 39, 60, 60, 39, 60, 63, 23, 39, 60 ],
  #[ 9, 9, 9, 9, 9, 26, 9, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 9, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 9, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 9, 26, 26, 26, 26, 26, 26, 26, 26, 9, 26 ],
  #[ 15, 7, 22, 9, 7, 30, 23, 27, 32, 26, 27, 32, 38, 26, 38, 32, 38, 38, 23, 38, 16, 27, 38, 38, 38, 27, 26, 27, 38, 32, 38, 38, 38, 38, 38, 38, 38, 27, 38, 38, 38, 38, 38, 38, 26, 38, 38, 41, 38, 16, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 27, 38, 38, 27, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 41, 38 ],
  #[ 9, 9, 9, 9, 9, 26, 9, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 9, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 9, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 9, 26, 26, 26, 26, 26, 26, 26, 26, 9, 26 ],
  #[ 7, 7, 7, 9, 7, 27, 7, 27, 27, 26, 27, 27, 27, 26, 27, 27, 27, 27, 7, 27, 27, 27, 27, 27, 27, 27, 26, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 26, 27, 27, 7, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 7, 27, 27, 27, 27, 27, 27, 27, 27, 7, 27 ],
  #[ 15, 7, 22, 9, 7, 30, 23, 27, 32, 26, 27, 32, 38, 26, 38, 32, 38, 38, 23, 38, 16, 27, 38, 38, 38, 27, 26, 27, 38, 32, 38, 38, 38, 38, 38, 38, 38, 27, 38, 38, 38, 38, 38, 38, 26, 38, 38, 41, 38, 16, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 27, 38, 38, 27, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 41, 38 ],
  #[ 33, 27, 35, 26, 37, 30, 16, 27, 40, 26, 37, 30, 16, 26, 16, 30, 16, 16, 16, 16, 16, 37, 16, 16, 16, 37, 26, 27, 16, 40, 16, 16, 16, 16, 16, 16, 16, 37, 38, 16, 16, 38, 16, 38, 26, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 37, 16, 16, 27, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16 ],
  #[ 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26 ],
  #[ 41, 9, 41, 9, 7, 38, 41, 26, 38, 26, 27, 38, 38, 26, 38, 38, 38, 38, 41, 38, 38, 26, 38, 38, 38, 27, 26, 26, 38, 38, 38, 38, 38, 38, 38, 38, 38, 26, 38, 38, 38, 38, 38, 38, 26, 38, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 26, 38, 38, 26, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 41, 38 ],
  #[ 15, 7, 39, 9, 7, 16, 41, 27, 16, 26, 27, 16, 38, 26, 38, 16, 38, 38, 41, 38, 38, 27, 38, 38, 38, 27, 26, 27, 38, 16, 38, 38, 38, 38, 38, 38, 38, 27, 38, 38, 38, 38, 38, 38, 26, 38, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 27, 38, 38, 27, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 41, 38 ],
  #[ 41, 9, 41, 9, 9, 43, 41, 44, 43, 44, 44, 43, 43, 44, 43, 43, 43, 43, 41, 43, 43, 44, 43, 43, 43, 44, 44, 44, 43, 43, 43, 43, 43, 43, 43, 43, 43, 44, 43, 43, 43, 43, 43, 43, 44, 43, 43, 41, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 44, 43, 43, 44, 43, 41, 43, 43, 43, 43, 43, 43, 43, 43, 41, 43 ],
  #[ 14, 9, 23, 9, 7, 38, 41, 26, 38, 26, 27, 38, 38, 26, 38, 38, 38, 38, 41, 38, 38, 27, 38, 38, 38, 27, 26, 26, 38, 38, 38, 38, 38, 38, 38, 38, 38, 26, 38, 38, 38, 38, 38, 38, 26, 38, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 26, 38, 38, 26, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 41, 38 ],
  #[ 46, 7, 48, 9, 7, 23, 23, 7, 23, 9, 7, 23, 41, 9, 41, 23, 41, 23, 23, 41, 23, 7, 41, 41, 41, 7, 9, 7, 41, 23, 41, 41, 41, 23, 41, 41, 41, 7, 41, 41, 41, 41, 41, 41, 9, 41, 41, 41, 41, 23, 41, 41, 41, 23, 41, 41, 41, 41, 41, 23, 41, 41, 41, 41, 7, 41, 41, 7, 41, 41, 41, 41, 41, 41, 41, 23, 41, 41, 41, 41 ],
  #[ 23, 9, 50, 9, 7, 16, 41, 26, 16, 26, 27, 16, 38, 26, 38, 16, 38, 38, 41, 38, 38, 26, 38, 38, 38, 27, 26, 26, 38, 16, 38, 38, 38, 38, 38, 38, 38, 26, 38, 38, 38, 38, 38, 38, 26, 38, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 26, 38, 38, 26, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 41, 38 ],
  #[ 17, 7, 39, 9, 7, 16, 41, 27, 16, 26, 27, 16, 38, 26, 38, 16, 38, 38, 41, 38, 38, 27, 38, 38, 38, 27, 26, 27, 38, 16, 38, 38, 38, 38, 38, 38, 38, 27, 38, 38, 38, 38, 38, 38, 26, 38, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 27, 38, 38, 27, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 41, 38 ],
  #[ 7, 9, 7, 9, 7, 27, 7, 26, 27, 26, 27, 27, 27, 26, 26, 27, 26, 26, 7, 26, 27, 26, 26, 26, 26, 27, 26, 26, 27, 27, 26, 26, 26, 26, 27, 26, 27, 26, 26, 26, 26, 26, 27, 26, 26, 27, 26, 7, 26, 27, 26, 26, 27, 26, 26, 27, 26, 26, 27, 26, 26, 27, 26, 26, 26, 26, 27, 26, 27, 7, 27, 27, 26, 26, 27, 26, 26, 26, 7, 26 ],
  #[ 23, 9, 41, 9, 7, 38, 41, 26, 38, 26, 27, 38, 38, 26, 38, 38, 38, 38, 41, 38, 38, 26, 38, 38, 38, 27, 26, 26, 38, 38, 38, 38, 38, 38, 38, 38, 38, 26, 38, 38, 38, 38, 38, 38, 26, 38, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 26, 38, 38, 26, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 41, 38 ],
  #[ 41, 9, 41, 9, 9, 38, 41, 26, 38, 26, 26, 38, 38, 26, 38, 38, 38, 38, 41, 38, 38, 26, 38, 38, 38, 26, 26, 26, 38, 38, 38, 38, 38, 38, 38, 38, 38, 26, 38, 38, 38, 38, 38, 38, 26, 38, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 26, 38, 38, 26, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 41, 38 ],
  #[ 41, 9, 41, 9, 7, 38, 41, 26, 38, 26, 27, 38, 38, 26, 38, 38, 38, 38, 41, 38, 38, 26, 38, 38, 38, 27, 26, 26, 38, 38, 38, 38, 38, 38, 38, 38, 38, 26, 38, 38, 38, 38, 38, 38, 26, 38, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 26, 38, 38, 26, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 41, 38 ],
  #[ 27, 27, 27, 26, 27, 27, 27, 27, 27, 26, 27, 27, 27, 26, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 26, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 26, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27 ],
  #[ 9, 9, 9, 9, 9, 44, 9, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 9, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 9, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 9, 44, 44, 44, 44, 44, 44, 44, 44, 9, 44 ],
  #[ 9, 9, 9, 9, 9, 44, 9, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 9, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 9, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 9, 44, 44, 44, 44, 44, 44, 44, 44, 9, 44 ],
  #[ 53, 27, 54, 26, 37, 32, 16, 27, 56, 26, 37, 32, 16, 26, 16, 32, 16, 16, 16, 16, 16, 37, 16, 16, 16, 37, 26, 27, 16, 56, 16, 16, 16, 16, 16, 16, 16, 37, 38, 16, 16, 38, 16, 38, 26, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 37, 16, 16, 27, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16 ],
  #[ 15, 7, 39, 9, 7, 16, 41, 27, 16, 26, 27, 16, 38, 26, 38, 16, 38, 38, 41, 38, 38, 27, 38, 38, 38, 27, 26, 27, 38, 16, 38, 38, 38, 38, 38, 38, 38, 27, 38, 38, 38, 38, 38, 38, 26, 38, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 27, 38, 38, 27, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 41, 38 ],
  #[ 50, 9, 41, 9, 9, 43, 41, 44, 43, 44, 44, 43, 43, 44, 43, 43, 43, 43, 41, 43, 43, 44, 43, 43, 43, 44, 44, 44, 43, 43, 43, 43, 43, 43, 43, 43, 43, 44, 43, 43, 43, 43, 43, 43, 44, 43, 43, 41, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 44, 43, 43, 44, 43, 41, 43, 43, 43, 43, 43, 43, 43, 43, 41, 43 ],
  #[ 23, 9, 41, 9, 7, 38, 41, 26, 38, 26, 27, 38, 38, 26, 38, 38, 38, 38, 41, 38, 38, 26, 38, 38, 38, 27, 26, 26, 38, 38, 38, 38, 38, 38, 38, 38, 38, 26, 38, 38, 38, 38, 38, 38, 26, 38, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 26, 38, 38, 26, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 41, 38 ],
  #[ 23, 9, 41, 9, 9, 43, 41, 44, 43, 44, 44, 43, 43, 44, 43, 43, 43, 43, 41, 43, 43, 44, 43, 43, 43, 44, 44, 44, 43, 43, 43, 43, 43, 43, 43, 43, 43, 44, 43, 43, 43, 43, 43, 43, 44, 43, 43, 41, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 44, 43, 43, 44, 43, 41, 43, 43, 43, 43, 43, 43, 43, 43, 41, 43 ],
  #[ 22, 9, 41, 9, 9, 43, 41, 44, 43, 44, 44, 43, 43, 44, 43, 43, 43, 43, 41, 43, 43, 44, 43, 43, 43, 44, 44, 44, 43, 43, 43, 43, 43, 43, 43, 43, 43, 44, 43, 43, 43, 43, 43, 43, 44, 43, 43, 41, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 44, 43, 43, 44, 43, 41, 43, 43, 43, 43, 43, 43, 43, 43, 41, 43 ],
  #[ 16, 27, 38, 26, 27, 38, 38, 27, 38, 26, 27, 38, 38, 26, 38, 38, 38, 38, 38, 38, 38, 27, 38, 38, 38, 27, 26, 27, 38, 38, 38, 38, 38, 38, 38, 38, 38, 27, 38, 38, 38, 38, 38, 38, 26, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 27, 38, 38, 27, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38 ],
  #[ 57, 9, 41, 9, 9, 43, 41, 44, 43, 44, 44, 43, 43, 44, 43, 43, 43, 43, 41, 43, 43, 44, 43, 43, 43, 44, 44, 44, 43, 43, 43, 43, 43, 43, 43, 43, 43, 44, 43, 43, 43, 43, 43, 43, 44, 43, 43, 41, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 44, 43, 43, 44, 43, 41, 43, 43, 43, 43, 43, 43, 43, 43, 41, 43 ],
  #[ 59, 7, 60, 9, 7, 16, 41, 27, 16, 26, 27, 16, 38, 26, 38, 16, 38, 38, 41, 38, 38, 27, 38, 38, 38, 27, 26, 27, 38, 16, 38, 38, 38, 38, 38, 38, 38, 27, 38, 38, 38, 38, 38, 38, 26, 38, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 27, 38, 38, 27, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 41, 38 ],
  #[ 7, 9, 9, 9, 9, 44, 9, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 9, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 9, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 9, 44, 44, 44, 44, 44, 44, 44, 44, 9, 44 ],
  #[ 41, 9, 41, 9, 9, 43, 41, 44, 43, 44, 44, 43, 43, 44, 43, 43, 43, 43, 41, 43, 43, 44, 43, 43, 43, 44, 44, 44, 43, 43, 43, 43, 43, 43, 43, 43, 43, 44, 43, 43, 43, 43, 43, 43, 44, 43, 43, 41, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 44, 43, 43, 44, 43, 41, 43, 43, 43, 43, 43, 43, 43, 43, 41, 43 ],
  #[ 41, 9, 41, 9, 7, 38, 41, 26, 38, 26, 27, 38, 38, 26, 38, 38, 38, 38, 41, 38, 38, 26, 38, 38, 38, 27, 26, 26, 38, 38, 38, 38, 38, 38, 38, 38, 38, 26, 38, 38, 38, 38, 38, 38, 26, 38, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 26, 38, 38, 26, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 41, 38 ],
  #[ 50, 9, 41, 9, 9, 43, 41, 44, 43, 44, 44, 43, 43, 44, 43, 43, 43, 43, 41, 43, 43, 44, 43, 43, 43, 44, 44, 44, 43, 43, 43, 43, 43, 43, 43, 43, 43, 44, 43, 43, 43, 43, 43, 43, 44, 43, 43, 41, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 44, 43, 43, 44, 43, 41, 43, 43, 43, 43, 43, 43, 43, 43, 41, 43 ],
  #[ 41, 9, 41, 9, 9, 38, 41, 26, 38, 26, 26, 38, 38, 26, 38, 38, 38, 38, 41, 38, 38, 26, 38, 38, 38, 26, 26, 26, 38, 38, 38, 38, 38, 38, 38, 38, 38, 26, 38, 38, 38, 38, 38, 38, 26, 38, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 26, 38, 38, 26, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 41, 38 ],
  #[ 38, 27, 38, 26, 27, 38, 38, 27, 38, 26, 27, 38, 38, 26, 38, 38, 38, 38, 38, 38, 38, 27, 38, 38, 38, 27, 26, 27, 38, 38, 38, 38, 38, 38, 38, 38, 38, 27, 38, 38, 38, 38, 38, 38, 26, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 27, 38, 38, 27, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38 ],
  #[ 43, 67, 43, 44, 67, 43, 43, 67, 43, 44, 67, 43, 43, 44, 43, 43, 43, 43, 43, 43, 43, 67, 43, 43, 43, 67, 44, 67, 43, 43, 43, 43, 43, 43, 43, 43, 43, 67, 43, 43, 43, 43, 43, 43, 44, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 67, 43, 43, 67, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43 ],
  #[ 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44, 44 ],
  #[ 16, 27, 16, 26, 27, 16, 16, 27, 16, 26, 27, 16, 38, 26, 38, 16, 38, 38, 16, 38, 16, 27, 38, 38, 38, 27, 26, 27, 38, 16, 38, 38, 38, 38, 38, 38, 38, 27, 38, 38, 38, 38, 38, 38, 26, 38, 38, 38, 38, 16, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 27, 38, 38, 27, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38 ],
  #[ 23, 9, 41, 9, 7, 38, 41, 26, 38, 26, 27, 38, 38, 26, 38, 38, 38, 38, 41, 38, 38, 27, 38, 38, 38, 27, 26, 26, 38, 38, 38, 38, 38, 38, 38, 38, 38, 26, 38, 38, 38, 38, 38, 38, 26, 38, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 26, 38, 38, 26, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 41, 38 ],
  #[ 60, 7, 60, 9, 7, 23, 23, 7, 23, 9, 7, 23, 41, 9, 41, 23, 41, 23, 23, 41, 23, 7, 41, 41, 41, 7, 9, 7, 41, 23, 41, 41, 41, 23, 41, 41, 41, 7, 41, 41, 41, 41, 41, 41, 9, 41, 41, 41, 41, 23, 41, 41, 41, 23, 41, 41, 41, 41, 41, 23, 41, 41, 41, 41, 7, 41, 41, 7, 41, 41, 41, 41, 41, 41, 41, 23, 41, 41, 41, 41 ],
  #[ 41, 9, 23, 9, 7, 38, 41, 26, 38, 26, 27, 38, 38, 26, 38, 38, 38, 38, 41, 38, 38, 26, 38, 38, 38, 27, 26, 26, 38, 38, 38, 38, 38, 38, 38, 38, 38, 26, 38, 38, 38, 38, 38, 38, 26, 38, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 26, 38, 38, 26, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 41, 38 ],
  #[ 46, 7, 39, 9, 7, 16, 41, 27, 16, 26, 27, 16, 38, 26, 38, 16, 38, 38, 41, 38, 38, 27, 38, 38, 38, 27, 26, 27, 38, 16, 38, 38, 38, 38, 38, 38, 38, 27, 38, 38, 38, 38, 38, 38, 26, 38, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 27, 38, 38, 27, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 41, 38 ],
  #[ 23, 9, 41, 9, 9, 38, 41, 26, 38, 26, 26, 38, 38, 26, 38, 38, 38, 38, 41, 38, 38, 26, 38, 38, 38, 26, 26, 26, 38, 38, 38, 38, 38, 38, 38, 38, 38, 26, 38, 38, 38, 38, 38, 38, 26, 38, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 26, 38, 38, 26, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 41, 38 ],
  #[ 23, 9, 23, 9, 7, 16, 41, 26, 16, 26, 27, 16, 38, 26, 38, 16, 38, 38, 41, 38, 38, 26, 38, 38, 38, 27, 26, 26, 38, 16, 38, 38, 38, 38, 38, 38, 38, 26, 38, 38, 38, 38, 38, 38, 26, 38, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 26, 38, 38, 26, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 41, 38 ],
  #[ 72, 27, 73, 26, 27, 16, 16, 27, 16, 26, 27, 16, 38, 26, 38, 16, 38, 16, 16, 38, 16, 27, 38, 38, 38, 27, 26, 27, 38, 16, 38, 38, 38, 16, 38, 38, 38, 27, 38, 38, 38, 38, 38, 38, 26, 38, 38, 38, 38, 16, 38, 38, 38, 16, 38, 38, 38, 38, 38, 16, 38, 38, 38, 38, 27, 38, 38, 27, 38, 38, 38, 38, 38, 38, 38, 16, 38, 38, 38, 38 ],
  #[ 39, 9, 41, 9, 9, 43, 41, 44, 43, 44, 44, 43, 43, 44, 43, 43, 43, 43, 41, 43, 43, 44, 43, 43, 43, 44, 44, 44, 43, 43, 43, 43, 43, 43, 43, 43, 43, 44, 43, 43, 43, 43, 43, 43, 44, 43, 43, 41, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 44, 43, 43, 44, 43, 41, 43, 43, 43, 43, 43, 43, 43, 43, 41, 43 ],
  #[ 23, 9, 41, 9, 9, 43, 41, 44, 43, 44, 44, 43, 43, 44, 43, 43, 43, 43, 41, 43, 43, 44, 43, 43, 43, 44, 44, 44, 43, 43, 43, 43, 43, 43, 43, 43, 43, 44, 43, 43, 43, 43, 43, 43, 44, 43, 43, 41, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 44, 43, 43, 44, 43, 41, 43, 43, 43, 43, 43, 43, 43, 43, 41, 43 ],
  #[ 75, 7, 60, 9, 7, 16, 41, 27, 16, 26, 27, 16, 38, 26, 38, 16, 38, 38, 41, 38, 38, 27, 38, 38, 38, 27, 26, 27, 38, 16, 38, 38, 38, 38, 38, 38, 38, 27, 38, 38, 38, 38, 38, 38, 26, 38, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 27, 38, 38, 27, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 41, 38 ],
  #[ 23, 9, 41, 9, 9, 43, 41, 44, 43, 44, 44, 43, 43, 44, 43, 43, 43, 43, 41, 43, 43, 44, 43, 43, 43, 44, 44, 44, 43, 43, 43, 43, 43, 43, 43, 43, 43, 44, 43, 43, 43, 43, 43, 43, 44, 43, 43, 41, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 44, 43, 43, 44, 43, 41, 43, 43, 43, 43, 43, 43, 43, 43, 41, 43 ],
  #[ 50, 9, 41, 9, 9, 38, 41, 26, 38, 26, 26, 38, 38, 26, 38, 38, 38, 38, 41, 38, 38, 26, 38, 38, 38, 26, 26, 26, 38, 38, 38, 38, 38, 38, 38, 38, 38, 26, 38, 38, 38, 38, 38, 38, 26, 38, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 26, 38, 38, 26, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 41, 38 ],
  #[ 16, 27, 16, 26, 27, 16, 38, 27, 16, 26, 27, 16, 38, 26, 38, 16, 38, 38, 38, 38, 38, 27, 38, 38, 38, 27, 26, 27, 38, 16, 38, 38, 38, 38, 38, 38, 38, 27, 38, 38, 38, 38, 38, 38, 26, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 27, 38, 38, 27, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38 ],
  #[ 22, 9, 41, 9, 9, 38, 41, 26, 38, 26, 26, 38, 38, 26, 38, 38, 38, 38, 41, 38, 38, 26, 38, 38, 38, 26, 26, 26, 38, 38, 38, 38, 38, 38, 38, 38, 38, 26, 38, 38, 38, 38, 38, 38, 26, 38, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 26, 38, 38, 26, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 41, 38 ],
  #[ 41, 9, 41, 9, 9, 38, 41, 26, 38, 26, 26, 38, 38, 26, 38, 38, 38, 38, 41, 38, 38, 26, 38, 38, 38, 26, 26, 26, 38, 38, 38, 38, 38, 38, 38, 38, 38, 26, 38, 38, 38, 38, 38, 38, 26, 38, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 26, 38, 38, 26, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 41, 38 ],
  #[ 23, 7, 41, 9, 7, 38, 41, 27, 38, 26, 27, 38, 38, 26, 38, 38, 38, 38, 41, 38, 38, 27, 38, 38, 38, 27, 26, 27, 38, 38, 38, 38, 38, 38, 38, 38, 38, 27, 38, 38, 38, 38, 38, 38, 26, 38, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 27, 38, 38, 27, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 41, 38 ],
  #[ 57, 9, 41, 9, 9, 38, 41, 26, 38, 26, 26, 38, 38, 26, 38, 38, 38, 38, 41, 38, 38, 26, 38, 38, 38, 26, 26, 26, 38, 38, 38, 38, 38, 38, 38, 38, 38, 26, 38, 38, 38, 38, 38, 38, 26, 38, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 26, 38, 38, 26, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 41, 38 ],
  #[ 41, 9, 41, 9, 9, 38, 41, 26, 38, 26, 26, 38, 38, 26, 38, 38, 38, 38, 41, 38, 38, 26, 38, 38, 38, 26, 26, 26, 38, 38, 38, 38, 38, 38, 38, 38, 38, 26, 38, 38, 38, 38, 38, 38, 26, 38, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 26, 38, 38, 26, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 41, 38 ],
  #[ 7, 9, 9, 9, 9, 26, 9, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 9, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 9, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 26, 9, 26, 26, 26, 26, 26, 26, 26, 26, 9, 26 ],
  #[ 50, 9, 41, 9, 9, 38, 41, 26, 38, 26, 26, 38, 38, 26, 38, 38, 38, 38, 41, 38, 38, 26, 38, 38, 38, 26, 26, 26, 38, 38, 38, 38, 38, 38, 38, 38, 38, 26, 38, 38, 38, 38, 38, 38, 26, 38, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 26, 38, 38, 26, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 41, 38 ],
  #[ 41, 7, 41, 9, 7, 38, 41, 27, 38, 26, 27, 38, 38, 26, 38, 38, 38, 38, 41, 38, 38, 27, 38, 38, 38, 27, 26, 27, 38, 38, 38, 38, 38, 38, 38, 38, 38, 27, 38, 38, 38, 38, 38, 38, 26, 38, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 27, 38, 38, 27, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 41, 38 ],
  #[ 67, 67, 67, 44, 67, 67, 67, 67, 67, 44, 67, 67, 67, 44, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 44, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 44, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67, 67 ],
  #[ 23, 7, 23, 9, 7, 16, 41, 27, 16, 26, 27, 16, 38, 26, 38, 16, 38, 38, 41, 38, 38, 27, 38, 38, 38, 27, 26, 27, 38, 16, 38, 38, 38, 38, 38, 38, 38, 27, 38, 38, 38, 38, 38, 38, 26, 38, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 27, 38, 38, 27, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 41, 38 ],
  #[ 23, 7, 41, 9, 7, 41, 41, 7, 41, 9, 7, 41, 41, 9, 41, 41, 41, 41, 41, 41, 41, 7, 41, 41, 41, 7, 9, 7, 41, 41, 41, 41, 41, 41, 41, 41, 41, 7, 41, 41, 41, 41, 41, 41, 9, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 7, 41, 41, 7, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41 ],
  #[ 60, 7, 60, 9, 7, 16, 41, 27, 16, 26, 27, 16, 38, 26, 38, 16, 38, 38, 41, 38, 38, 27, 38, 38, 38, 27, 26, 27, 38, 16, 38, 38, 38, 38, 38, 38, 38, 27, 38, 38, 38, 38, 38, 38, 26, 38, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 27, 38, 38, 27, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 41, 38 ],
  #[ 73, 27, 73, 26, 27, 16, 16, 27, 16, 26, 27, 16, 38, 26, 38, 16, 38, 16, 16, 38, 16, 27, 38, 38, 38, 27, 26, 27, 38, 16, 38, 38, 38, 16, 38, 38, 38, 27, 38, 38, 38, 38, 38, 38, 26, 38, 38, 38, 38, 16, 38, 38, 38, 16, 38, 38, 38, 38, 38, 16, 38, 38, 38, 38, 27, 38, 38, 27, 38, 38, 38, 38, 38, 38, 38, 16, 38, 38, 38, 38 ],
  #[ 23, 9, 41, 9, 9, 43, 41, 44, 43, 44, 44, 43, 43, 44, 43, 43, 43, 43, 41, 43, 43, 44, 43, 43, 43, 44, 44, 44, 43, 43, 43, 43, 43, 43, 43, 43, 43, 44, 43, 43, 43, 43, 43, 43, 44, 43, 43, 41, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 44, 43, 43, 44, 43, 41, 43, 43, 43, 43, 43, 43, 43, 43, 41, 43 ],
  #[ 41, 9, 41, 9, 9, 43, 41, 44, 43, 44, 44, 43, 43, 44, 43, 43, 43, 43, 41, 43, 43, 44, 43, 43, 43, 44, 44, 44, 43, 43, 43, 43, 43, 43, 43, 43, 43, 44, 43, 43, 43, 43, 43, 43, 44, 43, 43, 41, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 43, 44, 43, 43, 44, 43, 41, 43, 43, 43, 43, 43, 43, 43, 43, 41, 43 ],
  #[ 79, 7, 60, 9, 7, 16, 41, 27, 16, 26, 27, 16, 38, 26, 38, 16, 38, 38, 41, 38, 38, 27, 38, 38, 38, 27, 26, 27, 38, 16, 38, 38, 38, 38, 38, 38, 38, 27, 38, 38, 38, 38, 38, 38, 26, 38, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 27, 38, 38, 27, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 41, 38 ],
  #[ 39, 9, 41, 9, 9, 38, 41, 26, 38, 26, 26, 38, 38, 26, 38, 38, 38, 38, 41, 38, 38, 26, 38, 38, 38, 26, 26, 26, 38, 38, 38, 38, 38, 38, 38, 38, 38, 26, 38, 38, 38, 38, 38, 38, 26, 38, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 26, 38, 38, 26, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 41, 38 ],
  #[ 23, 9, 41, 9, 9, 38, 41, 26, 38, 26, 26, 38, 38, 26, 38, 38, 38, 38, 41, 38, 38, 26, 38, 38, 38, 26, 26, 26, 38, 38, 38, 38, 38, 38, 38, 38, 38, 26, 38, 38, 38, 38, 38, 38, 26, 38, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 26, 38, 38, 26, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 41, 38 ],
  #[ 23, 9, 41, 9, 9, 38, 41, 26, 38, 26, 26, 38, 38, 26, 38, 38, 38, 38, 41, 38, 38, 26, 38, 38, 38, 26, 26, 26, 38, 38, 38, 38, 38, 38, 38, 38, 38, 26, 38, 38, 38, 38, 38, 38, 26, 38, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 26, 38, 38, 26, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 41, 38 ],
  #[ 41, 7, 41, 9, 7, 41, 41, 7, 41, 9, 7, 41, 41, 9, 41, 41, 41, 41, 41, 41, 41, 7, 41, 41, 41, 7, 9, 7, 41, 41, 41, 41, 41, 41, 41, 41, 41, 7, 41, 41, 41, 41, 41, 41, 9, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 7, 41, 41, 7, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41, 41 ],
  #[ 23, 9, 41, 9, 9, 38, 41, 26, 38, 26, 26, 38, 38, 26, 38, 38, 38, 38, 41, 38, 38, 26, 38, 38, 38, 26, 26, 26, 38, 38, 38, 38, 38, 38, 38, 38, 38, 26, 38, 38, 38, 38, 38, 38, 26, 38, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 26, 38, 38, 26, 38, 41, 38, 38, 38, 38, 38, 38, 38, 38, 41, 38 ]
]
def gSummaryOp (x y : Fin 80) : Fin 80 := (gSummaryTable[x.val]!)[y.val]!

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem gSummaryOp_checked (x y : Fin 80) :
    gSummaryValue (gSummaryOp x y) =
      gCombineWith gHeadSmallOp gHeadSmallAccept
        (gFastJoin (gSummaryMaskId x) (gSummaryMaskId y))
        (gSummaryValue x) (gSummaryValue y) := by
  revert y
  fin_cases x <;> decide

theorem gSummaryOp_hom (x y : Fin 80) :
    gSummaryValue (gSummaryOp x y) =
      gSmallCombine (gSummaryValue x) (gSummaryValue y) := by
  rw [gSummaryOp_checked, gFastJoin_correct] <;> rfl

theorem gSummary_eval (t : Template) :
    gSummaryValue (symbolicEval 0 1 gSummaryOp t) =
      symbolicEval gSmallS gSmallHole gSmallCombine t := by
  exact symbolic_eval_hom 0 1 gSummaryOp gSmallS gSmallHole gSmallCombine
    gSummaryValue (by decide) (by decide) gSummaryOp_hom t

def gSummaryProjectionTable : Array (Fin 26) := #[ 0, 1, 2, 3, 4, 5, 6, 1, 5, 3, 4, 5, 7, 3, 8, 5, 9, 10, 11, 8, 12, 13, 8, 14, 8, 4, 3, 1, 7, 5, 9, 8, 9, 15, 16, 9, 17, 18, 9, 8, 9, 14, 16, 19, 3, 16, 20, 21, 8, 22, 14, 8, 16, 15, 9, 17, 9, 14, 16, 23, 14, 24, 14, 14, 18, 14, 24, 25, 24, 21, 24, 16, 9, 9, 24, 23, 14, 14, 21, 14 ]
def gSummaryProjection (x : Fin 80) : Fin 26 := gSummaryProjectionTable[x.val]!

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem gSummaryProjection_op (x y : Fin 80) :
    gSummaryProjection (gSummaryOp x y) =
      gOp (gSummaryProjection x) (gSummaryProjection y) := by
  revert y
  fin_cases x <;> decide

theorem gSummaryProjection_eval (t : Template) :
    gSummaryProjection (symbolicEval 0 1 gSummaryOp t) = symbolicEval 0 1 gOp t := by
  exact symbolic_eval_hom 0 1 gSummaryOp 0 1 gOp gSummaryProjection
    (by decide) (by decide) gSummaryProjection_op t

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem gSummary_accept (x : Fin 80) :
    (gSummaryValue x).mask ≠ 0 ↔ gAccept (gSummaryProjection x) := by
  fin_cases x <;> decide

/-- Exact language equivalence with the compositional G calculation using
    the specified fixed normalization and head-kernel tables. -/
theorem g_high_level_correspondence (t : Template) :
    (symbolicEval gFullS gFullHole gFullCombine t).mask ≠ 0 ↔
      gAccept (symbolicEval 0 1 gOp t) := by
  rw [← gSummaryProjection_eval t, ← gSummary_accept, gSummary_eval,
    ← gFullEval_project t] <;> rfl

theorem f3_no_g_compositional_descendant {u : Template} (hs : SymbolicSteps f3Seed u) :
    ¬ ((symbolicEval gFullS gFullHole gFullCombine u).mask ≠ 0) := by
  intro h
  exact f3_no_g_table_descendant hs ((g_high_level_correspondence u).mp h)

#print axioms gHeadProjection_op
#print axioms gHeadProjection_accept
#print axioms gMapHead_op
#print axioms gFullEval_project
#print axioms gFastJoin_correct
#print axioms gSummaryOp_checked
#print axioms gSummaryOp_hom
#print axioms gSummary_eval
#print axioms gSummaryProjection_op
#print axioms gSummaryProjection_eval
#print axioms gSummary_accept
#print axioms g_high_level_correspondence
#print axioms f3_no_g_compositional_descendant


/- W2-AY: head-shape correspondence and greatest forward-closed head kernel.
   The finite relation supplies sound closure; explicit witnesses establish maximality. -/
structure GHeadShape where
  q : Bool
  arity : Nat
  bits : Nat
  qq : Bool
  hasPrefix : Bool
  deriving Inhabited, DecidableEq

def gHeadShapeOp (l r : GHeadShape) : GHeadShape :=
  ⟨(decide (l.arity > 0)) || l.q || r.q,
    min (l.arity + 1) 3,
    if l.arity < 3 then l.bits ||| (if r.q then 2 ^ l.arity else 0) else l.bits,
    l.q && r.q, l.hasPrefix || (l.qq && r.q)⟩

def gHeadShapeData : Array GHeadShape := #[
  ⟨false, 0, 0, false, false⟩,
  ⟨false, 1, 0, false, false⟩,
  ⟨true, 2, 0, false, false⟩,
  ⟨true, 3, 0, false, false⟩,
  ⟨true, 1, 1, false, false⟩,
  ⟨true, 2, 2, false, false⟩,
  ⟨true, 3, 4, true, false⟩,
  ⟨true, 3, 0, true, false⟩,
  ⟨true, 2, 1, false, false⟩,
  ⟨true, 2, 3, true, false⟩,
  ⟨true, 3, 2, false, false⟩,
  ⟨true, 3, 6, true, false⟩,
  ⟨true, 3, 4, false, false⟩,
  ⟨true, 3, 4, true, true⟩,
  ⟨true, 3, 0, true, true⟩,
  ⟨true, 3, 1, false, false⟩,
  ⟨true, 3, 5, true, false⟩,
  ⟨true, 3, 3, false, false⟩,
  ⟨true, 3, 7, true, true⟩,
  ⟨true, 3, 2, true, false⟩,
  ⟨true, 3, 6, false, false⟩,
  ⟨true, 3, 6, true, true⟩,
  ⟨true, 3, 4, false, true⟩,
  ⟨true, 3, 0, false, true⟩,
  ⟨true, 3, 1, true, false⟩,
  ⟨true, 3, 5, false, false⟩,
  ⟨true, 3, 5, true, true⟩,
  ⟨true, 3, 3, true, false⟩,
  ⟨true, 3, 7, false, true⟩,
  ⟨true, 3, 2, true, true⟩,
  ⟨true, 3, 6, false, true⟩,
  ⟨true, 3, 1, true, true⟩,
  ⟨true, 3, 5, false, true⟩,
  ⟨true, 3, 3, true, true⟩,
  ⟨true, 3, 2, false, true⟩,
  ⟨true, 3, 1, false, true⟩,
  ⟨true, 3, 3, false, true⟩
]
def gHeadShape (x : Fin 37) : GHeadShape := gHeadShapeData[x.val]!

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem gHeadShape_op (x y : Fin 37) :
    gHeadShape (gHeadFullOp x y) = gHeadShapeOp (gHeadShape x) (gHeadShape y) := by
  revert y
  fin_cases x <;> decide

theorem gHeadShape_eval (t : Term) :
    gHeadShape (eval 0 gHeadFullOp t) =
      eval ⟨false, 0, 0, false, false⟩ gHeadShapeOp t := by
  induction t with
  | s => decide
  | app l r il ir => simp only [eval, gHeadShape_op, il, ir]

/-- Sound contextual relation on the verified six-state quotient.
    The 37-state maximality proof below still uses concrete witnesses. -/
def gHeadRelMasks : Array Nat := #[0, 0, 52, 8, 48, 32]
abbrev gHeadRel (x y : Fin 6) : Prop := (gHeadRelMasks[x.val]!).testBit y.val = true

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem gHeadRel_root (x y z : Fin 6) :
    gHeadRel (gHeadSmallOp (gHeadSmallOp (gHeadSmallOp 0 x) y) z)
      (gHeadSmallOp (gHeadSmallOp x z) (gHeadSmallOp y z)) := by
  revert y z
  fin_cases x <;> decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem gHeadRel_left (x y z : Fin 6) :
    gHeadRel x y → gHeadRel (gHeadSmallOp x z) (gHeadSmallOp y z) := by
  revert y z
  fin_cases x <;> decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem gHeadRel_right (x y z : Fin 6) :
    gHeadRel x y → gHeadRel (gHeadSmallOp z x) (gHeadSmallOp z y) := by
  revert y z
  fin_cases x <;> decide

theorem gHeadRel_sound {x y : Fin 37} (h : StateStep 0 gHeadFullOp x y) :
    gHeadRel (gHeadProjection x) (gHeadProjection y) := by
  have hzero : gHeadProjection 0 = 0 := by decide
  induction h with
  | root a b c =>
      simp only [gHeadProjection_op, hzero]
      exact gHeadRel_root _ _ _
  | left t _ ih =>
      simp only [gHeadProjection_op]
      exact gHeadRel_left _ _ _ ih
  | right t _ ih =>
      simp only [gHeadProjection_op]
      exact gHeadRel_right _ _ _ ih

theorem gHeadRel_accept (x y : Fin 6) :
    gHeadRel x y → gHeadSmallAccept x = true → gHeadSmallAccept y = true := by
  revert y
  fin_cases x <;> decide

theorem gHeadKernel_closed (x y : Fin 37) :
    StateStep 0 gHeadFullOp x y → gHeadFullAccept x = true →
      gHeadFullAccept y = true := by
  intro h
  rw [gHeadProjection_accept x, gHeadProjection_accept y]
  exact gHeadRel_accept _ _ (gHeadRel_sound h)

set_option maxRecDepth 100000 in
theorem gHeadKernel_arity (x : Fin 37) :
    gHeadFullAccept x = true → 3 ≤ (gHeadShape x).arity := by
  fin_cases x <;> decide

theorem gHeadWitness_3_2 : StateStep 0 gHeadFullOp 3 2 := by
  exact StateStep.root Term.s Term.s Term.s

theorem gHeadWitness_6_9 : StateStep 0 gHeadFullOp 6 9 := by
  exact StateStep.root Term.s Term.s (Term.app (Term.app Term.s Term.s) Term.s)

theorem gHeadWitness_7_6 : StateStep 0 gHeadFullOp 7 6 := by
  exact StateStep.left (Term.app (Term.app Term.s Term.s) Term.s) gHeadWitness_3_2

theorem gHeadWitness_10_5 : StateStep 0 gHeadFullOp 10 5 := by
  exact StateStep.root Term.s (Term.app (Term.app Term.s Term.s) Term.s) Term.s

theorem gHeadWitness_11_9 : StateStep 0 gHeadFullOp 11 9 := by
  exact StateStep.root Term.s (Term.app (Term.app Term.s Term.s) Term.s) (Term.app (Term.app Term.s Term.s) Term.s)

theorem gHeadWitness_12_17 : StateStep 0 gHeadFullOp 12 17 := by
  exact StateStep.left Term.s gHeadWitness_6_9

theorem gHeadWitness_15_3 : StateStep 0 gHeadFullOp 15 3 := by
  exact StateStep.root (Term.app (Term.app Term.s Term.s) Term.s) Term.s Term.s

theorem gHeadWitness_17_6 : StateStep 0 gHeadFullOp 17 6 := by
  exact StateStep.root (Term.app (Term.app (Term.app Term.s Term.s) Term.s) (Term.app (Term.app Term.s Term.s) Term.s)) (Term.app (Term.app Term.s Term.s) Term.s) Term.s

theorem gHeadWitness_19_11 : StateStep 0 gHeadFullOp 19 11 := by
  exact StateStep.left (Term.app (Term.app Term.s Term.s) Term.s) gHeadWitness_10_5

theorem gHeadWitness_20_17 : StateStep 0 gHeadFullOp 20 17 := by
  exact StateStep.left Term.s gHeadWitness_11_9

theorem gHeadWitness_24_7 : StateStep 0 gHeadFullOp 24 7 := by
  exact StateStep.left (Term.app (Term.app Term.s Term.s) Term.s) gHeadWitness_15_3

theorem gHeadWitness_17_7 : StateStep 0 gHeadFullOp 17 7 := by
  exact StateStep.root (Term.app (Term.app Term.s Term.s) Term.s) (Term.app (Term.app Term.s Term.s) Term.s) Term.s

theorem gHeadWitness_17_3 : StateStep 0 gHeadFullOp 17 3 := by
  exact StateStep.left Term.s gHeadWitness_17_7

theorem gHeadWitness_27_7 : StateStep 0 gHeadFullOp 27 7 := by
  exact StateStep.left (Term.app (Term.app Term.s Term.s) Term.s) gHeadWitness_17_3

/- Every forward-closed predicate avoiding arity below three is
    contained in the fixed head kernel. This proves maximality without
    needing exactness of every abstract contextual edge. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem gHeadKernel_greatest (P : Fin 37 → Prop)
    (hClosed : ∀ x y, StateStep 0 gHeadFullOp x y → P x → P y)
    (hAvoid : ∀ x, P x → 3 ≤ (gHeadShape x).arity)
    (x : Fin 37) (hx : P x) : gHeadFullAccept x = true := by
  fin_cases x
  · exact False.elim ((by decide : ¬ 3 ≤ (gHeadShape (0 : Fin 37)).arity) (hAvoid 0 hx))
  · exact False.elim ((by decide : ¬ 3 ≤ (gHeadShape (1 : Fin 37)).arity) (hAvoid 1 hx))
  · exact False.elim ((by decide : ¬ 3 ≤ (gHeadShape (2 : Fin 37)).arity) (hAvoid 2 hx))
  · have h0 : P 2 := hClosed 3 2 gHeadWitness_3_2 hx
    exact False.elim ((by decide : ¬ 3 ≤ (gHeadShape (2 : Fin 37)).arity) (hAvoid 2 h0))
  · exact False.elim ((by decide : ¬ 3 ≤ (gHeadShape (4 : Fin 37)).arity) (hAvoid 4 hx))
  · exact False.elim ((by decide : ¬ 3 ≤ (gHeadShape (5 : Fin 37)).arity) (hAvoid 5 hx))
  · have h0 : P 9 := hClosed 6 9 gHeadWitness_6_9 hx
    exact False.elim ((by decide : ¬ 3 ≤ (gHeadShape (9 : Fin 37)).arity) (hAvoid 9 h0))
  · have h0 : P 6 := hClosed 7 6 gHeadWitness_7_6 hx
    have h1 : P 9 := hClosed 6 9 gHeadWitness_6_9 h0
    exact False.elim ((by decide : ¬ 3 ≤ (gHeadShape (9 : Fin 37)).arity) (hAvoid 9 h1))
  · exact False.elim ((by decide : ¬ 3 ≤ (gHeadShape (8 : Fin 37)).arity) (hAvoid 8 hx))
  · exact False.elim ((by decide : ¬ 3 ≤ (gHeadShape (9 : Fin 37)).arity) (hAvoid 9 hx))
  · have h0 : P 5 := hClosed 10 5 gHeadWitness_10_5 hx
    exact False.elim ((by decide : ¬ 3 ≤ (gHeadShape (5 : Fin 37)).arity) (hAvoid 5 h0))
  · have h0 : P 9 := hClosed 11 9 gHeadWitness_11_9 hx
    exact False.elim ((by decide : ¬ 3 ≤ (gHeadShape (9 : Fin 37)).arity) (hAvoid 9 h0))
  · have h0 : P 17 := hClosed 12 17 gHeadWitness_12_17 hx
    have h1 : P 6 := hClosed 17 6 gHeadWitness_17_6 h0
    have h2 : P 9 := hClosed 6 9 gHeadWitness_6_9 h1
    exact False.elim ((by decide : ¬ 3 ≤ (gHeadShape (9 : Fin 37)).arity) (hAvoid 9 h2))
  · decide
  · decide
  · have h0 : P 3 := hClosed 15 3 gHeadWitness_15_3 hx
    have h1 : P 2 := hClosed 3 2 gHeadWitness_3_2 h0
    exact False.elim ((by decide : ¬ 3 ≤ (gHeadShape (2 : Fin 37)).arity) (hAvoid 2 h1))
  · decide
  · have h0 : P 6 := hClosed 17 6 gHeadWitness_17_6 hx
    have h1 : P 9 := hClosed 6 9 gHeadWitness_6_9 h0
    exact False.elim ((by decide : ¬ 3 ≤ (gHeadShape (9 : Fin 37)).arity) (hAvoid 9 h1))
  · decide
  · have h0 : P 11 := hClosed 19 11 gHeadWitness_19_11 hx
    have h1 : P 9 := hClosed 11 9 gHeadWitness_11_9 h0
    exact False.elim ((by decide : ¬ 3 ≤ (gHeadShape (9 : Fin 37)).arity) (hAvoid 9 h1))
  · have h0 : P 17 := hClosed 20 17 gHeadWitness_20_17 hx
    have h1 : P 6 := hClosed 17 6 gHeadWitness_17_6 h0
    have h2 : P 9 := hClosed 6 9 gHeadWitness_6_9 h1
    exact False.elim ((by decide : ¬ 3 ≤ (gHeadShape (9 : Fin 37)).arity) (hAvoid 9 h2))
  · decide
  · decide
  · decide
  · have h0 : P 7 := hClosed 24 7 gHeadWitness_24_7 hx
    have h1 : P 6 := hClosed 7 6 gHeadWitness_7_6 h0
    have h2 : P 9 := hClosed 6 9 gHeadWitness_6_9 h1
    exact False.elim ((by decide : ¬ 3 ≤ (gHeadShape (9 : Fin 37)).arity) (hAvoid 9 h2))
  · decide
  · decide
  · have h0 : P 7 := hClosed 27 7 gHeadWitness_27_7 hx
    have h1 : P 6 := hClosed 7 6 gHeadWitness_7_6 h0
    have h2 : P 9 := hClosed 6 9 gHeadWitness_6_9 h1
    exact False.elim ((by decide : ¬ 3 ≤ (gHeadShape (9 : Fin 37)).arity) (hAvoid 9 h2))
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide

#print axioms gHeadShape_op
#print axioms gHeadShape_eval
#print axioms gHeadRel_root
#print axioms gHeadRel_left
#print axioms gHeadRel_right
#print axioms gHeadRel_sound
#print axioms gHeadRel_accept
#print axioms gHeadKernel_closed
#print axioms gHeadKernel_arity
#print axioms gHeadWitness_3_2
#print axioms gHeadWitness_6_9
#print axioms gHeadWitness_7_6
#print axioms gHeadWitness_10_5
#print axioms gHeadWitness_11_9
#print axioms gHeadWitness_12_17
#print axioms gHeadWitness_15_3
#print axioms gHeadWitness_17_6
#print axioms gHeadWitness_19_11
#print axioms gHeadWitness_20_17
#print axioms gHeadWitness_24_7
#print axioms gHeadWitness_17_7
#print axioms gHeadWitness_17_3
#print axioms gHeadWitness_27_7
#print axioms gHeadKernel_greatest


/- W2-BH: exact finite head-first factorization of symbolic reachability. -/
theorem head_steps_trans {a b c : Template}
    (h : HeadSteps a b) (k : HeadSteps b c) : HeadSteps a c := by
  induction h with
  | refl t => exact k
  | next hs ht ih => exact HeadSteps.next hs (ih k)

theorem head_steps_sequential {a b : Template}
    (h : HeadSteps a b) : SymbolicSteps a b := by
  induction h with
  | refl t => exact SymbolicSteps.refl t
  | next hs ht ih => exact SymbolicSteps.next (head_step_symbolic hs) ih

/-- A finite head path can be pulled back through one pointwise parallel
    spine reduction, potentially requiring extra head contractions. -/
theorem spine_parallel_pull_head {u w : Template}
    (h : HeadSteps u w) {v : Template} (hp : SpineParallel v u) :
    ∃ v', HeadSteps v v' ∧ SpineParallel v' w := by
  induction h generalizing v with
  | refl t => exact ⟨v, HeadSteps.refl v, hp⟩
  | next hs ht ih =>
    obtain ⟨q, hq, hpar⟩ := spine_parallel_head hs hp
    obtain ⟨r, hr, hsp⟩ := parallel_head_factor hpar
    obtain ⟨v', hv', hfin⟩ := ih hsp
    exact ⟨v', HeadSteps.next hq (head_steps_trans hr hv'), hfin⟩

inductive SpineSteps : Template → Template → Prop where
  | s : SpineSteps .s .s
  | hole (i : ℕ) : SpineSteps (.hole i) (.hole i)
  | append {a b r q : Template} : SpineSteps a b → SymbolicSteps r q →
      SpineSteps (.app a r) (.app b q)

theorem spine_steps_refl (t : Template) : SpineSteps t t := by
  induction t with
  | s => exact SpineSteps.s
  | hole i => exact SpineSteps.hole i
  | app l r il ir => exact SpineSteps.append il (SymbolicSteps.refl r)

theorem spine_parallel_spine_steps {a b : Template} (h : SpineParallel a b) :
    SpineSteps a b := by
  induction h with
  | s => exact SpineSteps.s
  | hole i => exact SpineSteps.hole i
  | append hl hr ih => exact SpineSteps.append ih (parallel_sequential hr)

theorem spine_steps_trans {a b c : Template}
    (h : SpineSteps a b) (k : SpineSteps b c) : SpineSteps a c := by
  induction h generalizing c with
  | s => cases k; exact SpineSteps.s
  | hole i => cases k; exact SpineSteps.hole i
  | append hl hr ih =>
    cases k with
    | append kl kr => exact SpineSteps.append (ih kl) (symbolic_steps_trans hr kr)

theorem spine_steps_sequential {a b : Template} (h : SpineSteps a b) :
    SymbolicSteps a b := by
  induction h with
  | s => exact SymbolicSteps.refl _
  | hole i => exact SymbolicSteps.refl _
  | append hl hr ih =>
    exact symbolic_steps_trans (symbolic_steps_left ih _) (symbolic_steps_right _ hr)

/-- Head-first factorization for arbitrary finite symbolic reduction,
    not only for one parallel round. -/
theorem symbolic_steps_head_factor {t u : Template} (h : SymbolicSteps t u) :
    ∃ v, HeadSteps t v ∧ SpineSteps v u := by
  induction h with
  | refl t => exact ⟨t, HeadSteps.refl t, spine_steps_refl t⟩
  | next hs ht ih =>
    obtain ⟨w, hw, htail⟩ := ih
    obtain ⟨v, hv, hsp⟩ := parallel_head_factor (symbolic_step_parallel hs)
    obtain ⟨q, hq, hsp'⟩ := spine_parallel_pull_head hw hsp
    exact ⟨q, head_steps_trans hv hq,
      spine_steps_trans (spine_parallel_spine_steps hsp') htail⟩

theorem symbolic_steps_iff_head_factor (t u : Template) :
    SymbolicSteps t u ↔ ∃ v, HeadSteps t v ∧ SpineSteps v u := by
  constructor
  · exact symbolic_steps_head_factor
  · rintro ⟨v, hh, hs⟩
    exact symbolic_steps_trans (head_steps_sequential hh) (spine_steps_sequential hs)

#print axioms head_steps_trans
#print axioms head_steps_sequential
#print axioms spine_parallel_pull_head
#print axioms spine_steps_refl
#print axioms spine_parallel_spine_steps
#print axioms spine_steps_trans
#print axioms spine_steps_sequential
#print axioms symbolic_steps_head_factor
#print axioms symbolic_steps_iff_head_factor


/-- Finite observation certificates need only sound head/argument relations,
    not full contextual forward closure. -/
structure ObservationCertificate (Q : Type) where
  s0 : Q
  h0 : Q
  op : Q → Q → Q
  headRel : Q → Q → Prop
  argRel : Q → Q → Prop
  bad : Q → Prop
  accept : Q → Prop
  root : ∀ x y z, headRel (op (op (op s0 x) y) z) (op (op x z) (op y z))
  headLeft : ∀ a b r, headRel a b → headRel (op a r) (op b r)
  argLast : ∀ l r, argRel (op l r) r
  argEarlier : ∀ l a r, argRel l a → argRel (op l r) a
  applied : ∀ r, bad (op h0 r)
  badLeft : ∀ l r, bad l → bad (op l r)
  headClosed : ∀ a b, headRel a b → accept a → accept b
  argClosed : ∀ a b, argRel a b → accept a → accept b
  disjoint : ∀ a, accept a → ¬ bad a

def ObservationCertificate.eval {Q : Type} (c : ObservationCertificate Q)
    (t : Template) : Q := symbolicEval c.s0 c.h0 c.op t

theorem observation_certificate_head {Q : Type} (c : ObservationCertificate Q)
    {t u : Template} (hs : HeadStep t u) : c.headRel (c.eval t) (c.eval u) := by
  induction hs with
  | root x y z => exact c.root (c.eval x) (c.eval y) (c.eval z)
  | left r hs ih => exact c.headLeft _ _ (c.eval r) ih

theorem observation_certificate_arg {Q : Type} (c : ObservationCertificate Q)
    {t a : Template} (hs : SpineArgument t a) : c.argRel (c.eval t) (c.eval a) := by
  induction hs with
  | last l r => exact c.argLast (c.eval l) (c.eval r)
  | earlier r hs ih => exact c.argEarlier _ _ (c.eval r) ih

theorem observation_certificate_bad {Q : Type} (c : ObservationCertificate Q)
    {t : Template} (hs : BadHead t) : c.bad (c.eval t) := by
  induction hs with
  | applied i r => exact c.applied (c.eval r)
  | more r hs ih => exact c.badLeft _ (c.eval r) ih

theorem observation_certificate_closed {Q : Type} (c : ObservationCertificate Q) :
    ObservationClosed (fun t => c.accept (c.eval t)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t ht hb
    exact c.disjoint _ ht (observation_certificate_bad c hb)
  · intro t u ht hs
    exact c.headClosed _ _ (observation_certificate_head c hs) ht
  · intro t a ht hs
    exact c.argClosed _ _ (observation_certificate_arg c hs) ht

theorem observation_certificate_sound {Q : Type} (c : ObservationCertificate Q)
    {t : Template} (ht : c.accept (c.eval t)) : PermanentlyProtected t :=
  (observation_safe_iff_permanently_protected t).mp
    ⟨_, observation_certificate_closed c, ht⟩

-- Minimized T14 R/A/E grammar (W2-BP), with exact finite observation masks.
def t14Table : Array (Array (Fin 11)) := #[
  #[2, 3, 5, 3, 4, 6, 4, 4, 4, 8, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[4, 3, 4, 3, 4, 4, 4, 8, 4, 8, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[4, 3, 4, 3, 4, 4, 4, 4, 4, 4, 3],
  #[4, 3, 4, 3, 4, 4, 4, 7, 4, 7, 3],
  #[4, 3, 4, 3, 4, 7, 4, 4, 4, 4, 3],
  #[4, 3, 4, 3, 4, 4, 4, 9, 4, 9, 3],
  #[4, 3, 4, 3, 4, 4, 4, 4, 4, 9, 3],
  #[4, 10, 4, 3, 4, 4, 4, 9, 4, 9, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 10]
]
def t14Op (x y : Fin 11) : Fin 11 := (t14Table[x.val]!)[y.val]!
def t14HeadMask : Array Nat := #[0, 0, 0, 1032, 528, 0, 0, 0, 0, 512, 1024]
def t14ArgMask : Array Nat := #[0, 0, 1, 2047, 1013, 4, 32, 676, 641, 677, 1703]
abbrev t14HeadRel (x y : Fin 11) : Prop := (t14HeadMask[x.val]!).testBit y.val = true
abbrev t14ArgRel (x y : Fin 11) : Prop := (t14ArgMask[x.val]!).testBit y.val = true
abbrev t14Bad (x : Fin 11) : Prop := (8 : Nat).testBit x.val = true
abbrev t14Accept (x : Fin 11) : Prop := (2039 : Nat).testBit x.val = true

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def t14Certificate : ObservationCertificate (Fin 11) where
  s0 := 0
  h0 := 1
  op := t14Op
  headRel := t14HeadRel
  argRel := t14ArgRel
  bad := t14Bad
  accept := t14Accept
  root := by decide
  headLeft := by decide
  argLast := by decide
  argEarlier := by decide
  applied := by decide
  badLeft := by decide
  headClosed := by decide
  argClosed := by decide
  disjoint := by decide

def t14V : Template := .app .s (.app .s .s)
def t14X : Template := .app (.app .s t14V) t14V
def t14Reduct : Template := .app (.app t14X t14X) (.hole 0)
def t14Seed : Template :=
  .app (.app (.app (.app .s (.app .s t14V)) (.app .s t14V)) t14V) (.hole 0)

theorem t14_seed_step : HeadStep t14Seed t14Reduct := by
  exact HeadStep.left _ (HeadStep.root _ _ _)

theorem t14_reduct_protected : PermanentlyProtected t14Reduct := by
  apply observation_certificate_sound t14Certificate
  change t14Accept (symbolicEval 0 1 t14Op t14Reduct)
  decide

#print axioms observation_certificate_head
#print axioms observation_certificate_arg
#print axioms observation_certificate_bad
#print axioms observation_certificate_closed
#print axioms observation_certificate_sound
#print axioms t14Certificate
#print axioms t14_seed_step
#print axioms t14_reduct_protected


/-- Contract all redexes of the source in one parallel development. -/
def completeDevelopment : Template → Template
  | .app (.app (.app .s x) y) z =>
      .app (.app (completeDevelopment x) (completeDevelopment z))
        (.app (completeDevelopment y) (completeDevelopment z))
  | .app l r => .app (completeDevelopment l) (completeDevelopment r)
  | .s => .s
  | .hole i => .hole i

theorem development_nonroot (l r : Template)
    (h : ¬ ∃ x y, l = .app (.app .s x) y) :
    completeDevelopment (.app l r) =
      .app (completeDevelopment l) (completeDevelopment r) := by
  cases l with
  | s => rfl
  | hole i => rfl
  | app a b =>
    cases a with
    | s => rfl
    | hole i => rfl
    | app c x =>
      cases c with
      | s => exact False.elim (h ⟨x, b, rfl⟩)
      | hole i => rfl
      | app c d => rfl

theorem parallel_two_prefix {x y u : Template}
    (h : Parallel (.app (.app .s x) y) u) :
    ∃ x' y', u = .app (.app .s x') y' ∧ Parallel x x' ∧ Parallel y y' := by
  cases h with
  | app hleft hy =>
    cases hleft with
    | app hs hx =>
      cases hs
      exact ⟨_, _, rfl, hx, hy⟩

/-- Every parallel reduct reduces in parallel to the complete development
    of the original source (the triangle property). -/
theorem parallel_development_triangle {t u : Template} (h : Parallel t u) :
    Parallel u (completeDevelopment t) := by
  have aux : ∀ n : Nat, ∀ a b : Template, sizeOf a < n →
      Parallel a b → Parallel b (completeDevelopment a) := by
    intro n
    induction n with
    | zero =>
      intro a b hn hab
      omega
    | succ n ih =>
      intro a b hn hab
      cases hab with
      | s => exact Parallel.s
      | hole i => exact Parallel.hole i
      | @app l l' r r' hl hr =>
        by_cases hroot : ∃ x y, l = .app (.app .s x) y
        · obtain ⟨x, y, heq⟩ := hroot
          have hxsmall : sizeOf x < n := by
            rw [heq] at hn
            simp at hn
            omega
          have hysmall : sizeOf y < n := by
            rw [heq] at hn
            simp at hn
            omega
          have hrsmall : sizeOf r < n := by
            simp at hn
            omega
          subst l
          obtain ⟨x', y', rfl, hx, hy⟩ := parallel_two_prefix hl
          change Parallel (.app (.app (.app .s x') y') r')
            (.app (.app (completeDevelopment x) (completeDevelopment r))
              (.app (completeDevelopment y) (completeDevelopment r)))
          exact Parallel.root (ih x x' hxsmall hx)
            (ih y y' hysmall hy) (ih r r' hrsmall hr)
        · rw [development_nonroot l r hroot]
          have hlsmall : sizeOf l < n := by
            simp at hn
            omega
          have hrsmall : sizeOf r < n := by
            simp at hn
            omega
          exact Parallel.app (ih l l' hlsmall hl) (ih r r' hrsmall hr)
      | @root x y z x' y' z' hx hy hz =>
        have hxsmall : sizeOf x < n := by
          simp at hn
          omega
        have hysmall : sizeOf y < n := by
          simp at hn
          omega
        have hzsmall : sizeOf z < n := by
          simp at hn
          omega
        change Parallel _ (.app (.app (completeDevelopment x) (completeDevelopment z))
          (.app (completeDevelopment y) (completeDevelopment z)))
        exact Parallel.app
          (Parallel.app (ih x x' hxsmall hx) (ih z z' hzsmall hz))
          (Parallel.app (ih y y' hysmall hy) (ih z z' hzsmall hz))
  exact aux (sizeOf t + 1) t u (by omega) h

theorem parallel_diamond {t u v : Template} (h : Parallel t u) (k : Parallel t v) :
    ∃ w, Parallel u w ∧ Parallel v w :=
  ⟨completeDevelopment t, parallel_development_triangle h, parallel_development_triangle k⟩

inductive ParallelSteps : Template → Template → Prop where
  | refl (t : Template) : ParallelSteps t t
  | next {a b c : Template} : Parallel a b → ParallelSteps b c → ParallelSteps a c

theorem parallel_steps_sequential {a b : Template} (h : ParallelSteps a b) :
    SymbolicSteps a b := by
  induction h with
  | refl t => exact SymbolicSteps.refl t
  | next hs ht ih => exact symbolic_steps_trans (parallel_sequential hs) ih

theorem symbolic_steps_parallel_steps {a b : Template} (h : SymbolicSteps a b) :
    ParallelSteps a b := by
  induction h with
  | refl t => exact ParallelSteps.refl t
  | next hs ht ih => exact ParallelSteps.next (symbolic_step_parallel hs) ih

theorem parallel_strip {a b c : Template} (h : Parallel a b) (k : ParallelSteps a c) :
    ∃ d, ParallelSteps b d ∧ Parallel c d := by
  induction k generalizing b with
  | refl t => exact ⟨b, ParallelSteps.refl b, h⟩
  | next hs ht ih =>
    obtain ⟨w, hbw, hmid⟩ := parallel_diamond h hs
    obtain ⟨d, hwd, hcd⟩ := ih hmid
    exact ⟨d, ParallelSteps.next hbw hwd, hcd⟩

theorem parallel_steps_confluent {a b c : Template}
    (h : ParallelSteps a b) (k : ParallelSteps a c) :
    ∃ d, ParallelSteps b d ∧ ParallelSteps c d := by
  induction h generalizing c with
  | refl t => exact ⟨c, k, ParallelSteps.refl c⟩
  | next hs ht ih =>
    obtain ⟨w, hmid, hcw⟩ := parallel_strip hs k
    obtain ⟨d, hbd, hwd⟩ := ih hmid
    exact ⟨d, hbd, ParallelSteps.next hcw hwd⟩

theorem symbolic_steps_confluent {a b c : Template}
    (h : SymbolicSteps a b) (k : SymbolicSteps a c) :
    ∃ d, SymbolicSteps b d ∧ SymbolicSteps c d := by
  obtain ⟨d, hb, hc⟩ := parallel_steps_confluent
    (symbolic_steps_parallel_steps h) (symbolic_steps_parallel_steps k)
  exact ⟨d, parallel_steps_sequential hb, parallel_steps_sequential hc⟩

theorem permanently_protected_predecessor {a b : Template}
    (h : SymbolicSteps a b) (hb : PermanentlyProtected b) :
    PermanentlyProtected a := by
  intro u hu hbad
  obtain ⟨v, hbv, huv⟩ := symbolic_steps_confluent h hu
  exact hb v hbv (symbolic_unsafe_steps huv hbad)

theorem t14_seed_protected : PermanentlyProtected t14Seed :=
  permanently_protected_predecessor
    (SymbolicSteps.next (head_step_symbolic t14_seed_step) (SymbolicSteps.refl _))
    t14_reduct_protected

#print axioms development_nonroot
#print axioms parallel_two_prefix
#print axioms parallel_development_triangle
#print axioms parallel_diamond
#print axioms parallel_steps_sequential
#print axioms symbolic_steps_parallel_steps
#print axioms parallel_strip
#print axioms parallel_steps_confluent
#print axioms symbolic_steps_confluent
#print axioms permanently_protected_predecessor
#print axioms t14_seed_protected

-- W2-CB: first two D-family certificates (T1,T7,T2).

def d13Family1Table : Array (Array (Fin 24)) := #[
  #[2, 4, 6, 3, 3, 8, 7, 7, 7, 11, 12, 7, 7, 14, 21, 14, 3, 14, 14, 3, 14, 21, 14, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[5, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 15, 15, 15, 3, 15, 15, 3, 15, 15, 15, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 16, 16, 16, 3, 16, 16, 3, 16, 16, 16, 3],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 17, 17, 17, 3, 17, 17, 3, 17, 17, 17, 3],
  #[9, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 15, 15, 15, 3, 15, 15, 3, 15, 15, 15, 3],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[7, 3, 7, 3, 3, 7, 7, 7, 10, 7, 7, 7, 7, 18, 18, 18, 3, 18, 18, 3, 18, 18, 18, 3],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 15, 15, 15, 3, 15, 15, 3, 15, 15, 15, 3],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 19, 19, 19, 3, 19, 19, 3, 19, 19, 19, 3],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 15, 15, 15, 3, 15, 15, 3, 15, 15, 15, 3],
  #[7, 3, 7, 3, 13, 7, 7, 7, 7, 7, 7, 7, 7, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 20, 20, 20, 3, 20, 20, 3, 20, 20, 20, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 13, 13, 13, 3, 13, 13, 3, 13, 13, 13, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 13, 13, 13, 3, 13, 13, 3, 13, 13, 13, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 13, 13, 13, 3, 13, 22, 3, 13, 13, 13, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 13, 13, 13, 3, 13, 13, 3, 13, 13, 13, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 23, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 20, 20, 20, 20, 20, 20, 3, 20, 20, 20, 3],
  #[15, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 13, 13, 13, 3, 13, 13, 3, 13, 13, 13, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 20, 20, 20, 23, 20, 20, 3, 20, 20, 20, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 23, 23, 23, 23, 23, 23, 3, 23, 23, 23, 3]
]
def d13Family1Op (x y : Fin 24) : Fin 24 := (d13Family1Table[x.val]!)[y.val]!
def d13Family1HeadMask : Array Nat := #[0, 0, 0, 14327816, 0, 0, 0, 1152, 0, 0, 0, 0, 0, 1056768, 0, 8192, 0, 8192, 0, 4194304, 9437184, 0, 1048576, 9437184]
def d13Family1ArgMask : Array Nat := #[0, 0, 1, 16777215, 2, 1, 4, 8165, 32, 5, 288, 512, 1024, 7792181, 5677056, 7791109, 7790594, 7790593, 7790624, 7790880, 7857717, 2113536, 7790593, 7856417]
abbrev d13Family1HeadRel (x y : Fin 24) : Prop := (d13Family1HeadMask[x.val]!).testBit y.val = true
abbrev d13Family1ArgRel (x y : Fin 24) : Prop := (d13Family1ArgMask[x.val]!).testBit y.val = true
abbrev d13Family1Bad (x : Fin 24) : Prop := (8 : Nat).testBit x.val = true
abbrev d13Family1Accept (x : Fin 24) : Prop := (16252919 : Nat).testBit x.val = true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d13Family1Certificate : ObservationCertificate (Fin 24) where
  s0 := 0
  h0 := 1
  op := d13Family1Op
  headRel := d13Family1HeadRel
  argRel := d13Family1ArgRel
  bad := d13Family1Bad
  accept := d13Family1Accept
  root := by decide
  headLeft := by decide
  argLast := by decide
  argEarlier := by decide
  applied := by decide
  badLeft := by decide
  headClosed := by decide
  argClosed := by decide
  disjoint := by decide

def frontier13T1 : Template := (.app (.app (.app .s (.app .s .s)) .s) (.app (.app .s (.app (.app (.app .s .s) .s) (.app (.app .s .s) .s))) (.app .s (.hole 0))))
def frontier13T1Entry : Template := (.app (.app (.app .s (.app .s .s)) .s) (.app (.app .s (.app (.app .s (.app (.app .s .s) .s)) (.app .s (.app (.app .s .s) .s)))) (.app .s (.hole 0))))
theorem frontier13T1_entry : SymbolicSteps frontier13T1 frontier13T1Entry := by
  exact (SymbolicSteps.next (SymbolicStep.right _ (SymbolicStep.left _ (SymbolicStep.right _ (SymbolicStep.root _ _ _)))) (SymbolicSteps.refl _))
theorem frontier13T1_protected : PermanentlyProtected frontier13T1 := by
  apply permanently_protected_predecessor frontier13T1_entry
  apply observation_certificate_sound d13Family1Certificate
  change d13Family1Accept (symbolicEval 0 1 d13Family1Op frontier13T1Entry)
  decide

def frontier13T7 : Template := (.app (.app (.app .s (.app .s .s)) .s) (.app (.app .s (.app (.app (.app .s (.app .s .s)) (.app .s .s)) .s)) (.app .s (.hole 0))))
def frontier13T7Entry : Template := (.app (.app (.app .s (.app .s .s)) .s) (.app (.app .s (.app (.app .s (.app (.app .s .s) .s)) (.app .s (.app (.app .s .s) .s)))) (.app .s (.hole 0))))
theorem frontier13T7_entry : SymbolicSteps frontier13T7 frontier13T7Entry := by
  exact (SymbolicSteps.next (SymbolicStep.right _ (SymbolicStep.left _ (SymbolicStep.right _ (SymbolicStep.root _ _ _)))) (SymbolicSteps.next (SymbolicStep.right _ (SymbolicStep.left _ (SymbolicStep.right _ (SymbolicStep.root _ _ _)))) (SymbolicSteps.refl _)))
theorem frontier13T7_protected : PermanentlyProtected frontier13T7 := by
  apply permanently_protected_predecessor frontier13T7_entry
  apply observation_certificate_sound d13Family1Certificate
  change d13Family1Accept (symbolicEval 0 1 d13Family1Op frontier13T7Entry)
  decide

def d13Family2Table : Array (Array (Fin 24)) := #[
  #[2, 4, 6, 3, 3, 8, 7, 7, 7, 11, 12, 7, 7, 14, 21, 14, 3, 14, 14, 3, 14, 21, 14, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[5, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 15, 15, 15, 3, 15, 15, 3, 15, 15, 15, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 16, 16, 16, 3, 16, 16, 3, 16, 16, 16, 3],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 17, 17, 17, 3, 17, 17, 3, 17, 17, 17, 3],
  #[9, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 18, 18, 18, 3, 18, 18, 3, 18, 18, 18, 3],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[7, 3, 10, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 18, 18, 18, 3, 18, 18, 3, 18, 18, 18, 3],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 18, 18, 18, 3, 18, 18, 3, 18, 18, 18, 3],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 19, 19, 19, 3, 19, 19, 3, 19, 19, 19, 3],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 18, 18, 18, 3, 18, 18, 3, 18, 18, 18, 3],
  #[7, 3, 7, 3, 13, 7, 7, 7, 7, 7, 7, 7, 7, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 20, 20, 20, 3, 20, 20, 3, 20, 20, 20, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 13, 13, 13, 3, 13, 13, 3, 13, 13, 13, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 13, 13, 13, 3, 13, 13, 3, 13, 13, 13, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 13, 13, 22, 3, 13, 13, 3, 13, 13, 13, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 13, 13, 13, 3, 13, 13, 3, 13, 13, 13, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 23, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 20, 20, 20, 20, 20, 20, 3, 20, 20, 20, 3],
  #[18, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 13, 13, 13, 3, 13, 13, 3, 13, 13, 13, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 20, 20, 20, 23, 20, 20, 3, 20, 20, 20, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 23, 23, 23, 23, 23, 23, 3, 23, 23, 23, 3]
]
def d13Family2Op (x y : Fin 24) : Fin 24 := (d13Family2Table[x.val]!)[y.val]!
def d13Family2HeadMask : Array Nat := #[0, 0, 0, 14065672, 0, 0, 0, 128, 0, 0, 0, 0, 0, 1056768, 0, 0, 0, 8192, 8192, 4194304, 9437184, 0, 1048576, 9437184]
def d13Family2ArgMask : Array Nat := #[0, 0, 1, 16777215, 2, 1, 4, 8165, 32, 5, 36, 512, 1024, 7792181, 5677056, 7790593, 7790594, 7790593, 7791141, 7790628, 7857717, 2113536, 7790593, 7856165]
abbrev d13Family2HeadRel (x y : Fin 24) : Prop := (d13Family2HeadMask[x.val]!).testBit y.val = true
abbrev d13Family2ArgRel (x y : Fin 24) : Prop := (d13Family2ArgMask[x.val]!).testBit y.val = true
abbrev d13Family2Bad (x : Fin 24) : Prop := (8 : Nat).testBit x.val = true
abbrev d13Family2Accept (x : Fin 24) : Prop := (16252919 : Nat).testBit x.val = true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d13Family2Certificate : ObservationCertificate (Fin 24) where
  s0 := 0
  h0 := 1
  op := d13Family2Op
  headRel := d13Family2HeadRel
  argRel := d13Family2ArgRel
  bad := d13Family2Bad
  accept := d13Family2Accept
  root := by decide
  headLeft := by decide
  argLast := by decide
  argEarlier := by decide
  applied := by decide
  badLeft := by decide
  headClosed := by decide
  argClosed := by decide
  disjoint := by decide

def frontier13T2 : Template := (.app (.app (.app .s (.app .s .s)) .s) (.app (.app .s (.app (.app .s (.app (.app .s .s) .s)) (.app .s .s))) (.app .s (.hole 0))))
def frontier13T2Entry : Template := (.app (.app (.app .s (.app .s .s)) .s) (.app (.app .s (.app (.app .s (.app (.app .s .s) .s)) (.app .s .s))) (.app .s (.hole 0))))
theorem frontier13T2_entry : SymbolicSteps frontier13T2 frontier13T2Entry := by
  exact (SymbolicSteps.refl _)
theorem frontier13T2_protected : PermanentlyProtected frontier13T2 := by
  apply permanently_protected_predecessor frontier13T2_entry
  apply observation_certificate_sound d13Family2Certificate
  change d13Family2Accept (symbolicEval 0 1 d13Family2Op frontier13T2Entry)
  decide

#print axioms d13Family1Certificate
#print axioms frontier13T1_entry
#print axioms frontier13T1_protected
#print axioms frontier13T7_entry
#print axioms frontier13T7_protected
#print axioms d13Family2Certificate
#print axioms frontier13T2_entry
#print axioms frontier13T2_protected

-- W2-CE: D-family batch 2 (T3,T4,T6).

def d13Family3Table : Array (Array (Fin 28)) := #[
  #[2, 4, 6, 3, 3, 8, 7, 7, 10, 11, 7, 7, 13, 7, 15, 21, 15, 3, 15, 3, 15, 21, 15, 15, 15, 15, 3, 15],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[5, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 16, 16, 16, 3, 16, 3, 16, 16, 16, 16, 16, 16, 3, 16],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 17, 17, 17, 3, 17, 3, 17, 17, 17, 17, 17, 17, 3, 17],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 16, 22, 16, 3, 16, 3, 16, 22, 16, 16, 16, 16, 3, 16],
  #[9, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 16, 16, 16, 3, 16, 3, 16, 16, 16, 16, 16, 16, 3, 16],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 18, 18, 18, 3, 18, 3, 18, 18, 18, 18, 18, 18, 3, 18],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 16, 16, 16, 3, 16, 3, 16, 16, 16, 16, 16, 16, 3, 16],
  #[12, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 16, 16, 16, 3, 16, 3, 16, 16, 16, 16, 16, 16, 3, 16],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 7, 19, 19, 19, 3, 19, 3, 19, 19, 19, 19, 19, 19, 3, 19],
  #[7, 3, 7, 3, 14, 7, 7, 7, 7, 7, 7, 7, 7, 7, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 20, 23, 20, 3, 20, 3, 20, 23, 20, 20, 20, 20, 3, 20],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 14, 24, 14, 3, 14, 3, 14, 24, 14, 14, 14, 14, 3, 14],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 14, 24, 14, 3, 14, 3, 14, 24, 14, 14, 14, 14, 3, 14],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 14, 25, 14, 3, 14, 3, 14, 25, 14, 14, 14, 14, 3, 14],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 26, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 20, 23, 20, 20, 20, 3, 20, 23, 20, 20, 20, 20, 3, 20],
  #[16, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 14, 24, 14, 3, 14, 3, 14, 24, 14, 14, 14, 14, 3, 14],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 14, 24, 14, 3, 14, 3, 14, 24, 14, 27, 27, 27, 3, 14],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 20, 23, 20, 20, 20, 3, 20, 23, 20, 20, 20, 20, 3, 20],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 20, 23, 20, 3, 20, 3, 20, 23, 20, 20, 20, 20, 3, 20],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 20, 23, 20, 26, 20, 3, 20, 23, 20, 20, 20, 20, 3, 20],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 26, 26, 26, 26, 26, 3, 26, 26, 26, 26, 26, 26, 3, 26],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 20, 23, 20, 26, 20, 3, 20, 23, 20, 20, 20, 20, 3, 20]
]
def d13Family3Op (x y : Fin 28) : Fin 28 := (d13Family3Table[x.val]!)[y.val]!
def d13Family3HeadMask : Array Nat := #[0, 0, 0, 93929480, 0, 0, 0, 128, 0, 0, 0, 0, 0, 0, 9453568, 0, 16777216, 0, 0, 33554432, 68157440, 0, 16777216, 76546048, 8404992, 134217728, 76546048, 1048576]
def d13Family3ArgMask : Array Nat := #[0, 0, 1, 268435455, 2, 1, 4, 16357, 32, 5, 256, 512, 257, 4096, 200659509, 198524928, 200655365, 200654850, 200654880, 200655105, 200790581, 2129920, 2129921, 200790581, 200655365, 200654880, 200786209, 60850177]
abbrev d13Family3HeadRel (x y : Fin 28) : Prop := (d13Family3HeadMask[x.val]!).testBit y.val = true
abbrev d13Family3ArgRel (x y : Fin 28) : Prop := (d13Family3ArgMask[x.val]!).testBit y.val = true
abbrev d13Family3Bad (x : Fin 28) : Prop := (8 : Nat).testBit x.val = true
abbrev d13Family3Accept (x : Fin 28) : Prop := (267911159 : Nat).testBit x.val = true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d13Family3Certificate : ObservationCertificate (Fin 28) where
  s0 := 0
  h0 := 1
  op := d13Family3Op
  headRel := d13Family3HeadRel
  argRel := d13Family3ArgRel
  bad := d13Family3Bad
  accept := d13Family3Accept
  root := by decide
  headLeft := by decide
  argLast := by decide
  argEarlier := by decide
  applied := by decide
  badLeft := by decide
  headClosed := by decide
  argClosed := by decide
  disjoint := by decide

def frontier13T3 : Template := (.app (.app (.app .s (.app .s .s)) .s) (.app (.app .s (.app (.app .s (.app .s (.app (.app .s .s) .s))) .s)) (.app .s (.hole 0))))
def frontier13T3Entry : Template := (.app (.app (.app .s (.app .s .s)) .s) (.app (.app .s (.app (.app .s (.app .s (.app (.app .s .s) .s))) .s)) (.app .s (.hole 0))))
theorem frontier13T3_entry : SymbolicSteps frontier13T3 frontier13T3Entry := by
  exact (SymbolicSteps.refl _)
theorem frontier13T3_protected : PermanentlyProtected frontier13T3 := by
  apply permanently_protected_predecessor frontier13T3_entry
  apply observation_certificate_sound d13Family3Certificate
  change d13Family3Accept (symbolicEval 0 1 d13Family3Op frontier13T3Entry)
  decide

def d13Family4Table : Array (Array (Fin 22)) := #[
  #[2, 4, 6, 3, 3, 9, 8, 10, 8, 8, 8, 12, 8, 14, 20, 14, 3, 3, 3, 14, 20, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[5, 3, 7, 3, 3, 8, 8, 8, 8, 8, 8, 8, 8, 15, 15, 15, 3, 3, 3, 15, 15, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 16, 16, 16, 3, 3, 3, 16, 16, 3],
  #[8, 3, 8, 3, 3, 8, 8, 8, 8, 8, 8, 8, 8, 15, 15, 15, 3, 3, 3, 15, 15, 3],
  #[5, 3, 8, 3, 3, 8, 8, 8, 8, 8, 8, 8, 8, 15, 15, 15, 3, 3, 3, 15, 15, 3],
  #[8, 3, 8, 3, 3, 8, 8, 8, 8, 8, 8, 8, 8, 17, 17, 17, 3, 3, 3, 17, 17, 3],
  #[8, 3, 8, 3, 3, 8, 8, 8, 8, 8, 8, 8, 8, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[8, 3, 8, 3, 3, 8, 8, 8, 8, 8, 8, 8, 8, 15, 15, 15, 3, 3, 3, 15, 15, 3],
  #[11, 3, 8, 3, 3, 8, 8, 8, 8, 8, 8, 8, 8, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[8, 3, 8, 3, 3, 8, 8, 8, 8, 8, 8, 8, 8, 18, 18, 18, 3, 3, 3, 18, 18, 3],
  #[8, 3, 8, 3, 13, 8, 8, 8, 8, 8, 8, 8, 8, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 19, 19, 19, 3, 3, 3, 19, 19, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 13, 13, 13, 3, 3, 3, 13, 13, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 13, 13, 13, 3, 3, 3, 13, 13, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 18, 3, 3, 3, 3, 3, 18, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 21, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 19, 19, 19, 19, 3, 3, 19, 19, 3],
  #[15, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 13, 13, 13, 3, 3, 3, 13, 13, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 21, 21, 21, 21, 3, 3, 21, 21, 3]
]
def d13Family4Op (x y : Fin 22) : Fin 22 := (d13Family4Table[x.val]!)[y.val]!
def d13Family4HeadMask : Array Nat := #[0, 0, 0, 3055624, 0, 0, 0, 0, 384, 0, 0, 0, 0, 532480, 0, 8192, 0, 8192, 786432, 2621440, 0, 2621440]
def d13Family4ArgMask : Array Nat := #[0, 0, 1, 4194303, 2, 5, 4, 5, 8165, 32, 128, 129, 2048, 1632309, 565248, 1630245, 1630210, 1630213, 1630341, 1697845, 1064960, 1695877]
abbrev d13Family4HeadRel (x y : Fin 22) : Prop := (d13Family4HeadMask[x.val]!).testBit y.val = true
abbrev d13Family4ArgRel (x y : Fin 22) : Prop := (d13Family4ArgMask[x.val]!).testBit y.val = true
abbrev d13Family4Bad (x : Fin 22) : Prop := (8 : Nat).testBit x.val = true
abbrev d13Family4Accept (x : Fin 22) : Prop := (3801079 : Nat).testBit x.val = true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d13Family4Certificate : ObservationCertificate (Fin 22) where
  s0 := 0
  h0 := 1
  op := d13Family4Op
  headRel := d13Family4HeadRel
  argRel := d13Family4ArgRel
  bad := d13Family4Bad
  accept := d13Family4Accept
  root := by decide
  headLeft := by decide
  argLast := by decide
  argEarlier := by decide
  applied := by decide
  badLeft := by decide
  headClosed := by decide
  argClosed := by decide
  disjoint := by decide

def frontier13T4 : Template := (.app (.app (.app .s (.app .s .s)) .s) (.app (.app .s (.app (.app .s (.app (.app .s .s) (.app .s .s))) .s)) (.app .s (.hole 0))))
def frontier13T4Entry : Template := (.app (.app (.app .s (.app .s .s)) .s) (.app (.app .s (.app (.app .s (.app (.app .s .s) (.app .s .s))) .s)) (.app .s (.hole 0))))
theorem frontier13T4_entry : SymbolicSteps frontier13T4 frontier13T4Entry := by
  exact (SymbolicSteps.refl _)
theorem frontier13T4_protected : PermanentlyProtected frontier13T4 := by
  apply permanently_protected_predecessor frontier13T4_entry
  apply observation_certificate_sound d13Family4Certificate
  change d13Family4Accept (symbolicEval 0 1 d13Family4Op frontier13T4Entry)
  decide

def frontier13T6 : Template := (.app (.app (.app .s (.app .s .s)) .s) (.app (.app .s (.app (.app .s (.app (.app (.app .s .s) .s) .s)) .s)) (.app .s (.hole 0))))
def frontier13T6Entry : Template := (.app (.app (.app .s (.app .s .s)) .s) (.app (.app .s (.app (.app .s (.app (.app .s .s) (.app .s .s))) .s)) (.app .s (.hole 0))))
theorem frontier13T6_entry : SymbolicSteps frontier13T6 frontier13T6Entry := by
  exact (SymbolicSteps.next (SymbolicStep.right _ (SymbolicStep.left _ (SymbolicStep.right _ (SymbolicStep.left _ (SymbolicStep.right _ (SymbolicStep.root _ _ _)))))) (SymbolicSteps.refl _))
theorem frontier13T6_protected : PermanentlyProtected frontier13T6 := by
  apply permanently_protected_predecessor frontier13T6_entry
  apply observation_certificate_sound d13Family4Certificate
  change d13Family4Accept (symbolicEval 0 1 d13Family4Op frontier13T6Entry)
  decide

#print axioms d13Family3Certificate
#print axioms frontier13T3_entry
#print axioms frontier13T3_protected
#print axioms d13Family4Certificate
#print axioms frontier13T4_entry
#print axioms frontier13T4_protected
#print axioms frontier13T6_entry
#print axioms frontier13T6_protected

-- W2-CG: final D-family certificates and entries for T5, T8-T13.

def d13Family5Table : Array (Array (Fin 23)) := #[
  #[2, 4, 6, 3, 3, 8, 7, 7, 7, 10, 7, 12, 7, 14, 20, 14, 3, 14, 3, 14, 20, 14, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[5, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 15, 15, 15, 3, 15, 3, 15, 15, 15, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 16, 16, 16, 3, 16, 3, 16, 16, 16, 3],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 15, 15, 15, 3, 15, 3, 15, 15, 15, 3],
  #[9, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 15, 15, 15, 3, 15, 3, 15, 15, 15, 3],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 15, 15, 15, 3, 15, 3, 15, 15, 15, 3],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 17, 17, 17, 3, 17, 3, 17, 17, 17, 3],
  #[11, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 15, 15, 15, 3, 15, 3, 15, 15, 15, 3],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 18, 18, 18, 3, 18, 3, 18, 18, 18, 3],
  #[7, 3, 7, 3, 13, 7, 7, 7, 7, 7, 7, 7, 7, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 19, 19, 19, 3, 19, 3, 19, 19, 19, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 13, 13, 13, 3, 13, 3, 13, 13, 13, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 13, 13, 13, 3, 13, 3, 13, 13, 13, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 13, 21, 13, 3, 13, 3, 13, 21, 13, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 22, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 19, 19, 19, 19, 19, 3, 19, 19, 19, 3],
  #[15, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 13, 13, 13, 3, 13, 3, 13, 13, 13, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 19, 19, 19, 22, 19, 3, 19, 19, 19, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 22, 22, 22, 22, 22, 3, 22, 22, 22, 3]
]
def d13Family5Op (x y : Fin 23) : Fin 23 := (d13Family5Table[x.val]!)[y.val]!
def d13Family5HeadMask : Array Nat := #[0, 0, 0, 7249928, 0, 0, 0, 128, 0, 0, 0, 0, 0, 532480, 0, 8192, 0, 8192, 2097152, 4718592, 0, 524288, 4718592]
def d13Family5ArgMask : Array Nat := #[0, 0, 1, 8388607, 2, 1, 4, 8165, 32, 5, 512, 513, 2048, 3861045, 2793472, 3858981, 3858434, 3858437, 3858945, 3926581, 1064960, 3858437, 3924485]
abbrev d13Family5HeadRel (x y : Fin 23) : Prop := (d13Family5HeadMask[x.val]!).testBit y.val = true
abbrev d13Family5ArgRel (x y : Fin 23) : Prop := (d13Family5ArgMask[x.val]!).testBit y.val = true
abbrev d13Family5Bad (x : Fin 23) : Prop := (8 : Nat).testBit x.val = true
abbrev d13Family5Accept (x : Fin 23) : Prop := (8126455 : Nat).testBit x.val = true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d13Family5Certificate : ObservationCertificate (Fin 23) where
  s0 := 0
  h0 := 1
  op := d13Family5Op
  headRel := d13Family5HeadRel
  argRel := d13Family5ArgRel
  bad := d13Family5Bad
  accept := d13Family5Accept
  root := by decide
  headLeft := by decide
  argLast := by decide
  argEarlier := by decide
  applied := by decide
  badLeft := by decide
  headClosed := by decide
  argClosed := by decide
  disjoint := by decide

def frontier13T5 : Template := (.app (.app (.app .s (.app .s .s)) .s) (.app (.app .s (.app (.app .s (.app (.app .s (.app .s .s)) .s)) .s)) (.app .s (.hole 0))))
def frontier13T5Entry : Template := (.app (.app (.app .s (.app .s .s)) .s) (.app (.app .s (.app (.app .s (.app (.app .s (.app .s .s)) .s)) .s)) (.app .s (.hole 0))))
theorem frontier13T5_entry : SymbolicSteps frontier13T5 frontier13T5Entry := by
  exact (SymbolicSteps.refl _)
theorem frontier13T5_protected : PermanentlyProtected frontier13T5 := by
  apply permanently_protected_predecessor frontier13T5_entry
  apply observation_certificate_sound d13Family5Certificate
  change d13Family5Accept (symbolicEval 0 1 d13Family5Op frontier13T5Entry)
  decide

def d13Family8Table : Array (Array (Fin 24)) := #[
  #[2, 4, 6, 3, 3, 8, 7, 7, 7, 10, 7, 12, 7, 14, 21, 14, 3, 14, 14, 3, 14, 21, 14, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[5, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 15, 15, 15, 3, 15, 15, 3, 15, 15, 15, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 16, 16, 16, 3, 16, 16, 3, 16, 16, 16, 3],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 15, 15, 15, 3, 15, 15, 3, 15, 15, 15, 3],
  #[9, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 15, 15, 15, 3, 15, 15, 3, 15, 15, 15, 3],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 15, 15, 15, 3, 15, 15, 3, 15, 15, 15, 3],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 17, 17, 17, 3, 17, 17, 3, 17, 17, 17, 3],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 11, 7, 7, 18, 18, 18, 3, 18, 18, 3, 18, 18, 18, 3],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 19, 19, 19, 3, 19, 19, 3, 19, 19, 19, 3],
  #[7, 3, 7, 3, 13, 7, 7, 7, 7, 7, 7, 7, 7, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 20, 20, 20, 3, 20, 20, 3, 20, 20, 20, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 13, 13, 13, 3, 13, 13, 3, 13, 13, 13, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 13, 13, 13, 3, 13, 13, 3, 13, 13, 13, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 13, 13, 13, 3, 13, 22, 3, 13, 13, 13, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 13, 13, 13, 3, 13, 13, 3, 13, 13, 13, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 23, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 20, 20, 20, 20, 20, 20, 3, 20, 20, 20, 3],
  #[15, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 13, 13, 13, 3, 13, 13, 3, 13, 13, 13, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 20, 20, 20, 23, 20, 20, 3, 20, 20, 20, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 23, 23, 23, 23, 23, 23, 3, 23, 23, 23, 3]
]
def d13Family8Op (x y : Fin 24) : Fin 24 := (d13Family8Table[x.val]!)[y.val]!
def d13Family8HeadMask : Array Nat := #[0, 0, 0, 14327816, 0, 0, 0, 2176, 0, 0, 0, 0, 0, 1056768, 0, 8192, 0, 8192, 0, 4194304, 9437184, 0, 1048576, 9437184]
def d13Family8ArgMask : Array Nat := #[0, 0, 1, 16777215, 2, 1, 4, 8165, 32, 5, 512, 1536, 2048, 7793205, 5677056, 7790629, 7790594, 7790597, 7791104, 7792128, 7858741, 2113536, 7790597, 7857669]
abbrev d13Family8HeadRel (x y : Fin 24) : Prop := (d13Family8HeadMask[x.val]!).testBit y.val = true
abbrev d13Family8ArgRel (x y : Fin 24) : Prop := (d13Family8ArgMask[x.val]!).testBit y.val = true
abbrev d13Family8Bad (x : Fin 24) : Prop := (8 : Nat).testBit x.val = true
abbrev d13Family8Accept (x : Fin 24) : Prop := (16252919 : Nat).testBit x.val = true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d13Family8Certificate : ObservationCertificate (Fin 24) where
  s0 := 0
  h0 := 1
  op := d13Family8Op
  headRel := d13Family8HeadRel
  argRel := d13Family8ArgRel
  bad := d13Family8Bad
  accept := d13Family8Accept
  root := by decide
  headLeft := by decide
  argLast := by decide
  argEarlier := by decide
  applied := by decide
  badLeft := by decide
  headClosed := by decide
  argClosed := by decide
  disjoint := by decide

def frontier13T8 : Template := (.app (.app (.app .s (.app .s .s)) .s) (.app (.app .s (.app (.app (.app (.app .s .s) .s) (.app .s .s)) .s)) (.app .s (.hole 0))))
def frontier13T8Entry : Template := (.app (.app (.app .s (.app .s .s)) .s) (.app (.app .s (.app (.app .s (.app (.app .s (.app .s .s)) .s)) (.app .s (.app (.app .s (.app .s .s)) .s)))) (.app .s (.hole 0))))
theorem frontier13T8_entry : SymbolicSteps frontier13T8 frontier13T8Entry := by
  exact (SymbolicSteps.next (SymbolicStep.right _ (SymbolicStep.left _ (SymbolicStep.right _ (SymbolicStep.left _ (SymbolicStep.root _ _ _))))) (SymbolicSteps.next (SymbolicStep.right _ (SymbolicStep.left _ (SymbolicStep.right _ (SymbolicStep.root _ _ _)))) (SymbolicSteps.next (SymbolicStep.right _ (SymbolicStep.left _ (SymbolicStep.right _ (SymbolicStep.root _ _ _)))) (SymbolicSteps.refl _))))
theorem frontier13T8_protected : PermanentlyProtected frontier13T8 := by
  apply permanently_protected_predecessor frontier13T8_entry
  apply observation_certificate_sound d13Family8Certificate
  change d13Family8Accept (symbolicEval 0 1 d13Family8Op frontier13T8Entry)
  decide

def frontier13T9 : Template := (.app (.app (.app .s (.app .s .s)) .s) (.app (.app .s (.app (.app (.app (.app .s (.app .s .s)) .s) .s) .s)) (.app .s (.hole 0))))
def frontier13T9Entry : Template := (.app (.app (.app .s (.app .s .s)) .s) (.app (.app .s (.app (.app .s (.app (.app .s (.app .s .s)) .s)) (.app .s (.app (.app .s (.app .s .s)) .s)))) (.app .s (.hole 0))))
theorem frontier13T9_entry : SymbolicSteps frontier13T9 frontier13T9Entry := by
  exact (SymbolicSteps.next (SymbolicStep.right _ (SymbolicStep.left _ (SymbolicStep.right _ (SymbolicStep.left _ (SymbolicStep.root _ _ _))))) (SymbolicSteps.next (SymbolicStep.right _ (SymbolicStep.left _ (SymbolicStep.right _ (SymbolicStep.left _ (SymbolicStep.root _ _ _))))) (SymbolicSteps.next (SymbolicStep.right _ (SymbolicStep.left _ (SymbolicStep.right _ (SymbolicStep.root _ _ _)))) (SymbolicSteps.next (SymbolicStep.right _ (SymbolicStep.left _ (SymbolicStep.right _ (SymbolicStep.root _ _ _)))) (SymbolicSteps.refl _)))))
theorem frontier13T9_protected : PermanentlyProtected frontier13T9 := by
  apply permanently_protected_predecessor frontier13T9_entry
  apply observation_certificate_sound d13Family8Certificate
  change d13Family8Accept (symbolicEval 0 1 d13Family8Op frontier13T9Entry)
  decide

def d13Family10Table : Array (Array (Fin 23)) := #[
  #[2, 4, 6, 3, 3, 8, 7, 7, 7, 11, 12, 7, 7, 14, 20, 14, 3, 14, 3, 14, 20, 14, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[5, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 15, 15, 15, 3, 15, 3, 15, 15, 15, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 16, 16, 16, 3, 16, 3, 16, 16, 16, 3],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 17, 17, 17, 3, 17, 3, 17, 17, 17, 3],
  #[9, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 15, 15, 15, 3, 15, 3, 15, 15, 15, 3],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[10, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 15, 15, 15, 3, 15, 3, 15, 15, 15, 3],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 15, 15, 15, 3, 15, 3, 15, 15, 15, 3],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 18, 18, 18, 3, 18, 3, 18, 18, 18, 3],
  #[7, 3, 7, 3, 3, 7, 7, 7, 7, 7, 7, 7, 7, 15, 15, 15, 3, 15, 3, 15, 15, 15, 3],
  #[7, 3, 7, 3, 13, 7, 7, 7, 7, 7, 7, 7, 7, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 19, 19, 19, 3, 19, 3, 19, 19, 19, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 13, 13, 13, 3, 13, 3, 13, 13, 13, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 13, 13, 13, 3, 13, 3, 13, 13, 13, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 13, 21, 13, 3, 13, 3, 13, 21, 13, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 22, 3, 3, 3, 3, 3, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 19, 19, 19, 19, 19, 3, 19, 19, 19, 3],
  #[15, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 13, 13, 13, 3, 13, 3, 13, 13, 13, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 19, 19, 19, 22, 19, 3, 19, 19, 19, 3],
  #[3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 22, 22, 22, 22, 22, 3, 22, 22, 22, 3]
]
def d13Family10Op (x y : Fin 23) : Fin 23 := (d13Family10Table[x.val]!)[y.val]!
def d13Family10HeadMask : Array Nat := #[0, 0, 0, 7249928, 0, 0, 0, 128, 0, 0, 0, 0, 0, 532480, 0, 8192, 0, 8192, 2097152, 4718592, 0, 524288, 4718592]
def d13Family10ArgMask : Array Nat := #[0, 0, 1, 8388607, 2, 1, 4, 8165, 32, 5, 33, 512, 1024, 3860021, 2793472, 3858981, 3858434, 3858433, 3858465, 3925557, 1064960, 3858433, 3924001]
abbrev d13Family10HeadRel (x y : Fin 23) : Prop := (d13Family10HeadMask[x.val]!).testBit y.val = true
abbrev d13Family10ArgRel (x y : Fin 23) : Prop := (d13Family10ArgMask[x.val]!).testBit y.val = true
abbrev d13Family10Bad (x : Fin 23) : Prop := (8 : Nat).testBit x.val = true
abbrev d13Family10Accept (x : Fin 23) : Prop := (8126455 : Nat).testBit x.val = true
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def d13Family10Certificate : ObservationCertificate (Fin 23) where
  s0 := 0
  h0 := 1
  op := d13Family10Op
  headRel := d13Family10HeadRel
  argRel := d13Family10ArgRel
  bad := d13Family10Bad
  accept := d13Family10Accept
  root := by decide
  headLeft := by decide
  argLast := by decide
  argEarlier := by decide
  applied := by decide
  badLeft := by decide
  headClosed := by decide
  argClosed := by decide
  disjoint := by decide

def frontier13T10 : Template := (.app (.app (.app .s (.app .s .s)) (.app .s .s)) (.app (.app .s (.app (.app .s (.app (.app .s .s) .s)) .s)) (.app .s (.hole 0))))
def frontier13T10Entry : Template := (.app (.app (.app .s .s) (.app (.app .s (.app (.app .s (.app (.app .s .s) .s)) .s)) (.app .s (.hole 0)))) (.app (.app .s .s) (.app (.app .s (.app (.app .s (.app (.app .s .s) .s)) .s)) (.app .s (.hole 0)))))
theorem frontier13T10_entry : SymbolicSteps frontier13T10 frontier13T10Entry := by
  exact (SymbolicSteps.next (SymbolicStep.root _ _ _) (SymbolicSteps.refl _))
theorem frontier13T10_protected : PermanentlyProtected frontier13T10 := by
  apply permanently_protected_predecessor frontier13T10_entry
  apply observation_certificate_sound d13Family10Certificate
  change d13Family10Accept (symbolicEval 0 1 d13Family10Op frontier13T10Entry)
  decide

def frontier13T11 : Template := (.app (.app (.app (.app .s .s) .s) (.app .s .s)) (.app (.app .s (.app (.app .s (.app (.app .s .s) .s)) .s)) (.app .s (.hole 0))))
def frontier13T11Entry : Template := (.app (.app (.app .s .s) (.app (.app .s (.app (.app .s (.app (.app .s .s) .s)) .s)) (.app .s (.hole 0)))) (.app (.app .s (.app .s .s)) (.app (.app .s (.app (.app .s (.app (.app .s .s) .s)) .s)) (.app .s (.hole 0)))))
theorem frontier13T11_entry : SymbolicSteps frontier13T11 frontier13T11Entry := by
  exact (SymbolicSteps.next (SymbolicStep.left _ (SymbolicStep.root _ _ _)) (SymbolicSteps.next (SymbolicStep.root _ _ _) (SymbolicSteps.refl _)))
theorem frontier13T11_protected : PermanentlyProtected frontier13T11 := by
  apply permanently_protected_predecessor frontier13T11_entry
  apply observation_certificate_sound d13Family10Certificate
  change d13Family10Accept (symbolicEval 0 1 d13Family10Op frontier13T11Entry)
  decide

def frontier13T12 : Template := (.app (.app (.app (.app .s (.app .s .s)) .s) .s) (.app (.app .s (.app (.app .s (.app (.app .s .s) .s)) .s)) (.app .s (.hole 0))))
def frontier13T12Entry : Template := (.app (.app (.app .s .s) (.app (.app .s (.app (.app .s (.app (.app .s .s) .s)) .s)) (.app .s (.hole 0)))) (.app (.app .s (.app .s .s)) (.app (.app .s (.app (.app .s (.app (.app .s .s) .s)) .s)) (.app .s (.hole 0)))))
theorem frontier13T12_entry : SymbolicSteps frontier13T12 frontier13T12Entry := by
  exact (SymbolicSteps.next (SymbolicStep.left _ (SymbolicStep.root _ _ _)) (SymbolicSteps.next (SymbolicStep.left _ (SymbolicStep.root _ _ _)) (SymbolicSteps.next (SymbolicStep.root _ _ _) (SymbolicSteps.refl _))))
theorem frontier13T12_protected : PermanentlyProtected frontier13T12 := by
  apply permanently_protected_predecessor frontier13T12_entry
  apply observation_certificate_sound d13Family10Certificate
  change d13Family10Accept (symbolicEval 0 1 d13Family10Op frontier13T12Entry)
  decide

def frontier13T13 : Template := (.app (.app (.app (.app .s .s) .s) (.app .s (.app (.app .s (.app (.app .s (.app (.app .s .s) .s)) .s)) (.app .s (.hole 0))))) .s)
def frontier13T13Entry : Template := (.app (.app (.app (.app .s (.app (.app .s (.app (.app .s .s) .s)) .s)) (.app .s (.hole 0))) (.app (.app .s (.app .s (.app (.app .s (.app (.app .s (.app (.app .s .s) .s)) .s)) (.app .s (.hole 0))))) .s)) (.app .s (.app (.app .s (.app .s (.app (.app .s (.app (.app .s (.app (.app .s .s) .s)) .s)) (.app .s (.hole 0))))) .s)))
theorem frontier13T13_entry : SymbolicSteps frontier13T13 frontier13T13Entry := by
  exact (SymbolicSteps.next (SymbolicStep.left _ (SymbolicStep.root _ _ _)) (SymbolicSteps.next (SymbolicStep.root _ _ _) (SymbolicSteps.next (SymbolicStep.root _ _ _) (SymbolicSteps.refl _))))
theorem frontier13T13_protected : PermanentlyProtected frontier13T13 := by
  apply permanently_protected_predecessor frontier13T13_entry
  apply observation_certificate_sound d13Family10Certificate
  change d13Family10Accept (symbolicEval 0 1 d13Family10Op frontier13T13Entry)
  decide

#print axioms d13Family5Certificate
#print axioms frontier13T5_entry
#print axioms frontier13T5_protected
#print axioms d13Family8Certificate
#print axioms frontier13T8_entry
#print axioms frontier13T8_protected
#print axioms frontier13T9_entry
#print axioms frontier13T9_protected
#print axioms d13Family10Certificate
#print axioms frontier13T10_entry
#print axioms frontier13T10_protected
#print axioms frontier13T11_entry
#print axioms frontier13T11_protected
#print axioms frontier13T12_entry
#print axioms frontier13T12_protected
#print axioms frontier13T13_entry
#print axioms frontier13T13_protected

end Lemora.PureS
