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

theorem normal_leaf : Normal s := by
  intro u h
  cases h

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

#print axioms normal_args_root_unique
#print axioms zconfig_step_closed
#print axioms zconfig_has_step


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
def exclusionPairMask : Array Nat := #[0, 0, 0, 225534024649547784, 0, 0, 0, 0, 0, 0, 0, 2304, 0, 900719925474107520, 278528, 2214625280, 0, 0, 0, 0, 0, 70869090304, 0, 12582912, 0, 0, 0, 0, 0, 18014399046354432, 1107296256, 2147483648, 0, 0, 0, 0, 0, 141733920768, 0, 824633720832, 1099645845504, 2199291691008, 0, 0, 0, 43980465111040, 70368745226240, 158329674399744, 281474976710656, 562958543355904, 0, 0, 0, 9007199254740992, 0, 576460752303423488, 72057594037927936, 144115188075855872, 0, 0]
abbrev exclusionRel (x y : Fin 60) : Prop := (exclusionPairMask[x.val]!).testBit y.val = true
abbrev exclusionAccept (x : Fin 60) : Prop := (225179981368524800 : Nat).testBit x.val = true
def exclusionGProjection : Array (Fin 26) := #[0, 1, 2, 3, 4, 5, 6, 1, 5, 4, 4, 5, 7, 1, 8, 9, 10, 11, 8, 12, 13, 14, 7, 7, 15, 16, 9, 17, 18, 4, 16, 19, 10, 20, 21, 22, 14, 10, 15, 15, 17, 18, 16, 23, 24, 23, 13, 24, 25, 20, 1, 4, 1, 3, 4, 1, 3, 3, 1, 1]
def exclusionProject (x : Fin 60) : Fin 26 := exclusionGProjection[x.val]!

/-- General abstract forward invariant: no assumption of safety or exactness
    of the finite relation is necessary to exclude a target language. -/
structure SymbolicForwardCertificate (Q : Type) where
  s0 : Q
  h0 : Q
  op : Q → Q → Q
  rel : Q → Q → Prop
  accept : Q → Prop
  root : ∀ x y z, rel (op (op (op s0 x) y) z) (op (op x z) (op y z))
  left : ∀ a b r, rel a b → rel (op a r) (op b r)
  right : ∀ a b l, rel a b → rel (op l a) (op l b)
  closed : ∀ a b, rel a b → accept a → accept b

theorem forward_certificate_step {Q : Type} (c : SymbolicForwardCertificate Q)
    {t u : Template} (hs : SymbolicStep t u) :
    c.rel (symbolicEval c.s0 c.h0 c.op t) (symbolicEval c.s0 c.h0 c.op u) := by
  induction hs with
  | root x y z => exact c.root _ _ _
  | left r h ih => exact c.left _ _ _ ih
  | right l h ih => exact c.right _ _ _ ih

theorem forward_certificate_steps {Q : Type} (c : SymbolicForwardCertificate Q)
    {t u : Template} (hs : SymbolicSteps t u)
    (ht : c.accept (symbolicEval c.s0 c.h0 c.op t)) :
    c.accept (symbolicEval c.s0 c.h0 c.op u) := by
  induction hs with
  | refl _ => exact ht
  | next hstep hrest ih => exact ih (c.closed _ _ (forward_certificate_step c hstep) ht)

theorem symbolic_eval_hom {Q R : Type} (s h : Q) (op : Q → Q → Q)
    (s' h' : R) (op' : R → R → R) (f : Q → R)
    (hs : f s = s') (hh : f h = h')
    (hop : ∀ x y, f (op x y) = op' (f x) (f y)) (t : Template) :
    f (symbolicEval s h op t) = symbolicEval s' h' op' t := by
  induction t with
  | s => exact hs
  | hole i => exact hh
  | app l r il ir => simp only [symbolicEval, hop, il, ir]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def exclusionCertificate : SymbolicForwardCertificate (Fin 60) where
  s0 := 0
  h0 := 1
  op := exclusionOp
  rel := exclusionRel
  accept := exclusionAccept
  root := by
    intro x
    fin_cases x <;> decide
  left := by
    intro a
    fin_cases a <;> decide
  right := by
    intro a
    fin_cases a <;> decide
  closed := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exclusion_project_op (x y : Fin 60) :
    exclusionProject (exclusionOp x y) =
      gOp (exclusionProject x) (exclusionProject y) := by
  revert y
  fin_cases x <;> decide

theorem exclusion_project_eval (t : Template) :
    exclusionProject (symbolicEval 0 1 exclusionOp t) =
      symbolicEval 0 1 gOp t := by
  exact symbolic_eval_hom 0 1 exclusionOp 0 1 gOp exclusionProject
    (by decide) (by decide) exclusion_project_op t

theorem exclusion_disjoint (x : Fin 60) :
    exclusionAccept x → ¬ gAccept (exclusionProject x) := by
  revert x
  decide

/-- F3 cannot reach the language of the literal minimized G table. -/
theorem f3_no_g_table_descendant {u : Template} (hs : SymbolicSteps f3Seed u) :
    ¬ gAccept (symbolicEval 0 1 gOp u) := by
  have hseed : exclusionAccept (symbolicEval 0 1 exclusionOp f3Seed) := by decide
  have hu := forward_certificate_steps exclusionCertificate hs hseed
  change exclusionAccept (symbolicEval 0 1 exclusionOp u) at hu
  rw [← exclusion_project_eval u]
  exact exclusion_disjoint _ hu

#print axioms forward_certificate_step
#print axioms forward_certificate_steps
#print axioms symbolic_eval_hom
#print axioms exclusionCertificate
#print axioms exclusion_project_op
#print axioms exclusion_project_eval
#print axioms exclusion_disjoint
#print axioms f3_no_g_table_descendant


end Lemora.PureS
