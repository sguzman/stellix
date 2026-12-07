import Foundation

namespace Lemora.PureS

open Term

def b09Y : Term := app (app s s) s

/-- The start of the three-phase protected skeleton, with `w` in its slot. -/
def b09P (w : Term) : Term := app (app (app s s) b09Y) w

/-- The state after the first skeleton contraction. -/
def b09R1 (u v : Term) : Term := app (app s u) (app b09Y v)

/-- The state after the second skeleton contraction. -/
def b09R2 (u v w : Term) : Term :=
  app (app s u) (app (app s v) (app s w))

theorem b09_phase_one (w : Term) : Step (b09P w) (b09R1 w w) := by
  unfold b09P b09R1 b09Y
  exact Step.root s (app (app s s) s) w

theorem b09_phase_two (u v : Term) : Step (b09R1 u v) (b09R2 u v v) := by
  unfold b09R1 b09R2 b09Y
  exact Step.right (app s u) (Step.root s s v)

theorem b09_two_phase_path (w : Term) : Steps (b09P w) (b09R2 w w w) := by
  exact Steps.next (b09_phase_one w)
    (Steps.next (b09_phase_two w w) (Steps.refl _))

/-- A term is normal when it has no contextual S contraction. -/
def B09Normal (t : Term) : Prop := ∀ u, ¬ Step t u

theorem b09_normal_s : B09Normal s := by
  intro u h
  cases h

/-- An application with normal children and fewer than three head arguments
    cannot contract at its root or below. -/
theorem b09_normal_app_of_spine_lt_three {l r : Term}
    (hl : B09Normal l) (hr : B09Normal r)
    (hsp : spine (app l r) < 3) : B09Normal (app l r) := by
  intro u h
  cases h with
  | root x y z => simp [spine] at hsp
  | left r hstep => exact hl _ hstep
  | right l hstep => exact hr _ hstep

theorem b09_normal_y : B09Normal b09Y := by
  apply b09_normal_app_of_spine_lt_three
  · apply b09_normal_app_of_spine_lt_three b09_normal_s b09_normal_s
    decide
  · exact b09_normal_s
  · decide

theorem b09_normal_s_arg {u : Term} (hu : B09Normal u) :
    B09Normal (app s u) := by
  apply b09_normal_app_of_spine_lt_three b09_normal_s hu
  simp [spine]

theorem b09_normal_P_left :
    B09Normal (app (app s s) b09Y) := by
  apply b09_normal_app_of_spine_lt_three
  · exact b09_normal_s_arg b09_normal_s
  · exact b09_normal_y
  · simp [spine]

theorem b09_step_s_arg_inv {u t : Term} (h : Step (app s u) t) :
    ∃ u', Step u u' ∧ t = app s u' := by
  cases h with
  | left r hstep => exact False.elim (b09_normal_s _ hstep)
  | right l hstep => exact ⟨_, hstep, rfl⟩

theorem b09_step_s_two_args_inv {u v t : Term}
    (h : Step (app (app s u) v) t) :
    (∃ u', Step u u' ∧ t = app (app s u') v) ∨
      (∃ v', Step v v' ∧ t = app (app s u) v') := by
  cases h with
  | left r hleft =>
    obtain ⟨u', hu', rfl⟩ := b09_step_s_arg_inv hleft
    exact Or.inl ⟨u', hu', rfl⟩
  | right l hright => exact Or.inr ⟨_, hright, rfl⟩

theorem b09_step_Y_arg_inv {v t : Term} (h : Step (app b09Y v) t) :
    t = app (app s v) (app s v) ∨
      ∃ v', Step v v' ∧ t = app b09Y v' := by
  cases h with
  | root x y z => exact Or.inl rfl
  | left r hleft => exact False.elim (b09_normal_y _ hleft)
  | right l hright => exact Or.inr ⟨_, hright, rfl⟩

theorem b09_step_P_classify {w t : Term} (h : Step (b09P w) t) :
    (∃ w', Step w w' ∧ t = b09P w') ∨ t = b09R1 w w := by
  cases h with
  | root x y z => exact Or.inr rfl
  | left r hleft => exact False.elim (b09_normal_P_left _ hleft)
  | right l hright => exact Or.inl ⟨_, hright, rfl⟩

theorem b09_step_R1_classify {u v t : Term}
    (h : Step (b09R1 u v) t) :
    (∃ u', Step u u' ∧ t = b09R1 u' v) ∨
      (∃ v', Step v v' ∧ t = b09R1 u v') ∨
      t = b09R2 u v v := by
  cases h with
  | left r hleft =>
    obtain ⟨u', hu', rfl⟩ := b09_step_s_arg_inv hleft
    exact Or.inl ⟨u', hu', rfl⟩
  | right l hright =>
    rcases b09_step_Y_arg_inv hright with hroot | ⟨v', hv', rfl⟩
    · exact Or.inr (Or.inr (congrArg (app (app s u)) hroot))
    · exact Or.inr (Or.inl ⟨v', hv', rfl⟩)

theorem b09_step_R2_classify {u v w t : Term}
    (h : Step (b09R2 u v w) t) :
    (∃ u', Step u u' ∧ t = b09R2 u' v w) ∨
      (∃ v', Step v v' ∧ t = b09R2 u v' w) ∨
      (∃ w', Step w w' ∧ t = b09R2 u v w') := by
  unfold b09R2 at h ⊢
  cases h with
  | left r hleft =>
    obtain ⟨u', hu', rfl⟩ := b09_step_s_arg_inv hleft
    exact Or.inl ⟨u', hu', rfl⟩
  | right l hright =>
    rcases b09_step_s_two_args_inv hright with hleft | hright
    · obtain ⟨v', hv', rfl⟩ := hleft
      exact Or.inr (Or.inl ⟨v', hv', rfl⟩)
    · obtain ⟨inner, hinner, rfl⟩ := hright
      obtain ⟨w', hw', rfl⟩ := b09_step_s_arg_inv hinner
      exact Or.inr (Or.inr ⟨w', hw', rfl⟩)

inductive B09Reach (seed : Term) : Term → Prop where
  | phase0 {w : Term} : Steps seed w → B09Reach seed (b09P w)
  | phase1 {u v : Term} : Steps seed u → Steps seed v → B09Reach seed (b09R1 u v)
  | phase2 {u v w : Term} : Steps seed u → Steps seed v → Steps seed w →
      B09Reach seed (b09R2 u v w)

theorem b09_reach_closed_step {seed t u : Term}
    (hclass : B09Reach seed t) (hstep : Step t u) : B09Reach seed u := by
  cases hclass with
  | phase0 hw =>
    rcases b09_step_P_classify hstep with ⟨w', hslot, rfl⟩ | hroot
    · exact B09Reach.phase0
        (steps_trans hw (Steps.next hslot (Steps.refl _)))
    · subst u
      exact B09Reach.phase1 hw hw
  | phase1 hu hv =>
    rcases b09_step_R1_classify hstep with hleft | hright | hroot
    · obtain ⟨u', hslot, rfl⟩ := hleft
      exact B09Reach.phase1
        (steps_trans hu (Steps.next hslot (Steps.refl _))) hv
    · obtain ⟨v', hslot, rfl⟩ := hright
      exact B09Reach.phase1 hu
        (steps_trans hv (Steps.next hslot (Steps.refl _)))
    · subst u
      exact B09Reach.phase2 hu hv hv
  | phase2 hu hv hw =>
    rcases b09_step_R2_classify hstep with hleft | hright | hlast
    · obtain ⟨u', hslot, rfl⟩ := hleft
      exact B09Reach.phase2
        (steps_trans hu (Steps.next hslot (Steps.refl _))) hv hw
    · obtain ⟨v', hslot, rfl⟩ := hright
      exact B09Reach.phase2 hu
        (steps_trans hv (Steps.next hslot (Steps.refl _))) hw
    · obtain ⟨w', hslot, rfl⟩ := hlast
      exact B09Reach.phase2 hu hv
        (steps_trans hw (Steps.next hslot (Steps.refl _)))

theorem b09_reach_closed_steps {seed t u : Term}
    (hclass : B09Reach seed t) (hsteps : Steps t u) : B09Reach seed u := by
  induction hsteps with
  | refl _ => exact hclass
  | next hstep _ ih => exact ih (b09_reach_closed_step hclass hstep)

theorem b09_P_reaches_class {w t : Term} (hsteps : Steps (b09P w) t) :
    B09Reach w t := by
  have hseed : Steps w w := Steps.refl _
  have hstart : B09Reach w (b09P w) := B09Reach.phase0 hseed
  exact b09_reach_closed_steps hstart hsteps

theorem b09_R1_independent {u u' v v' : Term}
    (hu : Steps u u') (hv : Steps v v') :
    Steps (b09R1 u v) (b09R1 u' v') := by
  apply steps_trans
  · unfold b09R1
    exact steps_left (steps_right s hu) (app b09Y v)
  · unfold b09R1
    exact steps_right (app s u') (steps_right b09Y hv)

theorem b09_R2_independent {u u' v v' w w' : Term}
    (hu : Steps u u') (hv : Steps v v') (hw : Steps w w') :
    Steps (b09R2 u v w) (b09R2 u' v' w') := by
  apply steps_trans
  · unfold b09R2
    exact steps_left (steps_right s hu) (app (app s v) (app s w))
  · apply steps_trans
    · exact steps_right (app s u')
        (steps_left (steps_right s hv) (app s w))
    · exact steps_right (app s u')
        (steps_right (app s v') (steps_right s hw))

theorem b09_reach_realizable {seed t : Term} (h : B09Reach seed t) :
    Steps (b09P seed) t := by
  cases h with
  | phase0 hw =>
    simpa [b09P] using
      (steps_right (app (app s s) b09Y) hw)
  | phase1 hu hv =>
    apply steps_trans
    · exact Steps.next (b09_phase_one seed) (Steps.refl _)
    · exact b09_R1_independent hu hv
  | phase2 hu hv hw =>
    apply steps_trans
    · exact b09_two_phase_path seed
    · exact b09_R2_independent hu hv hw

theorem b09_P_reach_iff {seed t : Term} :
    Steps (b09P seed) t ↔ B09Reach seed t := by
  constructor
  · exact b09_P_reaches_class
  · exact b09_reach_realizable

theorem b09_normal_s_two_args {u v : Term}
    (hu : B09Normal u) (hv : B09Normal v) :
    B09Normal (app (app s u) v) := by
  apply b09_normal_app_of_spine_lt_three
  · exact b09_normal_s_arg hu
  · exact hv
  · simp [spine]

theorem b09_normal_R2 {u v w : Term}
    (hu : B09Normal u) (hv : B09Normal v) (hw : B09Normal w) :
    B09Normal (b09R2 u v w) := by
  unfold b09R2
  apply b09_normal_app_of_spine_lt_three
  · exact b09_normal_s_arg hu
  · exact b09_normal_app_of_spine_lt_three
      (b09_normal_s_arg hv) (b09_normal_s_arg hw) (by simp [spine])
  · simp [spine]

theorem b09_step_P_inv {w t : Term} (hw : B09Normal w)
    (h : Step (b09P w) t) : t = b09R1 w w := by
  cases h with
  | root x y z => rfl
  | left r hstep => exact False.elim (b09_normal_P_left _ hstep)
  | right l hstep => exact False.elim (hw _ hstep)

theorem b09_step_R1_inv {u v t : Term}
    (hu : B09Normal u) (hv : B09Normal v)
    (h : Step (b09R1 u v) t) : t = b09R2 u v v := by
  cases h with
  | left r hstep => exact False.elim (b09_normal_s_arg hu _ hstep)
  | right l hstep =>
    cases hstep with
    | root x y z => rfl
    | left r hleft => exact False.elim (b09_normal_y _ hleft)
    | right l hright => exact False.elim (hv _ hright)

theorem b09_phase_shape_step_closed {w a b : Term}
    (hw : B09Normal w)
    (hstep : Step a b)
    (ha : a = b09P w ∨ a = b09R1 w w ∨ a = b09R2 w w w) :
    b = b09P w ∨ b = b09R1 w w ∨ b = b09R2 w w w := by
  rcases ha with hp | hr | hnormal
  · subst a
    have hb := b09_step_P_inv hw hstep
    exact Or.inr (Or.inl hb)
  · subst a
    have hb := b09_step_R1_inv hw hw hstep
    exact Or.inr (Or.inr hb)
  · subst a
    exact False.elim (b09_normal_R2 hw hw hw b hstep)

theorem b09_phase_shape_steps_closed {w a b : Term}
    (hw : B09Normal w) (hsteps : Steps a b)
    (ha : a = b09P w ∨ a = b09R1 w w ∨ a = b09R2 w w w) :
    b = b09P w ∨ b = b09R1 w w ∨ b = b09R2 w w w := by
  induction hsteps with
  | refl _ => exact ha
  | next hstep _ ih => exact ih (b09_phase_shape_step_closed hw hstep ha)

theorem b09_P_reachable_shapes {w t : Term} (hw : B09Normal w)
    (hsteps : Steps (b09P w) t) :
    t = b09P w ∨ t = b09R1 w w ∨ t = b09R2 w w w := by
  exact b09_phase_shape_steps_closed hw hsteps (Or.inl rfl)

theorem b09_steps_from_normal_eq {t u : Term}
    (hn : B09Normal t) (h : Steps t u) : t = u := by
  induction h with
  | refl _ => rfl
  | next hstep _ _ => exact False.elim (hn _ hstep)

/-- Exact future-state semantics for one fixed bottom-up algebra. -/
def b09FutureStates {Q : Type} (s0 : Q) (op : Q → Q → Q) (t : Term) : Set Q :=
  {q | ∃ u, Steps t u ∧ eval s0 op u = q}

noncomputable def b09FutureFinset {Q : Type} [Fintype Q] [DecidableEq Q]
    (s0 : Q) (op : Q → Q → Q) (t : Term) : Finset Q := by
  classical
  exact Finset.univ.filter (fun q => q ∈ b09FutureStates s0 op t)

theorem b09_mem_future_finset {Q : Type} [Fintype Q] [DecidableEq Q]
    (s0 : Q) (op : Q → Q → Q) (t : Term) (q : Q) :
    q ∈ b09FutureFinset s0 op t ↔ q ∈ b09FutureStates s0 op t := by
  classical
  simp [b09FutureFinset]

def b09A {Q : Type} (s0 : Q) (op : Q → Q → Q) (q : Q) : Q :=
  op (op (op s0 s0) (op (op s0 s0) s0)) q

def b09B {Q : Type} (s0 : Q) (op : Q → Q → Q) (q r : Q) : Q :=
  op (op s0 q) (op (op (op s0 s0) s0) r)

def b09C {Q : Type} (s0 : Q) (op : Q → Q → Q) (q r t : Q) : Q :=
  op (op s0 q) (op (op s0 r) (op s0 t))

def b09SummaryA {Q : Type} (s0 : Q) (op : Q → Q → Q) (A : Set Q) : Set Q :=
  {q | ∃ x, x ∈ A ∧ q = b09A s0 op x}

def b09SummaryB {Q : Type} (s0 : Q) (op : Q → Q → Q)
    (A B : Set Q) : Set Q :=
  {q | ∃ x, x ∈ A ∧ ∃ y, y ∈ B ∧ q = b09B s0 op x y}

def b09SummaryC {Q : Type} (s0 : Q) (op : Q → Q → Q)
    (A B C : Set Q) : Set Q :=
  {q | ∃ x, x ∈ A ∧ ∃ y, y ∈ B ∧ ∃ z, z ∈ C ∧ q = b09C s0 op x y z}

theorem b09_eval_P {Q : Type} (s0 : Q) (op : Q → Q → Q) (w : Term) :
    eval s0 op (b09P w) = b09A s0 op (eval s0 op w) := by
  rfl

theorem b09_eval_R1 {Q : Type} (s0 : Q) (op : Q → Q → Q)
    (u v : Term) :
    eval s0 op (b09R1 u v) = b09B s0 op (eval s0 op u) (eval s0 op v) := by
  rfl

theorem b09_eval_R2_formula {Q : Type} (s0 : Q) (op : Q → Q → Q)
    (u v w : Term) :
    eval s0 op (b09R2 u v w) =
      b09C s0 op (eval s0 op u) (eval s0 op v) (eval s0 op w) := by
  rfl

theorem b09_P_future_formula {Q : Type} (s0 : Q) (op : Q → Q → Q)
    (seed : Term) (q : Q) :
    q ∈ b09FutureStates s0 op (b09P seed) ↔
      (∃ w, Steps seed w ∧ q = b09A s0 op (eval s0 op w)) ∨
      (∃ u v, Steps seed u ∧ Steps seed v ∧
        q = b09B s0 op (eval s0 op u) (eval s0 op v)) ∨
      (∃ u v w, Steps seed u ∧ Steps seed v ∧ Steps seed w ∧
        q = b09C s0 op (eval s0 op u) (eval s0 op v) (eval s0 op w)) := by
  constructor
  · rintro ⟨t, hsteps, heval⟩
    have hclass := b09_P_reaches_class hsteps
    cases hclass with
    | phase0 hw =>
      exact Or.inl ⟨_, hw, by rw [← b09_eval_P]; exact heval.symm⟩
    | phase1 hu hv =>
      exact Or.inr (Or.inl ⟨_, _, hu, hv, by rw [← b09_eval_R1]; exact heval.symm⟩)
    | phase2 hu hv hw =>
      exact Or.inr (Or.inr ⟨_, _, _, hu, hv, hw,
        by rw [← b09_eval_R2_formula]; exact heval.symm⟩)
  · rintro (⟨w, hw, hq⟩ | ⟨u, v, hu, hv, hq⟩ | ⟨u, v, w, hu, hv, hw, hq⟩)
    · exact ⟨b09P w, b09_reach_realizable (B09Reach.phase0 hw), by
        rw [b09_eval_P, hq]⟩
    · exact ⟨b09R1 u v, b09_reach_realizable (B09Reach.phase1 hu hv), by
        rw [b09_eval_R1, hq]⟩
    · exact ⟨b09R2 u v w, b09_reach_realizable (B09Reach.phase2 hu hv hw), by
        rw [b09_eval_R2_formula, hq]⟩

theorem b09_P_future_summary {Q : Type} (s0 : Q) (op : Q → Q → Q)
    (seed : Term) :
    b09FutureStates s0 op (b09P seed) =
      b09SummaryA s0 op (b09FutureStates s0 op seed) ∪
        (b09SummaryB s0 op (b09FutureStates s0 op seed)
          (b09FutureStates s0 op seed) ∪
         b09SummaryC s0 op (b09FutureStates s0 op seed)
          (b09FutureStates s0 op seed) (b09FutureStates s0 op seed)) := by
  ext q
  rw [b09_P_future_formula]
  constructor
  · rintro (⟨w, hw, hq⟩ | hrest)
    · apply Or.inl
      refine ⟨eval s0 op w, ⟨w, hw, rfl⟩, hq⟩
    · rcases hrest with ⟨u, v, hu, hv, hq⟩ | ⟨u, v, w, hu, hv, hw, hq⟩
      · apply Or.inr (Or.inl ?_)
        exact ⟨eval s0 op u, ⟨u, hu, rfl⟩,
          eval s0 op v, ⟨v, hv, rfl⟩, hq⟩
      · apply Or.inr (Or.inr ?_)
        exact ⟨eval s0 op u, ⟨u, hu, rfl⟩,
          eval s0 op v, ⟨v, hv, rfl⟩,
          eval s0 op w, ⟨w, hw, rfl⟩, hq⟩
  · rintro (⟨x, hx, hq⟩ | hrest)
    · rcases hx with ⟨w, hw, rfl⟩
      exact Or.inl ⟨w, hw, hq⟩
    · rcases hrest with ⟨x, hx, y, hy, hq⟩ | ⟨x, hx, y, hy, z, hz, hq⟩
      · rcases hx with ⟨u, hu, rfl⟩
        rcases hy with ⟨v, hv, rfl⟩
        exact Or.inr (Or.inl ⟨u, v, hu, hv, hq⟩)
      · rcases hx with ⟨u, hu, rfl⟩
        rcases hy with ⟨v, hv, rfl⟩
        rcases hz with ⟨w, hw, rfl⟩
        exact Or.inr (Or.inr ⟨u, v, w, hu, hv, hw, hq⟩)

inductive B09Domain (D : Term → Prop) : Term → Prop where
  | base {t : Term} : D t → B09Domain D t
  | phase0 {w : Term} : D w → B09Domain D (b09P w)
  | phase1 {u v : Term} : D u → D v → B09Domain D (b09R1 u v)
  | phase2 {u v w : Term} : D u → D v → D w → B09Domain D (b09R2 u v w)

theorem b09_domain_step_closed (D : Term → Prop)
    (hD : ∀ {t u : Term}, D t → Step t u → D u)
    {t u : Term} (ht : B09Domain D t) (hstep : Step t u) : B09Domain D u := by
  cases ht with
  | base hd => exact B09Domain.base (hD hd hstep)
  | phase0 hd =>
    rcases b09_step_P_classify hstep with ⟨w, hslot, rfl⟩ | hroot
    · exact B09Domain.phase0 (hD hd hslot)
    · subst u
      exact B09Domain.phase1 hd hd
  | phase1 hu hv =>
    rcases b09_step_R1_classify hstep with hleft | hright | hroot
    · obtain ⟨u', hslot, rfl⟩ := hleft
      exact B09Domain.phase1 (hD hu hslot) hv
    · obtain ⟨v', hslot, rfl⟩ := hright
      exact B09Domain.phase1 hu (hD hv hslot)
    · subst u
      exact B09Domain.phase2 hu hv hv
  | phase2 hu hv hw =>
    rcases b09_step_R2_classify hstep with hleft | hright | hlast
    · obtain ⟨u', hslot, rfl⟩ := hleft
      exact B09Domain.phase2 (hD hu hslot) hv hw
    · obtain ⟨v', hslot, rfl⟩ := hright
      exact B09Domain.phase2 hu (hD hv hslot) hw
    · obtain ⟨w', hslot, rfl⟩ := hlast
      exact B09Domain.phase2 hu hv (hD hw hslot)

inductive B09R1Reach (u v : Term) : Term → Prop where
  | phase1 {u' v' : Term} : Steps u u' → Steps v v' →
      B09R1Reach u v (b09R1 u' v')
  | phase2 {u' v' w' : Term} : Steps u u' → Steps v v' → Steps v w' →
      B09R1Reach u v (b09R2 u' v' w')

theorem b09_R1_reach_closed_step {u v t t' : Term}
    (hclass : B09R1Reach u v t) (hstep : Step t t') : B09R1Reach u v t' := by
  cases hclass with
  | phase1 hu hv =>
    rcases b09_step_R1_classify hstep with hleft | hright | hroot
    · obtain ⟨u', hslot, rfl⟩ := hleft
      exact B09R1Reach.phase1
        (steps_trans hu (Steps.next hslot (Steps.refl _))) hv
    · obtain ⟨v', hslot, rfl⟩ := hright
      exact B09R1Reach.phase1 hu
        (steps_trans hv (Steps.next hslot (Steps.refl _)))
    · subst t'
      exact B09R1Reach.phase2 hu hv hv
  | phase2 hu hv hw =>
    rcases b09_step_R2_classify hstep with hleft | hright | hlast
    · obtain ⟨u', hslot, rfl⟩ := hleft
      exact B09R1Reach.phase2
        (steps_trans hu (Steps.next hslot (Steps.refl _))) hv hw
    · obtain ⟨v', hslot, rfl⟩ := hright
      exact B09R1Reach.phase2 hu
        (steps_trans hv (Steps.next hslot (Steps.refl _))) hw
    · obtain ⟨w', hslot, rfl⟩ := hlast
      exact B09R1Reach.phase2 hu hv
        (steps_trans hw (Steps.next hslot (Steps.refl _)))

theorem b09_R1_reach_closed_steps {u v t t' : Term}
    (hclass : B09R1Reach u v t) (hsteps : Steps t t') :
    B09R1Reach u v t' := by
  induction hsteps with
  | refl _ => exact hclass
  | next hstep _ ih => exact ih (b09_R1_reach_closed_step hclass hstep)

theorem b09_R1_reaches_class {u v t : Term}
    (hsteps : Steps (b09R1 u v) t) : B09R1Reach u v t := by
  exact b09_R1_reach_closed_steps (B09R1Reach.phase1 (Steps.refl _) (Steps.refl _)) hsteps

theorem b09_R1_reach_realizable {u v t : Term} (h : B09R1Reach u v t) :
    Steps (b09R1 u v) t := by
  cases h with
  | phase1 hu hv => exact b09_R1_independent hu hv
  | phase2 hu hv hw =>
    apply steps_trans
    · exact Steps.next (b09_phase_two u v) (Steps.refl _)
    · exact b09_R2_independent hu hv hw

theorem b09_R1_reach_iff {u v t : Term} :
    Steps (b09R1 u v) t ↔ B09R1Reach u v t := by
  constructor
  · exact b09_R1_reaches_class
  · exact b09_R1_reach_realizable

theorem b09_R1_future_formula {Q : Type} (s0 : Q) (op : Q → Q → Q)
    (u v : Term) (q : Q) :
    q ∈ b09FutureStates s0 op (b09R1 u v) ↔
      (∃ u' v', Steps u u' ∧ Steps v v' ∧
        q = b09B s0 op (eval s0 op u') (eval s0 op v')) ∨
      (∃ u' v' w', Steps u u' ∧ Steps v v' ∧ Steps v w' ∧
        q = b09C s0 op (eval s0 op u') (eval s0 op v') (eval s0 op w')) := by
  constructor
  · rintro ⟨t, hsteps, heval⟩
    cases b09_R1_reaches_class hsteps with
    | phase1 hu hv =>
      exact Or.inl ⟨_, _, hu, hv, by rw [← b09_eval_R1]; exact heval.symm⟩
    | phase2 hu hv hw =>
      exact Or.inr ⟨_, _, _, hu, hv, hw,
        by rw [← b09_eval_R2_formula]; exact heval.symm⟩
  · rintro (⟨u', v', hu, hv, hq⟩ | ⟨u', v', w', hu, hv, hw, hq⟩)
    · exact ⟨b09R1 u' v', b09_R1_reach_realizable (B09R1Reach.phase1 hu hv), by
        rw [b09_eval_R1, hq]⟩
    · exact ⟨b09R2 u' v' w', b09_R1_reach_realizable (B09R1Reach.phase2 hu hv hw), by
        rw [b09_eval_R2_formula, hq]⟩

theorem b09_R1_future_summary {Q : Type} (s0 : Q) (op : Q → Q → Q)
    (u v : Term) :
    b09FutureStates s0 op (b09R1 u v) =
      b09SummaryB s0 op (b09FutureStates s0 op u) (b09FutureStates s0 op v) ∪
        b09SummaryC s0 op (b09FutureStates s0 op u)
          (b09FutureStates s0 op v) (b09FutureStates s0 op v) := by
  ext q
  rw [b09_R1_future_formula]
  constructor
  · rintro (⟨u', v', hu, hv, hq⟩ | ⟨u', v', w', hu, hv, hw, hq⟩)
    · apply Or.inl
      exact ⟨eval s0 op u', ⟨u', hu, rfl⟩,
        eval s0 op v', ⟨v', hv, rfl⟩, hq⟩
    · apply Or.inr
      exact ⟨eval s0 op u', ⟨u', hu, rfl⟩,
        eval s0 op v', ⟨v', hv, rfl⟩,
        eval s0 op w', ⟨w', hw, rfl⟩, hq⟩
  · rintro (⟨x, hx, y, hy, hq⟩ | ⟨x, hx, y, hy, z, hz, hq⟩)
    · rcases hx with ⟨u', hu, rfl⟩
      rcases hy with ⟨v', hv, rfl⟩
      exact Or.inl ⟨u', v', hu, hv, hq⟩
    · rcases hx with ⟨u', hu, rfl⟩
      rcases hy with ⟨v', hv, rfl⟩
      rcases hz with ⟨w', hw, rfl⟩
      exact Or.inr ⟨u', v', w', hu, hv, hw, hq⟩

inductive B09R2Reach (u v w : Term) : Term → Prop where
  | phase2 {u' v' w' : Term} : Steps u u' → Steps v v' → Steps w w' →
      B09R2Reach u v w (b09R2 u' v' w')

theorem b09_R2_reach_closed_step {u v w t t' : Term}
    (hclass : B09R2Reach u v w t) (hstep : Step t t') :
    B09R2Reach u v w t' := by
  cases hclass with
  | phase2 hu hv hw =>
    rcases b09_step_R2_classify hstep with hleft | hright | hlast
    · obtain ⟨u', hslot, rfl⟩ := hleft
      exact B09R2Reach.phase2
        (steps_trans hu (Steps.next hslot (Steps.refl _))) hv hw
    · obtain ⟨v', hslot, rfl⟩ := hright
      exact B09R2Reach.phase2 hu
        (steps_trans hv (Steps.next hslot (Steps.refl _))) hw
    · obtain ⟨w', hslot, rfl⟩ := hlast
      exact B09R2Reach.phase2 hu hv
        (steps_trans hw (Steps.next hslot (Steps.refl _)))

theorem b09_R2_reach_closed_steps {u v w t t' : Term}
    (hclass : B09R2Reach u v w t) (hsteps : Steps t t') :
    B09R2Reach u v w t' := by
  induction hsteps with
  | refl _ => exact hclass
  | next hstep _ ih => exact ih (b09_R2_reach_closed_step hclass hstep)

theorem b09_R2_reaches_class {u v w t : Term}
    (hsteps : Steps (b09R2 u v w) t) : B09R2Reach u v w t := by
  exact b09_R2_reach_closed_steps (B09R2Reach.phase2 (Steps.refl _) (Steps.refl _) (Steps.refl _)) hsteps

theorem b09_R2_reach_realizable {u v w t : Term} (h : B09R2Reach u v w t) :
    Steps (b09R2 u v w) t := by
  cases h with
  | phase2 hu hv hw => exact b09_R2_independent hu hv hw

theorem b09_R2_reach_iff {u v w t : Term} :
    Steps (b09R2 u v w) t ↔ B09R2Reach u v w t := by
  constructor
  · exact b09_R2_reaches_class
  · exact b09_R2_reach_realizable

theorem b09_R2_future_formula {Q : Type} (s0 : Q) (op : Q → Q → Q)
    (u v w : Term) (q : Q) :
    q ∈ b09FutureStates s0 op (b09R2 u v w) ↔
      ∃ u' v' w', Steps u u' ∧ Steps v v' ∧ Steps w w' ∧
        q = b09C s0 op (eval s0 op u') (eval s0 op v') (eval s0 op w') := by
  constructor
  · rintro ⟨t, hsteps, heval⟩
    cases b09_R2_reaches_class hsteps with
    | phase2 hu hv hw =>
      exact ⟨_, _, _, hu, hv, hw, by rw [← b09_eval_R2_formula]; exact heval.symm⟩
  · rintro ⟨u', v', w', hu, hv, hw, hq⟩
    exact ⟨b09R2 u' v' w', b09_R2_reach_realizable (B09R2Reach.phase2 hu hv hw), by
      rw [b09_eval_R2_formula, hq]⟩

theorem b09_R2_future_summary {Q : Type} (s0 : Q) (op : Q → Q → Q)
    (u v w : Term) :
    b09FutureStates s0 op (b09R2 u v w) =
      b09SummaryC s0 op (b09FutureStates s0 op u)
        (b09FutureStates s0 op v) (b09FutureStates s0 op w) := by
  ext q
  rw [b09_R2_future_formula]
  constructor
  · rintro ⟨u', v', w', hu, hv, hw, hq⟩
    exact ⟨eval s0 op u', ⟨u', hu, rfl⟩,
      eval s0 op v', ⟨v', hv, rfl⟩,
      eval s0 op w', ⟨w', hw, rfl⟩, hq⟩
  · rintro ⟨x, hx, y, hy, z, hz, hq⟩
    rcases hx with ⟨u', hu, rfl⟩
    rcases hy with ⟨v', hv, rfl⟩
    rcases hz with ⟨w', hw, rfl⟩
    exact ⟨u', v', w', hu, hv, hw, hq⟩

theorem b09_R2_future_singleton {Q : Type} (s0 : Q) (op : Q → Q → Q)
    {u v w : Term} (hu : B09Normal u) (hv : B09Normal v) (hw : B09Normal w)
    (q : Q) :
    q ∈ b09FutureStates s0 op (b09R2 u v w) ↔
      q = eval s0 op (b09R2 u v w) := by
  constructor
  · rintro ⟨t, hsteps, heval⟩
    have ht : b09R2 u v w = t :=
      b09_steps_from_normal_eq (b09_normal_R2 hu hv hw) hsteps
    subst t
    exact heval.symm
  · intro hq
    subst q
    exact ⟨b09R2 u v w, Steps.refl _, rfl⟩

theorem b09_P_future_exact {Q : Type} (s0 : Q) (op : Q → Q → Q)
    {w : Term} (hw : B09Normal w) (q : Q) :
    q ∈ b09FutureStates s0 op (b09P w) ↔
      q = eval s0 op (b09P w) ∨
      q = eval s0 op (b09R1 w w) ∨
      q = eval s0 op (b09R2 w w w) := by
  constructor
  · rintro ⟨t, hsteps, heval⟩
    rcases b09_P_reachable_shapes hw hsteps with hp | h1 | h2
    · subst t
      exact Or.inl heval.symm
    · subst t
      exact Or.inr (Or.inl heval.symm)
    · subst t
      exact Or.inr (Or.inr heval.symm)
  · rintro (hq | hq | hq)
    · exact ⟨b09P w, Steps.refl _, hq.symm⟩
    · exact ⟨b09R1 w w, Steps.next (b09_phase_one w) (Steps.refl _), hq.symm⟩
    · exact ⟨b09R2 w w w, b09_two_phase_path w, hq.symm⟩

theorem b09_eval_R2 {Q : Type} (s0 : Q) (op : Q → Q → Q)
    (u v w : Term) :
    eval s0 op (b09R2 u v w) =
      op (op s0 (eval s0 op u))
        (op (op s0 (eval s0 op v)) (op s0 (eval s0 op w))) := by
  rfl

/-! ## A two-slot protected skeleton

The extra family `b09P2 d w` has one new outer contraction. Its first result
is an instance of the inherited guarded compositional grammar; the theorem
below splits every finite trace at that first contraction. -/

def b09P2Y (d : Term) : Term := app (app s s) (app s d)

def b09P2 (d w : Term) : Term := app (app (app s s) (b09P2Y d)) w

def b09P2R1 (d w : Term) : Term := app (app s w) (app (b09P2Y d) w)

theorem b09_step_P2Y_inv {d t : Term} (h : Step (b09P2Y d) t) :
    ∃ d', Step d d' ∧ t = b09P2Y d' := by
  rcases b09_step_s_two_args_inv h with hleft | hright
  · obtain ⟨u, hu, _⟩ := hleft
    exact False.elim (b09_normal_s _ hu)
  · obtain ⟨v, hv, hterm⟩ := hright
    obtain ⟨d', hd, rfl⟩ := b09_step_s_arg_inv hv
    exact ⟨d', hd, by simpa [b09P2Y] using hterm⟩

theorem b09_step_P2_classify {d w t : Term} (h : Step (b09P2 d w) t) :
    (∃ d', Step d d' ∧ t = b09P2 d' w) ∨
      (∃ w', Step w w' ∧ t = b09P2 d w') ∨ t = b09P2R1 d w := by
  unfold b09P2 at h
  cases h with
  | root x y z => exact Or.inr (Or.inr rfl)
  | left r hleft =>
    rcases b09_step_s_two_args_inv hleft with hfirst | hsecond
    · obtain ⟨u, hu, _⟩ := hfirst
      exact False.elim (b09_normal_s _ hu)
    · obtain ⟨y, hy, hterm⟩ := hsecond
      obtain ⟨d', hd, rfl⟩ := b09_step_P2Y_inv hy
      exact Or.inl ⟨d', hd, by
        simpa [b09P2] using congrArg (fun q => app q w) hterm⟩
  | right l hright => exact Or.inr (Or.inl ⟨_, hright, rfl⟩)

theorem b09_P2_root (d w : Term) : Step (b09P2 d w) (b09P2R1 d w) := by
  exact Step.root s (b09P2Y d) w

theorem b09_P2R1_independent {d w d' w' : Term}
    (hd : Steps d d') (hw : Steps w w') :
    Steps (b09P2R1 d w) (b09P2R1 d' w') := by
  have hy : Steps (b09P2Y d) (b09P2Y d') :=
    steps_right (app s s) (steps_right s hd)
  have houter : Steps (app s w) (app s w') := steps_right s hw
  have hinner : Steps (app (b09P2Y d) w) (app (b09P2Y d') w') := by
    exact steps_trans (steps_left hy w) (steps_right (b09P2Y d') hw)
  exact steps_trans (steps_left houter (app (b09P2Y d) w))
    (steps_right (app s w') hinner)

inductive B09P2Reach (d w : Term) : Term → Prop where
  | pre {d' w' : Term} : Steps d d' → Steps w w' →
      B09P2Reach d w (b09P2 d' w')
  | post {d' w' t : Term} : Steps d d' → Steps w w' →
      Steps (b09P2R1 d' w') t → B09P2Reach d w t

theorem b09_P2_reach_closed_step {d w t u : Term}
    (hclass : B09P2Reach d w t) (hstep : Step t u) : B09P2Reach d w u := by
  cases hclass with
  | pre hd hw =>
    rcases b09_step_P2_classify hstep with hleft | hright | hroot
    · obtain ⟨d', hslot, rfl⟩ := hleft
      exact B09P2Reach.pre (steps_trans hd (Steps.next hslot (Steps.refl _))) hw
    · obtain ⟨w', hslot, rfl⟩ := hright
      exact B09P2Reach.pre hd (steps_trans hw (Steps.next hslot (Steps.refl _)))
    · subst u
      exact B09P2Reach.post hd hw (Steps.refl _)
  | post hd hw hp =>
    exact B09P2Reach.post hd hw (steps_trans hp (Steps.next hstep (Steps.refl _)))

theorem b09_P2_reach_closed_steps {d w t u : Term}
    (hclass : B09P2Reach d w t) (hsteps : Steps t u) : B09P2Reach d w u := by
  induction hsteps with
  | refl _ => exact hclass
  | next hstep _ ih => exact ih (b09_P2_reach_closed_step hclass hstep)

theorem b09_P2_reaches_class {d w t : Term}
    (hsteps : Steps (b09P2 d w) t) : B09P2Reach d w t := by
  exact b09_P2_reach_closed_steps (B09P2Reach.pre (Steps.refl _) (Steps.refl _)) hsteps

theorem b09_P2_pre_realizable {d w d' w' : Term}
    (hd : Steps d d') (hw : Steps w w') : Steps (b09P2 d w) (b09P2 d' w') := by
  apply steps_trans
  · exact steps_right (app (app s s) (b09P2Y d)) hw
  · exact steps_left
      (steps_right (app s s) (steps_right (app s s) (steps_right s hd))) w'

theorem b09_P2_reach_realizable {d w t : Term} (h : B09P2Reach d w t) :
    Steps (b09P2 d w) t := by
  cases h with
  | pre hd hw => exact b09_P2_pre_realizable hd hw
  | post hd hw hp =>
    apply steps_trans (b09_P2_pre_realizable hd hw)
    exact Steps.next (b09_P2_root _ _) hp

theorem b09_P2_reach_iff {d w t : Term} :
    Steps (b09P2 d w) t ↔ B09P2Reach d w t := by
  constructor
  · exact b09_P2_reaches_class
  · exact b09_P2_reach_realizable

theorem b09_eval_P2 {Q : Type} (s0 : Q) (op : Q → Q → Q) (d w : Term) :
    eval s0 op (b09P2 d w) =
      op (op (op s0 s0) (op (op s0 s0) (op s0 (eval s0 op d))))
        (eval s0 op w) := by
  rfl

def b09P2State {Q : Type} (s0 : Q) (op : Q → Q → Q) (qd qw : Q) : Q :=
  op (op (op s0 s0) (op (op s0 s0) (op s0 qd))) qw

def b09P2PreStates {Q : Type} (s0 : Q) (op : Q → Q → Q)
    (A B : Set Q) : Set Q :=
  {q | ∃ x, x ∈ A ∧ ∃ y, y ∈ B ∧ q = b09P2State s0 op x y}

theorem b09_eval_P2_state {Q : Type} (s0 : Q) (op : Q → Q → Q) (d w : Term) :
    eval s0 op (b09P2 d w) =
      b09P2State s0 op (eval s0 op d) (eval s0 op w) := by
  rfl

theorem b09_P2_future_formula {Q : Type} (s0 : Q) (op : Q → Q → Q)
    (d w : Term) (q : Q) :
    q ∈ b09FutureStates s0 op (b09P2 d w) ↔
      (∃ d' w', Steps d d' ∧ Steps w w' ∧
        q = eval s0 op (b09P2 d' w')) ∨
      q ∈ b09FutureStates s0 op (b09P2R1 d w) := by
  constructor
  · rintro ⟨t, hsteps, hq⟩
    cases b09_P2_reaches_class hsteps with
    | pre hd hw => exact Or.inl ⟨_, _, hd, hw, hq.symm⟩
    | post hd hw hp =>
      exact Or.inr ⟨_, steps_trans (b09_P2R1_independent hd hw) hp, hq⟩
  · rintro (⟨d', w', hd, hw, hq⟩ | ⟨t, hp, hq⟩)
    · exact ⟨b09P2 d' w', b09_P2_pre_realizable hd hw, hq.symm⟩
    · exact ⟨t, Steps.next (b09_P2_root d w) hp, hq⟩

theorem b09_P2_future_summary {Q : Type} (s0 : Q) (op : Q → Q → Q)
    (d w : Term) :
    b09FutureStates s0 op (b09P2 d w) =
      {q | ∃ d' w', Steps d d' ∧ Steps w w' ∧
        q = eval s0 op (b09P2 d' w')} ∪
      b09FutureStates s0 op (b09P2R1 d w) := by
  ext q
  exact b09_P2_future_formula s0 op d w q

theorem b09_P2_future_finite_summary {Q : Type} (s0 : Q) (op : Q → Q → Q)
    (d w : Term) :
    b09FutureStates s0 op (b09P2 d w) =
      b09P2PreStates s0 op (b09FutureStates s0 op d) (b09FutureStates s0 op w) ∪
        b09FutureStates s0 op (b09P2R1 d w) := by
  ext q
  rw [b09_P2_future_formula]
  constructor
  · rintro (⟨d', w', hd, hw, hq⟩ | hpost)
    · apply Or.inl
      refine ⟨eval s0 op d', ⟨d', hd, rfl⟩, eval s0 op w', ⟨w', hw, rfl⟩, ?_⟩
      rw [b09_eval_P2_state] at hq
      exact hq
    · exact Or.inr hpost
  · rintro (⟨x, hx, y, hy, hq⟩ | hpost)
    · rcases hx with ⟨d', hd, rfl⟩
      rcases hy with ⟨w', hw, rfl⟩
      apply Or.inl
      refine ⟨d', w', hd, hw, ?_⟩
      rw [b09_eval_P2_state]
      exact hq
    · exact Or.inr hpost

inductive B09ExtendedDomain (D : Term → Prop) : Term → Prop where
  | old {t : Term} : B09Domain D t → B09ExtendedDomain D t
  | p2 {d w : Term} : D d → D w → B09ExtendedDomain D (b09P2 d w)

theorem b09_extended_domain_step_closed (D : Term → Prop)
    (hD : ∀ {t u : Term}, D t → Step t u → D u)
    (hR1 : ∀ {d w : Term}, D d → D w → D (b09P2R1 d w))
    {t u : Term} (ht : B09ExtendedDomain D t) (hstep : Step t u) :
    B09ExtendedDomain D u := by
  cases ht with
  | old hold => exact B09ExtendedDomain.old (b09_domain_step_closed D hD hold hstep)
  | p2 hd hw =>
    rcases b09_step_P2_classify hstep with hleft | hright | hroot
    · obtain ⟨d', hslot, rfl⟩ := hleft
      exact B09ExtendedDomain.p2 (hD hd hslot) hw
    · obtain ⟨w', hslot, rfl⟩ := hright
      exact B09ExtendedDomain.p2 hd (hD hw hslot)
    · subst u
      exact B09ExtendedDomain.old (B09Domain.base (hR1 hd hw))

/-! ## Arbitrarily many protected phases

The fixed two-slot example is the first member of a recursively nested
family. Each additional layer contributes one further, protected root
contraction before the term enters an underapplied wrapper. -/

def b09ChainY : ℕ → Term → Term
  | 0, d => app s d
  | n + 1, d => app (app s s) (b09ChainY n d)

def b09ChainP (n : ℕ) (d w : Term) : Term :=
  app (app (app s s) (b09ChainY n d)) w

def b09ChainW (w t : Term) : Term := app (app s w) t

inductive B09ChainP0Reach (d w : Term) : Term → Prop where
  | pre {d' w' : Term} : Steps d d' → Steps w w' →
      B09ChainP0Reach d w (b09ChainP 0 d' w')
  | post {d' w₁ w₂ : Term} : Steps d d' → Steps w w₁ → Steps w w₂ →
      B09ChainP0Reach d w (b09ChainW w₁ (app (app s d') w₂))

theorem b09_chain_p0_step_classify {d w t : Term}
    (h : Step (b09ChainP 0 d w) t) :
    (∃ d', Step d d' ∧ t = b09ChainP 0 d' w) ∨
      (∃ w', Step w w' ∧ t = b09ChainP 0 d w') ∨
      t = b09ChainW w (app (app s d) w) := by
  unfold b09ChainP b09ChainY at h
  cases h with
  | root x y z => exact Or.inr (Or.inr rfl)
  | left r leftStep =>
    rcases b09_step_s_two_args_inv leftStep with hhead | hy
    · obtain ⟨s', hs, _⟩ := hhead
      exact False.elim (b09_normal_s _ hs)
    · obtain ⟨y', hy', hterm⟩ := hy
      obtain ⟨d', hd, hY⟩ := b09_step_s_arg_inv hy'
      exact Or.inl ⟨d', hd, by
        simpa [b09ChainP, b09ChainY] using
          congrArg (fun x => app x w) (hterm.trans (congrArg (app (app s s)) hY))⟩
  | right l rightStep => exact Or.inr (Or.inl ⟨_, rightStep, rfl⟩)

theorem b09_chain_y_spine (n : ℕ) (d : Term) :
    spine (b09ChainY (n + 1) d) = 2 := by
  simp [b09ChainY, spine]

theorem b09_chain_y_not_s (n : ℕ) (d : Term) : b09ChainY n d ≠ s := by
  cases n <;> simp [b09ChainY]

theorem b09_chain_y_not_old_y (n : ℕ) (d : Term) :
    b09ChainY (n + 1) d ≠ b09Y := by
  intro h
  have harg : b09ChainY n d = s := by
    injection h with _ harg
  exact b09_chain_y_not_s n d harg

theorem b09_chain_p_ne_old_P (n : ℕ) (d w v : Term) :
    b09ChainP (n + 1) d w ≠ b09P v := by
  intro h
  have hleft : app (app s s) (b09ChainY (n + 1) d) =
      app (app s s) b09Y := by
    injection h with hleft _
  have hy : b09ChainY (n + 1) d = b09Y := by
    injection hleft with _ hy
  exact b09_chain_y_not_old_y n d hy

theorem b09_chain_p_ne_R1 (n : ℕ) (d w u v : Term) :
    b09ChainP (n + 1) d w ≠ b09R1 u v := by
  intro h
  have hleft : app (app s s) (b09ChainY (n + 1) d) = app s u := by
    injection h with hleft _
  have hsp := congrArg spine hleft
  simp [spine] at hsp

theorem b09_chain_p_ne_R2 (n : ℕ) (d w u v z : Term) :
    b09ChainP (n + 1) d w ≠ b09R2 u v z := by
  intro h
  have hleft : app (app s s) (b09ChainY (n + 1) d) = app s u := by
    injection h with hleft _
  have hsp := congrArg spine hleft
  simp [spine] at hsp

theorem b09_chain_y_step_inv (n : ℕ) {d t : Term}
    (h : Step (b09ChainY n d) t) :
    ∃ d', Step d d' ∧ t = b09ChainY n d' := by
  induction n generalizing t with
  | zero =>
    obtain ⟨d', hd, rfl⟩ := b09_step_s_arg_inv h
    exact ⟨d', hd, rfl⟩
  | succ n ih =>
    rcases b09_step_s_two_args_inv h with hleft | hright
    · obtain ⟨u, hu, _⟩ := hleft
      exact False.elim (b09_normal_s _ hu)
    · obtain ⟨v, hv, hterm⟩ := hright
      obtain ⟨d', hd, hY⟩ := ih hv
      exact ⟨d', hd, by
        simpa [b09ChainY] using hterm.trans (congrArg (fun y => app (app s s) y) hY)⟩

theorem b09_chain_y_steps {n : ℕ} {d d' : Term}
    (h : Steps d d') : Steps (b09ChainY n d) (b09ChainY n d') := by
  induction n with
  | zero => exact steps_right s h
  | succ n ih => exact steps_right (app s s) ih

theorem b09_chain_p_pre_realizable (n : ℕ) {d w d' w' : Term}
    (hd : Steps d d') (hw : Steps w w') :
    Steps (b09ChainP n d w) (b09ChainP n d' w') := by
  apply steps_trans
  · exact steps_right (app (app s s) (b09ChainY n d)) hw
  · exact steps_left
      (steps_right (app s s) (b09_chain_y_steps (n := n) hd)) w'

theorem b09_chain_p_root (n : ℕ) (d w : Term) :
    Step (b09ChainP (n + 1) d w) (b09ChainW w (b09ChainP n d w)) := by
  exact Step.root s (b09ChainY (n + 1) d) w

theorem b09_chain_p_step_classify (n : ℕ) {d w t : Term}
    (h : Step (b09ChainP (n + 1) d w) t) :
    (∃ d', Step d d' ∧ t = b09ChainP (n + 1) d' w) ∨
      (∃ w', Step w w' ∧ t = b09ChainP (n + 1) d w') ∨
      t = b09ChainW w (b09ChainP n d w) := by
  unfold b09ChainP at h
  cases h with
  | root x y z => exact Or.inr (Or.inr rfl)
  | left r hleft =>
    rcases b09_step_s_two_args_inv hleft with hfirst | hsecond
    · obtain ⟨u, hu, _⟩ := hfirst
      exact False.elim (b09_normal_s _ hu)
    · obtain ⟨y, hy, hterm⟩ := hsecond
      obtain ⟨d', hd, rfl⟩ := b09_chain_y_step_inv (n + 1) hy
      exact Or.inl ⟨d', hd, by
        simpa [b09ChainP, b09ChainW, b09ChainY] using
          congrArg (fun q => app q w) hterm⟩
  | right l hright => exact Or.inr (Or.inl ⟨_, hright, rfl⟩)

inductive B09ChainReach (n : ℕ) (d w : Term) : Term → Prop where
  | pre {d' w' : Term} : Steps d d' → Steps w w' →
      B09ChainReach n d w (b09ChainP (n + 1) d' w')
  | post {d' w' t : Term} : Steps d d' → Steps w w' →
      Steps (b09ChainW w' (b09ChainP n d' w')) t → B09ChainReach n d w t

theorem b09_chain_reach_closed_step (n : ℕ) {d w t u : Term}
    (hclass : B09ChainReach n d w t) (hstep : Step t u) :
    B09ChainReach n d w u := by
  cases hclass with
  | pre hd hw =>
    rcases b09_chain_p_step_classify n hstep with hleft | hright | hroot
    · obtain ⟨d', hslot, rfl⟩ := hleft
      exact B09ChainReach.pre
        (steps_trans hd (Steps.next hslot (Steps.refl _))) hw
    · obtain ⟨w', hslot, rfl⟩ := hright
      exact B09ChainReach.pre hd
        (steps_trans hw (Steps.next hslot (Steps.refl _)))
    · subst u
      exact B09ChainReach.post hd hw (Steps.refl _)
  | post hd hw hp =>
    exact B09ChainReach.post hd hw (steps_trans hp (Steps.next hstep (Steps.refl _)))

theorem b09_chain_reach_closed_steps (n : ℕ) {d w t u : Term}
    (hclass : B09ChainReach n d w t) (hsteps : Steps t u) :
    B09ChainReach n d w u := by
  induction hsteps with
  | refl _ => exact hclass
  | next hstep _ ih => exact ih (b09_chain_reach_closed_step n hclass hstep)

theorem b09_chain_reaches_class (n : ℕ) {d w t : Term}
    (hsteps : Steps (b09ChainP (n + 1) d w) t) : B09ChainReach n d w t := by
  exact b09_chain_reach_closed_steps n
    (B09ChainReach.pre (Steps.refl _) (Steps.refl _)) hsteps

theorem b09_chain_w_independent (n : ℕ) {d w d' w' : Term}
    (hd : Steps d d') (hw : Steps w w') :
    Steps (b09ChainW w (b09ChainP n d w))
      (b09ChainW w' (b09ChainP n d' w')) := by
  have hleft : Steps (app s w) (app s w') := steps_right s hw
  have hright : Steps (b09ChainP n d w) (b09ChainP n d' w') :=
    b09_chain_p_pre_realizable n hd hw
  exact steps_trans (steps_left hleft (b09ChainP n d w))
    (steps_right (app s w') hright)

theorem b09_chain_reach_realizable (n : ℕ) {d w t : Term}
    (h : B09ChainReach n d w t) : Steps (b09ChainP (n + 1) d w) t := by
  cases h with
  | pre hd hw => exact b09_chain_p_pre_realizable (n + 1) hd hw
  | post hd hw hp =>
    apply steps_trans (b09_chain_p_pre_realizable (n + 1) hd hw)
    exact Steps.next (b09_chain_p_root n _ _) hp

theorem b09_chain_reach_iff (n : ℕ) {d w t : Term} :
    Steps (b09ChainP (n + 1) d w) t ↔ B09ChainReach n d w t := by
  constructor
  · exact b09_chain_reaches_class n
  · exact b09_chain_reach_realizable n

theorem b09_chain_p_future_formula {Q : Type} (s0 : Q) (op : Q → Q → Q)
    (n : ℕ) (d w : Term) (q : Q) :
    q ∈ b09FutureStates s0 op (b09ChainP (n + 1) d w) ↔
      (∃ d' w', Steps d d' ∧ Steps w w' ∧
        q = eval s0 op (b09ChainP (n + 1) d' w')) ∨
      q ∈ b09FutureStates s0 op (b09ChainW w (b09ChainP n d w)) := by
  constructor
  · rintro ⟨t, hsteps, hq⟩
    cases b09_chain_reaches_class n hsteps with
    | pre hd hw => exact Or.inl ⟨_, _, hd, hw, hq.symm⟩
    | post hd hw hp =>
      exact Or.inr ⟨_, steps_trans (b09_chain_w_independent n hd hw) hp, hq⟩
  · rintro (⟨d', w', hd, hw, hq⟩ | ⟨t, hp, hq⟩)
    · exact ⟨b09ChainP (n + 1) d' w', b09_chain_p_pre_realizable (n + 1) hd hw, hq.symm⟩
    · exact ⟨t, Steps.next (b09_chain_p_root n d w) hp, hq⟩

def b09ChainYState {Q : Type} (s0 : Q) (op : Q → Q → Q) : ℕ → Q → Q
  | 0, q => op s0 q
  | n + 1, q => op (op s0 s0) (b09ChainYState s0 op n q)

def b09ChainPState {Q : Type} (s0 : Q) (op : Q → Q → Q)
    (n : ℕ) (qd qw : Q) : Q :=
  op (op (op s0 s0) (b09ChainYState s0 op n qd)) qw

def b09ChainPreStates {Q : Type} (s0 : Q) (op : Q → Q → Q)
    (n : ℕ) (A B : Set Q) : Set Q :=
  {q | ∃ x, x ∈ A ∧ ∃ y, y ∈ B ∧ q = b09ChainPState s0 op (n + 1) x y}

theorem b09_eval_chain_y_state {Q : Type} (s0 : Q) (op : Q → Q → Q)
    (n : ℕ) (d : Term) :
    eval s0 op (b09ChainY n d) = b09ChainYState s0 op n (eval s0 op d) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [eval, b09ChainY, b09ChainYState, ih]

theorem b09_eval_chain_p_state {Q : Type} (s0 : Q) (op : Q → Q → Q)
    (n : ℕ) (d w : Term) :
    eval s0 op (b09ChainP n d w) =
      b09ChainPState s0 op n (eval s0 op d) (eval s0 op w) := by
  simp [eval, b09ChainP, b09ChainPState, b09_eval_chain_y_state]

theorem b09_chain_p_future_finite_summary {Q : Type} (s0 : Q) (op : Q → Q → Q)
    (n : ℕ) (d w : Term) :
    b09FutureStates s0 op (b09ChainP (n + 1) d w) =
      b09ChainPreStates s0 op n (b09FutureStates s0 op d) (b09FutureStates s0 op w) ∪
        b09FutureStates s0 op (b09ChainW w (b09ChainP n d w)) := by
  ext q
  rw [b09_chain_p_future_formula]
  constructor
  · rintro (⟨d', w', hd, hw, hq⟩ | hpost)
    · apply Or.inl
      refine ⟨eval s0 op d', ⟨d', hd, rfl⟩, eval s0 op w', ⟨w', hw, rfl⟩, ?_⟩
      rw [b09_eval_chain_p_state] at hq
      exact hq
    · exact Or.inr hpost
  · rintro (⟨x, hx, y, hy, hq⟩ | hpost)
    · rcases hx with ⟨d', hd, rfl⟩
      rcases hy with ⟨w', hw, rfl⟩
      apply Or.inl
      refine ⟨d', w', hd, hw, ?_⟩
      rw [b09_eval_chain_p_state]
      exact hq
    · exact Or.inr hpost

def b09Under2State {Q : Type} (s0 : Q) (op : Q → Q → Q) (qu qv : Q) : Q :=
  op (op s0 qu) qv

def b09Under2States {Q : Type} (s0 : Q) (op : Q → Q → Q)
    (A B : Set Q) : Set Q :=
  {q | ∃ x, x ∈ A ∧ ∃ y, y ∈ B ∧ q = b09Under2State s0 op x y}

inductive B09Under2Reach (u v : Term) : Term → Prop where
  | slots {u' v' : Term} : Steps u u' → Steps v v' →
      B09Under2Reach u v (app (app s u') v')

theorem b09_under2_step_classify {u v t : Term} (h : Step (b09ChainW u v) t) :
    (∃ u', Step u u' ∧ t = b09ChainW u' v) ∨
      (∃ v', Step v v' ∧ t = b09ChainW u v') := by
  rcases b09_step_s_two_args_inv h with hleft | hright
  · obtain ⟨u', hu, hterm⟩ := hleft
    exact Or.inl ⟨u', hu, hterm⟩
  · obtain ⟨v', hv, hterm⟩ := hright
    exact Or.inr ⟨v', hv, hterm⟩

theorem b09_under2_reach_closed_step {u v t t' : Term}
    (hclass : B09Under2Reach u v t) (hstep : Step t t') :
    B09Under2Reach u v t' := by
  cases hclass with
  | slots hu hv =>
    rcases b09_under2_step_classify hstep with hleft | hright
    · obtain ⟨u', hslot, rfl⟩ := hleft
      exact B09Under2Reach.slots
        (steps_trans hu (Steps.next hslot (Steps.refl _))) hv
    · obtain ⟨v', hslot, rfl⟩ := hright
      exact B09Under2Reach.slots hu
        (steps_trans hv (Steps.next hslot (Steps.refl _)))

theorem b09_under2_reach_closed_steps {u v t t' : Term}
    (hclass : B09Under2Reach u v t) (hsteps : Steps t t') :
    B09Under2Reach u v t' := by
  induction hsteps with
  | refl _ => exact hclass
  | next hstep _ ih => exact ih (b09_under2_reach_closed_step hclass hstep)

theorem b09_under2_pre_realizable {u v u' v' : Term}
    (hu : Steps u u') (hv : Steps v v') :
    Steps (b09ChainW u v) (b09ChainW u' v') := by
  exact steps_trans (steps_left (steps_right s hu) v)
    (steps_right (app s u') hv)

theorem b09_under2_reaches_class {u v t : Term}
    (hsteps : Steps (b09ChainW u v) t) : B09Under2Reach u v t := by
  exact b09_under2_reach_closed_steps
    (B09Under2Reach.slots (Steps.refl _) (Steps.refl _)) hsteps

theorem b09_under2_reach_realizable {u v t : Term}
    (h : B09Under2Reach u v t) : Steps (b09ChainW u v) t := by
  cases h with
  | slots hu hv => exact b09_under2_pre_realizable hu hv

theorem b09_under2_reach_iff {u v t : Term} :
    Steps (b09ChainW u v) t ↔ B09Under2Reach u v t := by
  constructor
  · exact b09_under2_reaches_class
  · exact b09_under2_reach_realizable

theorem b09_eval_under2_state {Q : Type} (s0 : Q) (op : Q → Q → Q)
    (u v : Term) :
    eval s0 op (b09ChainW u v) =
      b09Under2State s0 op (eval s0 op u) (eval s0 op v) := by
  rfl

theorem b09_under2_future_finite_summary {Q : Type} (s0 : Q) (op : Q → Q → Q)
    (u v : Term) :
    b09FutureStates s0 op (b09ChainW u v) =
      b09Under2States s0 op (b09FutureStates s0 op u) (b09FutureStates s0 op v) := by
  ext q
  constructor
  · rintro ⟨t, hsteps, hq⟩
    cases b09_under2_reaches_class hsteps with
    | @slots u' v' hu hv =>
      refine ⟨eval s0 op u', ⟨u', hu, rfl⟩, eval s0 op v', ⟨v', hv, rfl⟩, ?_⟩
      change eval s0 op (b09ChainW u' v') = q at hq
      rw [b09_eval_under2_state] at hq
      exact hq.symm
  · rintro ⟨x, hx, y, hy, hq⟩
    rcases hx with ⟨u', hu, rfl⟩
    rcases hy with ⟨v', hv, rfl⟩
    refine ⟨b09ChainW u' v', b09_under2_pre_realizable hu hv, ?_⟩
    rw [b09_eval_under2_state]
    exact hq.symm

theorem b09_chain_p0_reach_closed_step {d w t t' : Term}
    (hclass : B09ChainP0Reach d w t) (hstep : Step t t') :
    B09ChainP0Reach d w t' := by
  cases hclass with
  | pre hd hw =>
    rcases b09_chain_p0_step_classify hstep with hleft | hrest
    · obtain ⟨d', hslot, rfl⟩ := hleft
      exact B09ChainP0Reach.pre (steps_trans hd (Steps.next hslot (Steps.refl _))) hw
    · rcases hrest with hright | hroot
      · obtain ⟨w', hslot, rfl⟩ := hright
        exact B09ChainP0Reach.pre hd (steps_trans hw (Steps.next hslot (Steps.refl _)))
      · subst t'
        exact B09ChainP0Reach.post hd hw hw
  | post hd hw₁ hw₂ =>
    rcases b09_under2_step_classify hstep with houter | hinner
    · obtain ⟨w', hslot, rfl⟩ := houter
      exact B09ChainP0Reach.post hd
        (steps_trans hw₁ (Steps.next hslot (Steps.refl _))) hw₂
    · obtain ⟨inner', hslot, rfl⟩ := hinner
      rcases b09_step_s_two_args_inv hslot with hd' | hw'
      · obtain ⟨d', hchild, hinner⟩ := hd'
        rw [hinner]
        exact B09ChainP0Reach.post (steps_trans hd (Steps.next hchild (Steps.refl _))) hw₁ hw₂
      · obtain ⟨w', hchild, hinner⟩ := hw'
        rw [hinner]
        exact B09ChainP0Reach.post hd hw₁
          (steps_trans hw₂ (Steps.next hchild (Steps.refl _)))

theorem b09_chain_p0_reach_closed_steps {d w t t' : Term}
    (hclass : B09ChainP0Reach d w t) (hsteps : Steps t t') :
    B09ChainP0Reach d w t' := by
  induction hsteps with
  | refl _ => exact hclass
  | next hstep _ ih => exact ih (b09_chain_p0_reach_closed_step hclass hstep)

theorem b09_chain_p0_reaches_class {d w t : Term}
    (hsteps : Steps (b09ChainP 0 d w) t) : B09ChainP0Reach d w t := by
  exact b09_chain_p0_reach_closed_steps
    (B09ChainP0Reach.pre (Steps.refl _) (Steps.refl _)) hsteps

theorem b09_chain_p0_pre_realizable {d w d' w' : Term}
    (hd : Steps d d') (hw : Steps w w') :
    Steps (b09ChainP 0 d w) (b09ChainP 0 d' w') := by
  exact steps_trans (steps_right (app (app s s) (app s d)) hw)
    (steps_left (steps_right (app s s) (steps_right s hd)) w')

theorem b09_chain_p0_reach_realizable {d w t : Term}
    (h : B09ChainP0Reach d w t) : Steps (b09ChainP 0 d w) t := by
  cases h with
  | pre hd hw => exact b09_chain_p0_pre_realizable hd hw
  | post hd hw₁ hw₂ =>
    apply steps_trans (b09_chain_p0_pre_realizable hd (Steps.refl _))
    apply steps_trans
    · exact Steps.next (Step.root s (app s _) w) (Steps.refl _)
    · exact b09_under2_pre_realizable hw₁ (steps_right (app s _) hw₂)

theorem b09_chain_p0_reach_iff {d w t : Term} :
    Steps (b09ChainP 0 d w) t ↔ B09ChainP0Reach d w t := by
  constructor
  · exact b09_chain_p0_reaches_class
  · exact b09_chain_p0_reach_realizable

theorem b09_chain_p0_future_formula {Q : Type} (s0 : Q) (op : Q → Q → Q)
    (d w : Term) (q : Q) :
    q ∈ b09FutureStates s0 op (b09ChainP 0 d w) ↔
      (∃ d' w', Steps d d' ∧ Steps w w' ∧
        q = eval s0 op (b09ChainP 0 d' w')) ∨
      (∃ d' w₁ w₂, Steps d d' ∧ Steps w w₁ ∧ Steps w w₂ ∧
        q = eval s0 op (b09ChainW w₁ (app (app s d') w₂))) := by
  constructor
  · rintro ⟨t, hsteps, hq⟩
    cases b09_chain_p0_reaches_class hsteps with
    | pre hd hw => exact Or.inl ⟨_, _, hd, hw, hq.symm⟩
    | post hd hw₁ hw₂ => exact Or.inr ⟨_, _, _, hd, hw₁, hw₂, hq.symm⟩
  · rintro (⟨d', w', hd, hw, hq⟩ | ⟨d', w₁, w₂, hd, hw₁, hw₂, hq⟩)
    · exact ⟨b09ChainP 0 d' w', b09_chain_p0_pre_realizable hd hw, hq.symm⟩
    · exact ⟨b09ChainW w₁ (app (app s d') w₂),
        b09_chain_p0_reach_realizable (B09ChainP0Reach.post hd hw₁ hw₂), hq.symm⟩

def b09ChainP0State {Q : Type} (s0 : Q) (op : Q → Q → Q) (qd qw : Q) : Q :=
  op (op (op s0 s0) (op s0 qd)) qw

def b09ChainP0PreStates {Q : Type} (s0 : Q) (op : Q → Q → Q)
    (A B : Set Q) : Set Q :=
  {q | ∃ qd, qd ∈ A ∧ ∃ qw, qw ∈ B ∧ q = b09ChainP0State s0 op qd qw}

def b09ChainP0PostStates {Q : Type} (s0 : Q) (op : Q → Q → Q)
    (A B : Set Q) : Set Q :=
  {q | ∃ qd, qd ∈ A ∧ ∃ qw₁, qw₁ ∈ B ∧ ∃ qw₂, qw₂ ∈ B ∧
    q = op (op s0 qw₁) (op (op s0 qd) qw₂)}

theorem b09_eval_chain_p0_state {Q : Type} (s0 : Q) (op : Q → Q → Q)
    (d w : Term) :
    eval s0 op (b09ChainP 0 d w) =
      b09ChainP0State s0 op (eval s0 op d) (eval s0 op w) := by
  rfl

theorem b09_chain_p0_future_finite_summary {Q : Type} (s0 : Q) (op : Q → Q → Q)
    (d w : Term) :
    b09FutureStates s0 op (b09ChainP 0 d w) =
      b09ChainP0PreStates s0 op (b09FutureStates s0 op d) (b09FutureStates s0 op w) ∪
      b09ChainP0PostStates s0 op (b09FutureStates s0 op d) (b09FutureStates s0 op w) := by
  ext q
  rw [b09_chain_p0_future_formula]
  constructor
  · rintro (⟨d', w', hd, hw, hq⟩ | ⟨d', w₁, w₂, hd, hw₁, hw₂, hq⟩)
    · apply Or.inl
      refine ⟨eval s0 op d', ⟨d', hd, rfl⟩, eval s0 op w', ⟨w', hw, rfl⟩, ?_⟩
      rw [b09_eval_chain_p0_state] at hq
      exact hq
    · apply Or.inr
      refine ⟨eval s0 op d', ⟨d', hd, rfl⟩, eval s0 op w₁, ⟨w₁, hw₁, rfl⟩,
        eval s0 op w₂, ⟨w₂, hw₂, rfl⟩, ?_⟩
      simpa [b09ChainW, eval, b09Under2State] using hq
  · rintro (⟨qd, hqd, qw, hqw, hq⟩ | ⟨qd, hqd, qw₁, hqw₁, qw₂, hqw₂, hq⟩)
    · rcases hqd with ⟨d', hd, rfl⟩
      rcases hqw with ⟨w', hw, rfl⟩
      exact Or.inl ⟨d', w', hd, hw, hq⟩
    · rcases hqd with ⟨d', hd, rfl⟩
      rcases hqw₁ with ⟨w₁, hw₁, rfl⟩
      rcases hqw₂ with ⟨w₂, hw₂, rfl⟩
      exact Or.inr ⟨d', w₁, w₂, hd, hw₁, hw₂, hq⟩

theorem b09_chain_p_recursive_summary {Q : Type} (s0 : Q) (op : Q → Q → Q)
    (n : ℕ) (d w : Term) :
    b09FutureStates s0 op (b09ChainP (n + 1) d w) =
      b09ChainPreStates s0 op n (b09FutureStates s0 op d) (b09FutureStates s0 op w) ∪
        b09Under2States s0 op (b09FutureStates s0 op w)
          (b09FutureStates s0 op (b09ChainP n d w)) := by
  rw [b09_chain_p_future_finite_summary, b09_under2_future_finite_summary]

/-- A bottom-up chain state stores the pointwise Y map and a table over all
pairs of finite-algebra summary sets. Both components range over finite types. -/
abbrev B09ChainTable (Q : Type) := Finset Q → Finset Q → Finset Q
abbrev B09ChainFiniteState (Q : Type) := (Q → Q) × B09ChainTable Q
abbrev B09TreeProductState (Q : Type) :=
  Finset Q × Bool × Bool × Finset Q × B09ChainFiniteState Q

def b09ChainYMapStep {Q : Type} (s0 : Q) (op : Q → Q → Q) (f : Q → Q) : Q → Q :=
  fun q => op (op s0 s0) (f q)

theorem b09_chain_y_map_step_exact {Q : Type} (s0 : Q) (op : Q → Q → Q)
    (n : ℕ) :
    b09ChainYMapStep s0 op (b09ChainYState s0 op n) =
      b09ChainYState s0 op (n + 1) := by
  funext q
  cases n <;> rfl

def b09ChainPreFinset {Q : Type} [DecidableEq Q] (s0 : Q) (op : Q → Q → Q)
    (f : Q → Q) (A B : Finset Q) : Finset Q :=
  (A.product B).image (fun p => op (op (op s0 s0) (f p.1)) p.2)

def b09ChainUnderFinset {Q : Type} [DecidableEq Q] (s0 : Q) (op : Q → Q → Q)
    (A B : Finset Q) : Finset Q :=
  (A.product B).image (fun p => op (op s0 p.1) p.2)

/-- The finite table update is exactly the recursive pre/post image operation. -/
def b09ChainTableStep {Q : Type} [DecidableEq Q] (s0 : Q) (op : Q → Q → Q)
    (f : Q → Q) (T : B09ChainTable Q) : B09ChainTable Q :=
  fun A B => b09ChainPreFinset s0 op (b09ChainYMapStep s0 op f) A B ∪
    b09ChainUnderFinset s0 op B (T A B)

def b09ChainP0TableBase {Q : Type} [DecidableEq Q] (s0 : Q) (op : Q → Q → Q) :
    B09ChainTable Q := fun A B =>
      (A.product B).image (fun p => b09ChainP0State s0 op p.1 p.2) ∪
      ((B.product A).product B).image (fun p =>
        op (op s0 p.1.1) (op (op s0 p.1.2) p.2))

theorem b09_chain_p0_table_base_exact {Q : Type} [DecidableEq Q]
    (s0 : Q) (op : Q → Q → Q) (A B : Finset Q) (q : Q) :
    q ∈ b09ChainP0TableBase s0 op A B ↔
      (∃ qd, qd ∈ A ∧ ∃ qw, qw ∈ B ∧
        q = b09ChainP0State s0 op qd qw) ∨
      (∃ qd, qd ∈ A ∧ ∃ qw₁, qw₁ ∈ B ∧ ∃ qw₂, qw₂ ∈ B ∧
        q = op (op s0 qw₁) (op (op s0 qd) qw₂)) := by
  constructor
  · intro h
    rcases Finset.mem_union.mp h with hpre | hpost
    · rcases Finset.mem_image.mp hpre with ⟨⟨qd, qw⟩, hp, hq⟩
      rcases Finset.mem_product.mp hp with ⟨hqd, hqw⟩
      exact Or.inl ⟨qd, hqd, qw, hqw, hq.symm⟩
    · rcases Finset.mem_image.mp hpost with ⟨⟨⟨qw₁, qd⟩, qw₂⟩, hp, hq⟩
      rcases Finset.mem_product.mp hp with ⟨hp', hqw₂⟩
      rcases Finset.mem_product.mp hp' with ⟨hqw₁, hqd⟩
      exact Or.inr ⟨qd, hqd, qw₁, hqw₁, qw₂, hqw₂, hq.symm⟩
  · rintro (⟨qd, hqd, qw, hqw, hq⟩ | ⟨qd, hqd, qw₁, hqw₁, qw₂, hqw₂, hq⟩)
    · apply Finset.mem_union_left
      apply Finset.mem_image.mpr
      exact ⟨(qd, qw), Finset.mem_product.mpr ⟨hqd, hqw⟩, hq.symm⟩
    · apply Finset.mem_union_right
      apply Finset.mem_image.mpr
      refine ⟨((qw₁, qd), qw₂), Finset.mem_product.mpr
        ⟨Finset.mem_product.mpr ⟨hqw₁, hqd⟩, hqw₂⟩, ?_⟩
      exact hq.symm

theorem b09_chain_p0_table_base_matches_summary {Q : Type} [DecidableEq Q]
    (s0 : Q) (op : Q → Q → Q) (A B : Finset Q) (q : Q) :
    q ∈ b09ChainP0TableBase s0 op A B ↔
      q ∈ b09ChainP0PreStates s0 op (A : Set Q) (B : Set Q) ∨
      q ∈ b09ChainP0PostStates s0 op (A : Set Q) (B : Set Q) := by
  rw [b09_chain_p0_table_base_exact]
  simp [b09ChainP0PreStates, b09ChainP0PostStates]

theorem b09_chain_pre_finset_exact {Q : Type} [DecidableEq Q]
    (s0 : Q) (op : Q → Q → Q) (f : Q → Q) (A B : Finset Q) (q : Q) :
    q ∈ b09ChainPreFinset s0 op f A B ↔
      ∃ qd, qd ∈ A ∧ ∃ qw, qw ∈ B ∧
        q = op (op (op s0 s0) (f qd)) qw := by
  constructor
  · intro h
    rcases Finset.mem_image.mp h with ⟨⟨qd, qw⟩, hp, hq⟩
    rcases Finset.mem_product.mp hp with ⟨hqd, hqw⟩
    exact ⟨qd, hqd, qw, hqw, hq.symm⟩
  · rintro ⟨qd, hqd, qw, hqw, hq⟩
    apply Finset.mem_image.mpr
    refine ⟨(qd, qw), Finset.mem_product.mpr ⟨hqd, hqw⟩, ?_⟩
    exact hq.symm

theorem b09_chain_under_finset_exact {Q : Type} [DecidableEq Q]
    (s0 : Q) (op : Q → Q → Q) (A B : Finset Q) (q : Q) :
    q ∈ b09ChainUnderFinset s0 op A B ↔
      ∃ qw, qw ∈ A ∧ ∃ qp, qp ∈ B ∧
        q = op (op s0 qw) qp := by
  constructor
  · intro h
    rcases Finset.mem_image.mp h with ⟨⟨qw, qp⟩, hp, hq⟩
    rcases Finset.mem_product.mp hp with ⟨hqw, hqp⟩
    exact ⟨qw, hqw, qp, hqp, hq.symm⟩
  · rintro ⟨qw, hqw, qp, hqp, hq⟩
    apply Finset.mem_image.mpr
    refine ⟨(qw, qp), Finset.mem_product.mpr ⟨hqw, hqp⟩, ?_⟩
    exact hq.symm

theorem b09_chain_table_step_exact {Q : Type} [DecidableEq Q]
    (s0 : Q) (op : Q → Q → Q) (f : Q → Q) (T : B09ChainTable Q)
    (A B : Finset Q) (q : Q) :
    q ∈ b09ChainTableStep s0 op f T A B ↔
      (∃ qd, qd ∈ A ∧ ∃ qw, qw ∈ B ∧
        q = op (op (op s0 s0) (b09ChainYMapStep s0 op f qd)) qw) ∨
      (∃ qw, qw ∈ B ∧ ∃ qp, qp ∈ T A B ∧ q = op (op s0 qw) qp) := by
  simp [b09ChainTableStep, b09_chain_pre_finset_exact, b09_chain_under_finset_exact]

def b09ChainTableSequence {Q : Type} [DecidableEq Q]
    (s0 : Q) (op : Q → Q → Q) : ℕ → B09ChainTable Q
  | 0 => b09ChainP0TableBase s0 op
  | n + 1 => b09ChainTableStep s0 op (b09ChainYState s0 op n)
      (b09ChainTableSequence s0 op n)

theorem b09_chain_table_step_as_sets {Q : Type} [DecidableEq Q]
    (s0 : Q) (op : Q → Q → Q) (n : ℕ) (T : B09ChainTable Q)
    (A B : Finset Q) (q : Q) :
    q ∈ b09ChainTableStep s0 op (b09ChainYState s0 op n) T A B ↔
      q ∈ b09ChainPreStates s0 op n (A : Set Q) (B : Set Q) ∨
      q ∈ b09Under2States s0 op (B : Set Q) {x | x ∈ T A B} := by
  rw [b09_chain_table_step_exact, b09_chain_y_map_step_exact]
  simp [b09ChainPreStates, b09ChainPState, b09ChainYState,
    b09Under2States, b09Under2State]

theorem b09_chain_table_sequence_exact {Q : Type} [Fintype Q] [DecidableEq Q]
    (s0 : Q) (op : Q → Q → Q) (n : ℕ) (d w : Term) (q : Q) :
    q ∈ b09FutureStates s0 op (b09ChainP n d w) ↔
      q ∈ b09ChainTableSequence s0 op n
        (b09FutureFinset s0 op d) (b09FutureFinset s0 op w) := by
  induction n generalizing q with
  | zero =>
    rw [b09_chain_p0_future_finite_summary, b09ChainTableSequence,
      b09_chain_p0_table_base_matches_summary]
    simp [b09ChainP0PreStates, b09ChainP0PostStates, b09_mem_future_finset]
  | succ n ih =>
    rw [b09_chain_p_recursive_summary, b09ChainTableSequence,
      b09_chain_table_step_as_sets]
    simp [b09ChainPreStates, b09ChainPState, b09ChainYState,
      b09Under2States, b09Under2State, b09_mem_future_finset, ih]

theorem b09_chain_finite_state_finite {Q : Type} [Fintype Q] [DecidableEq Q] :
    Finite (B09ChainFiniteState Q) := by
  infer_instance

theorem b09_tree_product_state_finite {Q : Type} [Fintype Q] [DecidableEq Q] :
    Finite (B09TreeProductState Q) := by
  infer_instance

/-! ## Explicit finite-state machine for the chain index

The previous table theorem identifies the summary at each fixed index. The
following machine packages the index recurrence as a reusable deterministic
finite-state computation. Its input is the unary phase depth; its output table
is queried with the two inherited D-slot summaries. -/

def b09ChainMachineInitial {Q : Type} [DecidableEq Q]
    (s0 : Q) (op : Q → Q → Q) : B09ChainFiniteState Q :=
  (b09ChainYState s0 op 0, b09ChainP0TableBase s0 op)

def b09ChainMachineStep {Q : Type} [DecidableEq Q]
    (s0 : Q) (op : Q → Q → Q) (st : B09ChainFiniteState Q) :
    B09ChainFiniteState Q :=
  (b09ChainYMapStep s0 op st.1,
    b09ChainTableStep s0 op st.1 st.2)

def b09ChainMachineRun {Q : Type} [DecidableEq Q]
    (s0 : Q) (op : Q → Q → Q) : ℕ → B09ChainFiniteState Q
  | 0 => b09ChainMachineInitial s0 op
  | n + 1 => b09ChainMachineStep s0 op (b09ChainMachineRun s0 op n)

theorem b09_chain_machine_run_exact {Q : Type} [DecidableEq Q]
    (s0 : Q) (op : Q → Q → Q) (n : ℕ) :
    b09ChainMachineRun s0 op n =
      (b09ChainYState s0 op n, b09ChainTableSequence s0 op n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [b09ChainMachineRun, b09ChainMachineStep, ih,
      b09ChainTableSequence, b09_chain_y_map_step_exact]

theorem b09_chain_machine_event_exact {Q : Type} [Fintype Q] [DecidableEq Q]
    (s0 : Q) (op : Q → Q → Q) (n : ℕ) (d w : Term) (q : Q) :
    q ∈ (b09ChainMachineRun s0 op n).2
        (b09FutureFinset s0 op d) (b09FutureFinset s0 op w) ↔
      q ∈ b09FutureStates s0 op (b09ChainP n d w) := by
  rw [b09_chain_machine_run_exact]
  exact (b09_chain_table_sequence_exact s0 op n d w q).symm

def b09ChainMachineDetects {Q : Type} [DecidableEq Q]
    (st : B09ChainFiniteState Q) (A B accepting : Finset Q) : Prop :=
  ∃ q, q ∈ accepting ∧ q ∈ st.2 A B

theorem b09_chain_machine_detector_exact {Q : Type} [Fintype Q]
    [DecidableEq Q] (s0 : Q) (op : Q → Q → Q) (n : ℕ) (d w : Term)
    (accepting : Finset Q) :
    b09ChainMachineDetects (b09ChainMachineRun s0 op n)
        (b09FutureFinset s0 op d) (b09FutureFinset s0 op w) accepting ↔
      ∃ q, q ∈ accepting ∧ q ∈ b09FutureStates s0 op (b09ChainP n d w) := by
  constructor
  · rintro ⟨q, hq, htable⟩
    exact ⟨q, hq, (b09_chain_machine_event_exact s0 op n d w q).mp htable⟩
  · rintro ⟨q, hq, hfuture⟩
    exact ⟨q, hq, (b09_chain_machine_event_exact s0 op n d w q).mpr hfuture⟩

theorem b09_chain_machine_state_finite {Q : Type} [Fintype Q]
    [DecidableEq Q] : Finite (B09ChainFiniteState Q) := by
  infer_instance

inductive B09ChainDomain (D : Term → Prop) : Term → Prop where
  | old {t : Term} : B09Domain D t → B09ChainDomain D t
  | phase {n : ℕ} {d w : Term} : D d → D w →
      B09ChainDomain D (b09ChainP (n + 1) d w)
  | under {w t : Term} : D w → B09ChainDomain D t →
      B09ChainDomain D (b09ChainW w t)

theorem b09_chain_domain_p_mem (D : Term → Prop)
    (hP0 : ∀ {d w : Term}, D d → D w → D (b09ChainP 0 d w))
    {d w : Term} (hd : D d) (hw : D w) (n : ℕ) :
    B09ChainDomain D (b09ChainP n d w) := by
  cases n with
  | zero => exact B09ChainDomain.old (B09Domain.base (hP0 hd hw))
  | succ n => exact B09ChainDomain.phase hd hw

theorem b09_chain_domain_step_closed (D : Term → Prop)
    (hD : ∀ {t u : Term}, D t → Step t u → D u)
    (hP0 : ∀ {d w : Term}, D d → D w → D (b09ChainP 0 d w))
    {t u : Term} (ht : B09ChainDomain D t) (hstep : Step t u) :
    B09ChainDomain D u := by
  induction ht generalizing u with
  | old hold => exact B09ChainDomain.old (b09_domain_step_closed D hD hold hstep)
  | phase hd hw =>
    rcases b09_chain_p_step_classify _ hstep with hleft | hright | hroot
    · obtain ⟨d', hslot, rfl⟩ := hleft
      exact B09ChainDomain.phase (hD hd hslot) hw
    · obtain ⟨w', hslot, rfl⟩ := hright
      exact B09ChainDomain.phase hd (hD hw hslot)
    · subst u
      exact B09ChainDomain.under hw (b09_chain_domain_p_mem D hP0 hd hw _)
  | under hw ht ih =>
    rcases b09_under2_step_classify hstep with hleft | hright
    · obtain ⟨w', hslot, rfl⟩ := hleft
      exact B09ChainDomain.under (hD hw hslot) ht
    · obtain ⟨t', hslot, rfl⟩ := hright
      exact B09ChainDomain.under hw (ih hslot)

#print axioms b09_phase_one
#print axioms b09_phase_two
#print axioms b09_two_phase_path
#print axioms b09_step_s_arg_inv
#print axioms b09_step_s_two_args_inv
#print axioms b09_step_Y_arg_inv
#print axioms b09_step_P_classify
#print axioms b09_step_R1_classify
#print axioms b09_step_R2_classify
#print axioms b09_reach_closed_step
#print axioms b09_reach_closed_steps
#print axioms b09_reach_realizable
#print axioms b09_P_reach_iff
#print axioms b09_step_P_inv
#print axioms b09_step_R1_inv
#print axioms b09_phase_shape_steps_closed
#print axioms b09_P_reachable_shapes
#print axioms b09_normal_app_of_spine_lt_three
#print axioms b09_normal_R2
#print axioms b09_steps_from_normal_eq
#print axioms b09_R2_future_singleton
#print axioms b09_P_future_exact
#print axioms b09_P_future_formula
#print axioms b09_P_future_summary
#print axioms b09_domain_step_closed
#print axioms b09_R1_reach_closed_step
#print axioms b09_R1_reach_closed_steps
#print axioms b09_R1_reach_realizable
#print axioms b09_R1_reach_iff
#print axioms b09_R1_future_formula
#print axioms b09_R1_future_summary
#print axioms b09_R2_reach_closed_step
#print axioms b09_R2_reach_closed_steps
#print axioms b09_R2_reach_realizable
#print axioms b09_R2_reach_iff
#print axioms b09_R2_future_formula
#print axioms b09_R2_future_summary
#print axioms b09_eval_R2
#print axioms b09_step_P2Y_inv
#print axioms b09_step_P2_classify
#print axioms b09_P2_root
#print axioms b09_P2R1_independent
#print axioms b09_P2_reach_closed_step
#print axioms b09_P2_reach_closed_steps
#print axioms b09_P2_reach_realizable
#print axioms b09_P2_reach_iff
#print axioms b09_P2_future_formula
#print axioms b09_P2_future_summary
#print axioms b09_eval_P2_state
#print axioms b09_P2_future_finite_summary
#print axioms b09_extended_domain_step_closed
#print axioms b09_chain_y_step_inv
#print axioms b09_chain_y_spine
#print axioms b09_chain_y_not_s
#print axioms b09_chain_y_not_old_y
#print axioms b09_chain_p_ne_old_P
#print axioms b09_chain_p_ne_R1
#print axioms b09_chain_p_ne_R2
#print axioms b09_chain_y_steps
#print axioms b09_chain_p_step_classify
#print axioms b09_chain_p_pre_realizable
#print axioms b09_chain_p_root
#print axioms b09_chain_reach_closed_step
#print axioms b09_chain_reach_closed_steps
#print axioms b09_chain_reach_realizable
#print axioms b09_chain_reach_iff
#print axioms b09_chain_p_future_formula
#print axioms b09_eval_chain_p_state
#print axioms b09_chain_p_future_finite_summary
#print axioms b09_under2_step_classify
#print axioms b09_under2_reach_closed_step
#print axioms b09_under2_reach_closed_steps
#print axioms b09_under2_pre_realizable
#print axioms b09_under2_reach_realizable
#print axioms b09_under2_reach_iff
#print axioms b09_under2_future_finite_summary
#print axioms b09_chain_p_recursive_summary
#print axioms b09_chain_p0_step_classify
#print axioms b09_chain_p0_reach_iff
#print axioms b09_chain_p0_future_formula
#print axioms b09_chain_p0_future_finite_summary
#print axioms b09_chain_finite_state_finite
#print axioms b09_tree_product_state_finite
#print axioms b09ChainTableStep
#print axioms b09_chain_y_map_step_exact
#print axioms b09_chain_pre_finset_exact
#print axioms b09_chain_under_finset_exact
#print axioms b09_chain_table_step_exact
#print axioms b09_chain_table_sequence_exact
#print axioms b09_chain_machine_run_exact
#print axioms b09_chain_machine_event_exact
#print axioms b09_chain_machine_detector_exact
#print axioms b09_chain_machine_state_finite
#print axioms b09_chain_p0_table_base_exact
#print axioms b09_chain_p0_table_base_matches_summary
#print axioms b09_chain_domain_p_mem
#print axioms b09_chain_domain_step_closed
#print axioms b09_chain_p_future_finite_summary

end Lemora.PureS
