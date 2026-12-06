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

end Lemora.PureS
