import Foundation

namespace Lemora.PureS

open Term

/-! ## Finite-neighborhood profiles under left-S wrappers

For any base observation with a deterministic update under `t ↦ S t`, every
finite direct-reduct neighborhood profile inherits such an update. The
definitions below package the paper-level wrapper covariance used in the
bounded profile-collision reviews; they do not assert that collisions occur
at every radius or classify the B10 language.
-/

def b10StepImage {α : Type} (f : Template → α) (t : Template) : Set α :=
  {q | ∃ u, SymbolicStep t u ∧ f u = q}

def b10NeighborhoodState (α : Type) : ℕ → Type
  | 0 => α
  | n + 1 => b10NeighborhoodState α n × Set (b10NeighborhoodState α n)

def b10NeighborhoodEval {α : Type} (P : Template → α) :
    (depth : ℕ) → Template → b10NeighborhoodState α depth
  | 0, t => P t
  | n + 1, t =>
      (b10NeighborhoodEval P n t,
        b10StepImage (b10NeighborhoodEval P n) t)

def b10NeighborhoodLift {α : Type} (φ : α → α) :
    (depth : ℕ) → b10NeighborhoodState α depth → b10NeighborhoodState α depth
  | 0, q => φ q
  | n + 1, (q, successors) =>
      (b10NeighborhoodLift φ n q,
        Set.image (b10NeighborhoodLift φ n) successors)

theorem b10_leftS_step_inv {t v : Template}
    (h : SymbolicStep (.app .s t) v) :
    ∃ u, v = .app .s u ∧ SymbolicStep t u := by
  cases h with
  | left r hs => cases hs
  | right l hs => exact ⟨_, rfl, hs⟩

theorem b10_leftS_step {t u : Template} (h : SymbolicStep t u) :
    SymbolicStep (.app .s t) (.app .s u) :=
  SymbolicStep.right .s h

theorem b10_step_image_leftS {α : Type} (f : Template → α) (φ : α → α)
    (hwrap : ∀ t, f (.app .s t) = φ (f t)) (t : Template) :
    b10StepImage f (.app .s t) = φ '' b10StepImage f t := by
  ext q
  constructor
  · rintro ⟨v, hstep, rfl⟩
    obtain ⟨u, rfl, hstep'⟩ := b10_leftS_step_inv hstep
    exact ⟨f u, ⟨u, hstep', rfl⟩, (hwrap u).symm⟩
  · rintro ⟨p, ⟨u, hstep, rfl⟩, rfl⟩
    exact ⟨.app .s u, b10_leftS_step hstep, hwrap u⟩

theorem b10_neighborhood_wrapper {α : Type} (P : Template → α)
    (φ : α → α) (hbase : ∀ t, P (.app .s t) = φ (P t)) :
    ∀ depth t,
      b10NeighborhoodEval P depth (.app .s t) =
        b10NeighborhoodLift φ depth (b10NeighborhoodEval P depth t) := by
  intro depth
  induction depth with
  | zero =>
      intro t
      exact hbase t
  | succ depth ih =>
      intro t
      change (b10NeighborhoodEval P depth (.app .s t),
          b10StepImage (b10NeighborhoodEval P depth) (.app .s t)) =
        (b10NeighborhoodLift φ depth (b10NeighborhoodEval P depth t),
          Set.image (b10NeighborhoodLift φ depth)
            (b10StepImage (b10NeighborhoodEval P depth) t))
      apply Prod.ext
      · exact ih t
      · exact b10_step_image_leftS (b10NeighborhoodEval P depth)
          (b10NeighborhoodLift φ depth) ih t

/-! # B10: finite automata for single-hole projections

Given a regular tree language over inert holes, this module constructs the
finite product state that records both the erased-tree state and the set of
states obtained by retaining exactly one hole occurrence. This is the
automata-level reduction used by the single-origin characterization of the
unbounded predecessor language.
-/

def b10EraseHoles : Template → Template
  | .s => .s
  | .hole _ => .s
  | .app l r => .app (b10EraseHoles l) (b10EraseHoles r)

/-- All projections that retain one hole occurrence and erase the rest. -/
def b10SingleHoleProjections : Template → List Template
  | .s => []
  | .hole _ => [.hole 0]
  | .app l r =>
      (b10SingleHoleProjections l).map
          (fun p => .app p (b10EraseHoles r)) ++
        (b10SingleHoleProjections r).map
          (fun p => .app (b10EraseHoles l) p)

def b10HoleCount : Template → ℕ
  | .s => 0
  | .hole _ => 1
  | .app l r => b10HoleCount l + b10HoleCount r

theorem b10_hole_count_erasure (t : Template) :
    b10HoleCount (b10EraseHoles t) = 0 := by
  induction t with
  | s => rfl
  | hole i => rfl
  | app l r ihl ihr => simp [b10EraseHoles, b10HoleCount, ihl, ihr]

theorem b10_single_hole_projection_count {t p : Template}
    (hp : p ∈ b10SingleHoleProjections t) : b10HoleCount p = 1 := by
  induction t generalizing p with
  | s => simp [b10SingleHoleProjections] at hp
  | hole i =>
      have : p = .hole 0 := by simpa [b10SingleHoleProjections] using hp
      subst p
      rfl
  | app l r ihl ihr =>
      simp only [b10SingleHoleProjections, List.mem_append, List.mem_map] at hp
      rcases hp with hp | hp
      · rcases hp with ⟨p', hp', rfl⟩
        have hc := ihl hp'
        simp [b10HoleCount, hc, b10_hole_count_erasure]
      · rcases hp with ⟨p', hp', rfl⟩
        have hc := ihr hp'
        simp [b10HoleCount, hc, b10_hole_count_erasure]

/-- Retain every current residual copy of one origin label, erasing other
origins to S. Distinct initial holes should receive distinct labels. -/
def b10ProjectOrigin (origin : ℕ) : Template → Template
  | .s => .s
  | .hole i => if i = origin then .hole 0 else .s
  | .app l r => .app (b10ProjectOrigin origin l) (b10ProjectOrigin origin r)

def b10HasOrigin : Template → ℕ → Prop
  | .s, _ => False
  | .hole i, origin => i = origin
  | .app l r, origin => b10HasOrigin l origin ∨ b10HasOrigin r origin

def b10OriginSet : Template → Finset ℕ
  | .s => ∅
  | .hole i => {i}
  | .app l r => b10OriginSet l ∪ b10OriginSet r

/-- Associate each syntactic hole occurrence with the one-occurrence
projection that retains it. The label is carried only to relate this list to
the origin-indexed projections. -/
def b10OccurrenceOriginProjections : Template → List (ℕ × Template)
  | .s => []
  | .hole i => [(i, .hole 0)]
  | .app l r =>
      (b10OccurrenceOriginProjections l).map
          (fun x => (x.1, .app x.2 (b10EraseHoles r))) ++
        (b10OccurrenceOriginProjections r).map
          (fun x => (x.1, .app (b10EraseHoles l) x.2)
          )

def b10DistinctOrigins : Template → Prop
  | .s => True
  | .hole _ => True
  | .app l r =>
      b10DistinctOrigins l ∧ b10DistinctOrigins r ∧
        Disjoint (b10OriginSet l) (b10OriginSet r)

def b10MapLabels (f : ℕ → ℕ) : Template → Template
  | .s => .s
  | .hole i => .hole (f i)
  | .app l r => .app (b10MapLabels f l) (b10MapLabels f r)

theorem b10_origin_set_map_labels (f : ℕ → ℕ) (t : Template) :
    b10OriginSet (b10MapLabels f t) = (b10OriginSet t).image f := by
  induction t with
  | s => simp [b10MapLabels, b10OriginSet]
  | hole i => simp [b10MapLabels, b10OriginSet]
  | app l r ihl ihr =>
      simp only [b10MapLabels, b10OriginSet, ihl, ihr, Finset.image_union]

theorem b10_distinct_map_labels {f : ℕ → ℕ} (hf : Function.Injective f)
    (t : Template) (h : b10DistinctOrigins t) :
    b10DistinctOrigins (b10MapLabels f t) := by
  induction t with
  | s => exact True.intro
  | hole i => exact True.intro
  | app l r ihl ihr =>
      rcases h with ⟨hl, hr, hdisj⟩
      refine ⟨ihl hl, ihr hr, ?_⟩
      rw [b10_origin_set_map_labels, b10_origin_set_map_labels]
      apply Finset.disjoint_left.mpr
      intro x hx hy
      rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨b, hb, hab⟩
      have : a = b := hf hab.symm
      subst b
      exact Finset.disjoint_left.mp hdisj ha hb

def b10FreshOccurrences : Template → Template
  | .s => .s
  | .hole _ => .hole 0
  | .app l r =>
      .app (b10MapLabels (fun i => 2 * i) (b10FreshOccurrences l))
        (b10MapLabels (fun i => 2 * i + 1) (b10FreshOccurrences r))

/-- Two templates have the same tree shape when hole labels are ignored. -/
inductive b10SameShape : Template → Template → Prop where
  | s : b10SameShape .s .s
  | hole (i j : ℕ) : b10SameShape (.hole i) (.hole j)
  | app {l₁ r₁ l₂ r₂ : Template} :
      b10SameShape l₁ l₂ → b10SameShape r₁ r₂ →
      b10SameShape (.app l₁ r₁) (.app l₂ r₂)

theorem b10_map_labels_shape {f : ℕ → ℕ} {t u : Template}
    (h : b10SameShape t u) :
    b10SameShape (b10MapLabels f t) (b10MapLabels f u) := by
  induction h with
  | s => exact b10SameShape.s
  | hole i j => exact b10SameShape.hole (f i) (f j)
  | app hl hr ihl ihr => exact b10SameShape.app ihl ihr

theorem b10_map_labels_right {f : ℕ → ℕ} {t u : Template}
    (h : b10SameShape t u) : b10SameShape t (b10MapLabels f u) := by
  induction h with
  | s => exact b10SameShape.s
  | hole i j => exact b10SameShape.hole i (f j)
  | app hl hr ihl ihr => exact b10SameShape.app ihl ihr

theorem b10_erase_holes_same_shape {t u : Template}
    (h : b10SameShape t u) : b10EraseHoles t = b10EraseHoles u := by
  induction h with
  | s => rfl
  | hole i j => rfl
  | app hl hr ihl ihr => simp [b10EraseHoles, ihl, ihr]

theorem b10_single_hole_projections_same_shape {t u : Template}
    (h : b10SameShape t u) :
    b10SingleHoleProjections t = b10SingleHoleProjections u := by
  induction h with
  | s => rfl
  | hole i j => rfl
  | app hl hr ihl ihr =>
      simp [b10SingleHoleProjections, ihl, ihr,
        b10_erase_holes_same_shape hl, b10_erase_holes_same_shape hr]

theorem b10_shape_map_self (f : ℕ → ℕ) (t : Template) :
    b10SameShape t (b10MapLabels f t) := by
  induction t with
  | s => exact b10SameShape.s
  | hole i => exact b10SameShape.hole i (f i)
  | app l r ihl ihr => exact b10SameShape.app ihl ihr

theorem b10_same_shape_trans {t u v : Template}
    (htu : b10SameShape t u) (huv : b10SameShape u v) :
    b10SameShape t v := by
  induction htu generalizing v with
  | s => cases huv; exact b10SameShape.s
  | hole i j => cases huv with
      | hole _ k => exact b10SameShape.hole i k
  | app hl hr ihl ihr =>
      cases huv with
      | app hleft hright => exact b10SameShape.app (ihl hleft) (ihr hright)

theorem b10_fresh_occurrences_same_shape (t : Template) :
    b10SameShape t (b10FreshOccurrences t) := by
  induction t with
  | s => exact b10SameShape.s
  | hole i => exact b10SameShape.hole i 0
  | app l r ihl ihr =>
      refine b10SameShape.app ?_ ?_
      · exact b10_map_labels_right (f := fun i => 2 * i) ihl
      · exact b10_map_labels_right (f := fun i => 2 * i + 1) ihr

theorem b10_fresh_occurrences_distinct (t : Template) :
    b10DistinctOrigins (b10FreshOccurrences t) := by
  induction t with
  | s => exact True.intro
  | hole i => exact True.intro
  | app l r ihl ihr =>
      have heven : Function.Injective (fun i : ℕ => 2 * i) := by
        intro a b hab
        dsimp at hab
        omega
      have hodd : Function.Injective (fun i : ℕ => 2 * i + 1) := by
        intro a b hab
        dsimp at hab
        omega
      refine ⟨b10_distinct_map_labels heven _ ihl,
        b10_distinct_map_labels hodd _ ihr, ?_⟩
      rw [b10_origin_set_map_labels, b10_origin_set_map_labels]
      apply Finset.disjoint_left.mpr
      intro n hnEven hnOdd
      rcases Finset.mem_image.mp hnEven with ⟨a, _, rfl⟩
      rcases Finset.mem_image.mp hnOdd with ⟨b, _, hab⟩
      omega

theorem b10_same_shape_eval {t u : Template} (h : b10SameShape t u) :
    symbolicEval 0 1 gOp t = symbolicEval 0 1 gOp u := by
  induction h with
  | s => rfl
  | hole i j => rfl
  | app hl hr ihl ihr => simp [symbolicEval, ihl, ihr]

theorem b10_same_shape_step {t u v : Template}
    (hshape : b10SameShape t u) (hstep : SymbolicStep t v) :
    ∃ w, SymbolicStep u w ∧ b10SameShape v w := by
  induction hstep generalizing u with
  | root x y z =>
      cases hshape with
      | app hxy hz =>
        cases hxy with
        | app hleft hy =>
          cases hleft with
          | app hs hx =>
            cases hs with
            | s =>
              refine ⟨_, SymbolicStep.root _ _ _, ?_⟩
              exact b10SameShape.app (b10SameShape.app hx hz)
                (b10SameShape.app hy hz)
  | @left a b r hstep ih =>
      cases hshape with
      | app ha hr =>
        obtain ⟨w, hw, hbw⟩ := ih ha
        exact ⟨.app w _, SymbolicStep.left _ hw,
          b10SameShape.app hbw hr⟩
  | @right l a b hstep ih =>
      cases hshape with
      | app hl ha =>
        obtain ⟨w, hw, hbw⟩ := ih ha
        exact ⟨.app _ w, SymbolicStep.right _ hw,
          b10SameShape.app hl hbw⟩

theorem b10_same_shape_symm {t u : Template}
    (h : b10SameShape t u) : b10SameShape u t := by
  induction h with
  | s => exact b10SameShape.s
  | hole i j => exact b10SameShape.hole j i
  | app hl hr ihl ihr => exact b10SameShape.app ihl ihr

theorem b10_same_shape_steps {t u v : Template}
    (hshape : b10SameShape t u) (hsteps : SymbolicSteps t v) :
    ∃ w, SymbolicSteps u w ∧ b10SameShape v w := by
  induction hsteps generalizing u with
  | refl _ => exact ⟨u, SymbolicSteps.refl u, hshape⟩
  | @next a b c hstep htail ih =>
      obtain ⟨b', hb', hbb'⟩ := b10_same_shape_step hshape hstep
      obtain ⟨c', hc', hcc'⟩ := ih hbb'
      exact ⟨c', SymbolicSteps.next hb' hc', hcc'⟩

theorem b10_occurrence_projection_list (t : Template) :
    (b10OccurrenceOriginProjections t).map Prod.snd =
      b10SingleHoleProjections t := by
  induction t with
  | s => rfl
  | hole i => rfl
  | app l r ihl ihr =>
      have hleft (xs : List (ℕ × Template)) :
          (xs.map (fun x => (x.1, Template.app x.2 (b10EraseHoles r)))).map Prod.snd =
            (xs.map Prod.snd).map (fun p : Template => Template.app p (b10EraseHoles r)) := by
        simp [List.map_map, Function.comp_def]
      have hright (xs : List (ℕ × Template)) :
          (xs.map (fun x => (x.1, Template.app (b10EraseHoles l) x.2))).map Prod.snd =
            (xs.map Prod.snd).map (fun p : Template => Template.app (b10EraseHoles l) p) := by
        simp [List.map_map, Function.comp_def]
      simp only [b10OccurrenceOriginProjections, b10SingleHoleProjections,
        List.map_append]
      rw [hleft, hright, ihl, ihr]

theorem b10_origin_pair_set (t : Template) :
    b10OriginSet t =
      ((b10OccurrenceOriginProjections t).map Prod.fst).toFinset := by
  induction t with
  | s => rfl
  | hole i => simp [b10OriginSet, b10OccurrenceOriginProjections]
  | app l r ihl ihr =>
      simp [b10OriginSet, b10OccurrenceOriginProjections, ihl, ihr,
        List.toFinset_append, List.map_map, Function.comp_def]

theorem b10_project_absent_eq_erasure (origin : ℕ) (t : Template)
    (h : origin ∉ b10OriginSet t) :
    b10ProjectOrigin origin t = b10EraseHoles t := by
  induction t with
  | s => rfl
  | hole i =>
      simpa [b10OriginSet, b10ProjectOrigin, b10EraseHoles, eq_comm] using h
  | app l r ihl ihr =>
      have hl : origin ∉ b10OriginSet l := by
        intro hm
        apply h
        exact Finset.mem_union_left _ hm
      have hr : origin ∉ b10OriginSet r := by
        intro hm
        apply h
        exact Finset.mem_union_right _ hm
      simp [b10ProjectOrigin, b10EraseHoles, ihl hl, ihr hr]

theorem b10_occurrence_origin_projection_correct (t : Template)
    (hunique : b10DistinctOrigins t) :
    ∀ origin p, (origin, p) ∈ b10OccurrenceOriginProjections t →
      b10ProjectOrigin origin t = p := by
  induction t with
  | s => simp [b10OccurrenceOriginProjections]
  | hole i =>
      intro origin p hp
      simp only [b10OccurrenceOriginProjections, List.mem_singleton] at hp
      cases hp
      simp [b10ProjectOrigin]
  | app l r ihl ihr =>
      rcases hunique with ⟨hleftUnique, hrightUnique, hdisjoint⟩
      intro origin p hp
      simp only [b10OccurrenceOriginProjections, List.mem_append] at hp
      rcases hp with hp | hp
      · simp only [List.mem_map] at hp
        rcases hp with ⟨⟨i, q⟩, hmem, heq⟩
        simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl⟩
        have hiLeft : i ∈ b10OriginSet l := by
          rw [b10_origin_pair_set]
          apply List.mem_toFinset.mpr
          exact List.mem_map.mpr ⟨(i, q), hmem, rfl⟩
        have hiNotRight : i ∉ b10OriginSet r := Finset.disjoint_left.mp hdisjoint hiLeft
        have hleft := ihl hleftUnique i q hmem
        have hright := b10_project_absent_eq_erasure i r hiNotRight
        simp [b10ProjectOrigin, hleft, hright]
      · simp only [List.mem_map] at hp
        rcases hp with ⟨⟨i, q⟩, hmem, heq⟩
        simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl⟩
        have hiRight : i ∈ b10OriginSet r := by
          rw [b10_origin_pair_set]
          apply List.mem_toFinset.mpr
          exact List.mem_map.mpr ⟨(i, q), hmem, rfl⟩
        have hiNotLeft : i ∉ b10OriginSet l := Finset.disjoint_right.mp hdisjoint hiRight
        have hright := ihr hrightUnique i q hmem
        have hleft := b10_project_absent_eq_erasure i l hiNotLeft
        simp [b10ProjectOrigin, hleft, hright]

theorem b10_occurrence_pair_for_projection {t p : Template}
    (hp : p ∈ b10SingleHoleProjections t) :
    ∃ origin, ∃ q, (origin, q) ∈ b10OccurrenceOriginProjections t ∧ q = p := by
  have hp' : p ∈ (b10OccurrenceOriginProjections t).map Prod.snd := by
    rw [b10_occurrence_projection_list]
    exact hp
  rcases List.mem_map.mp hp' with ⟨pair, hpair, hq⟩
  exact ⟨pair.1, pair.2, hpair, hq⟩

theorem b10_occurrence_pair_for_origin {t : Template} {origin : ℕ}
    (hi : origin ∈ b10OriginSet t) :
    ∃ p, (origin, p) ∈ b10OccurrenceOriginProjections t := by
  have hi' : origin ∈ (b10OccurrenceOriginProjections t).map Prod.fst := by
    have hset := b10_origin_pair_set t
    rw [hset] at hi
    exact List.mem_toFinset.mp hi
  rcases List.mem_map.mp hi' with ⟨pair, hpair, hfst⟩
  cases pair with
  | mk i p =>
      simp only [Prod.fst] at hfst
      subst i
      exact ⟨p, hpair⟩

/-- Erase every origin outside a selected finite set, preserving the labels
that remain so the restriction can be split recursively. -/
def b10RestrictOrigins (keep : Finset ℕ) : Template → Template
  | .s => .s
  | .hole i => if i ∈ keep then .hole i else .s
  | .app l r => .app (b10RestrictOrigins keep l) (b10RestrictOrigins keep r)

theorem b10_restrict_origin_set (keep : Finset ℕ) (t : Template) :
    b10OriginSet (b10RestrictOrigins keep t) = b10OriginSet t ∩ keep := by
  induction t with
  | s => simp [b10OriginSet, b10RestrictOrigins]
  | hole i => by_cases hi : i ∈ keep <;> simp [b10OriginSet, b10RestrictOrigins, hi]
  | app l r ihl ihr => simp [b10OriginSet, b10RestrictOrigins, ihl, ihr,
      Finset.union_inter_distrib_right]

theorem b10_project_restriction_eq (origin : ℕ) (keep : Finset ℕ)
    (hin : origin ∈ keep) (t : Template) :
    b10ProjectOrigin origin (b10RestrictOrigins keep t) =
      b10ProjectOrigin origin t := by
  induction t with
  | s => rfl
  | hole i =>
      by_cases hi : i = origin
      · subst i
        simp [b10ProjectOrigin, b10RestrictOrigins, hin]
      · by_cases hk : i ∈ keep <;>
          simp [b10ProjectOrigin, b10RestrictOrigins, hi, hk]
  | app l r ihl ihr => simp [b10ProjectOrigin, b10RestrictOrigins, ihl, ihr]

theorem b10_hasOrigin_iff_mem_originSet (t : Template) (origin : ℕ) :
    b10HasOrigin t origin ↔ origin ∈ b10OriginSet t := by
  induction t with
  | s => simp [b10HasOrigin, b10OriginSet]
  | hole i => simp [b10HasOrigin, b10OriginSet, eq_comm]
  | app l r ihl ihr => simp [b10HasOrigin, b10OriginSet, ihl, ihr]

theorem b10_has_origin_preserved_backward {a b : Template}
    (h : SymbolicStep a b) {origin : ℕ} :
    b10HasOrigin b origin → b10HasOrigin a origin := by
  induction h with
  | root x y z =>
      simp only [b10HasOrigin]
      tauto
  | left r hs ih =>
      simp only [b10HasOrigin]
      intro hb
      rcases hb with hb | hr
      · exact Or.inl (ih hb)
      · exact Or.inr hr
  | right l hs ih =>
      simp only [b10HasOrigin]
      intro hb
      rcases hb with hl | hb
      · exact Or.inl hl
      · exact Or.inr (ih hb)

theorem b10_has_origin_steps_preserved_backward {a b : Template}
    (h : SymbolicSteps a b) {origin : ℕ} :
    b10HasOrigin b origin → b10HasOrigin a origin := by
  induction h with
  | refl _ => exact id
  | next hs ht ih => exact b10_has_origin_preserved_backward hs ∘ ih

theorem b10_unsafe_has_projected_origin {t : Template} (h : Unsafe t) :
    ∃ origin, b10HasOrigin t origin ∧
      Unsafe (b10ProjectOrigin origin t) := by
  induction t with
  | s => simp [Unsafe] at h
  | hole i => simp [Unsafe] at h
  | app l r ihl ihr =>
      simp only [Unsafe] at h
      rcases h with hh | hl | hr
      · cases l with
        | s => simp [isHole] at hh
        | hole i =>
            refine ⟨i, ?_, ?_⟩
            · simp [b10HasOrigin]
            · simp [b10ProjectOrigin, Unsafe, isHole]
        | app a b => simp [isHole] at hh
      · rcases ihl hl with ⟨origin, hhas, hbad⟩
        exact ⟨origin, Or.inl hhas, Or.inr (Or.inl hbad)⟩
      · rcases ihr hr with ⟨origin, hhas, hbad⟩
        exact ⟨origin, Or.inr hhas, Or.inr (Or.inr hbad)⟩

theorem b10_project_origin_preserves_step {origin : ℕ} {a b : Template}
    (h : SymbolicStep a b) :
    SymbolicStep (b10ProjectOrigin origin a) (b10ProjectOrigin origin b) := by
  induction h with
  | root x y z =>
      simp only [b10ProjectOrigin]
      exact SymbolicStep.root _ _ _
  | left r hs ih =>
      simpa [b10ProjectOrigin] using
        (SymbolicStep.left (b10ProjectOrigin origin r) ih)
  | right l hs ih =>
      simpa [b10ProjectOrigin] using
        (SymbolicStep.right (b10ProjectOrigin origin l) ih)

theorem b10_project_origin_preserves_steps {origin : ℕ} {a b : Template}
    (h : SymbolicSteps a b) :
    SymbolicSteps (b10ProjectOrigin origin a) (b10ProjectOrigin origin b) := by
  induction h with
  | refl t => exact SymbolicSteps.refl _
  | next hstep hsteps ih =>
      exact SymbolicSteps.next
        (b10_project_origin_preserves_step hstep) ih

private theorem b10_projected_redex_shape {origin : ℕ} {a x y z : Template}
    (hproj : b10ProjectOrigin origin a = .app (.app (.app .s x) y) z) :
    ∃ head x' y' z', a = .app (.app (.app head x') y') z' ∧
      b10ProjectOrigin origin head = .s ∧
      b10ProjectOrigin origin x' = x ∧
      b10ProjectOrigin origin y' = y ∧
      b10ProjectOrigin origin z' = z := by
  cases a with
  | s => simp [b10ProjectOrigin] at hproj
  | hole i =>
      simp only [b10ProjectOrigin] at hproj
      split at hproj <;> cases hproj
  | app l r =>
      injection hproj with hl hr
      cases l with
      | s => simp [b10ProjectOrigin] at hl
      | hole i =>
          simp only [b10ProjectOrigin] at hl
          split at hl <;> cases hl
      | app ll lr =>
          injection hl with hll hlr
          cases ll with
          | s => simp [b10ProjectOrigin] at hll
          | hole i =>
              simp only [b10ProjectOrigin] at hll
              split at hll <;> cases hll
          | app head arg =>
              injection hll with hhead harg
              exact ⟨head, arg, lr, r, rfl, hhead, harg, hlr, hr⟩

private theorem b10_safe_projected_redex_head {origin : ℕ}
    {head x y z : Template}
    (hsafe : ¬ Unsafe (.app (.app (.app head x) y) z))
    (hhead : b10ProjectOrigin origin head = .s) : head = .s := by
  cases head with
  | s => rfl
  | hole i =>
      apply False.elim (hsafe ?_)
      simp [Unsafe, isHole]
  | app l r => simp [b10ProjectOrigin] at hhead

theorem b10_project_origin_lift_step {origin : ℕ} {a p q : Template}
    (hsafe : ¬ Unsafe a)
    (hproj : b10ProjectOrigin origin a = p)
    (hstep : SymbolicStep p q) :
    ∃ b, SymbolicStep a b ∧ b10ProjectOrigin origin b = q := by
  induction hstep generalizing a with
  | root x y z =>
      obtain ⟨head, x', y', z', rfl, hhead, hx, hy, hz⟩ :=
        b10_projected_redex_shape hproj
      have hheadS := b10_safe_projected_redex_head hsafe hhead
      subst head
      refine ⟨.app (.app x' z') (.app y' z'), SymbolicStep.root x' y' z', ?_⟩
      simp [b10ProjectOrigin, hx, hy, hz]
  | left r h ih =>
      cases a with
      | s => simp [b10ProjectOrigin] at hproj
      | hole i =>
          simp only [b10ProjectOrigin] at hproj
          split at hproj <;> cases hproj
      | app l rr =>
          injection hproj with hl hr
          have hsafeL : ¬ Unsafe l := by
            intro hu
            apply hsafe
            simp [Unsafe]
            exact Or.inr (Or.inl hu)
          obtain ⟨b, hstep', hb⟩ := ih hsafeL hl
          refine ⟨.app b rr, SymbolicStep.left rr hstep', ?_⟩
          simp only [b10ProjectOrigin, hr]
          exact congrArg (fun t : Template => Template.app t r) hb
  | right l h ih =>
      cases a with
      | s => simp [b10ProjectOrigin] at hproj
      | hole i =>
          simp only [b10ProjectOrigin] at hproj
          split at hproj <;> cases hproj
      | app ll r =>
          injection hproj with hl hr
          have hsafeR : ¬ Unsafe r := by
            intro hu
            apply hsafe
            simp [Unsafe]
            exact Or.inr (Or.inr hu)
          obtain ⟨b, hstep', hb⟩ := ih hsafeR hr
          refine ⟨.app ll b, SymbolicStep.right ll hstep', ?_⟩
          simp only [b10ProjectOrigin, hl]
          exact congrArg (fun t : Template => Template.app l t) hb

theorem b10_project_origin_lift_steps {origin : ℕ} {a p q : Template}
    (hsafe : ∀ u, SymbolicSteps a u → ¬ Unsafe u)
    (hproj : b10ProjectOrigin origin a = p)
    (hsteps : SymbolicSteps p q) :
    ∃ b, SymbolicSteps a b ∧ b10ProjectOrigin origin b = q := by
  induction hsteps generalizing a with
  | refl t => exact ⟨a, SymbolicSteps.refl a, hproj⟩
  | next hstep hrest ih =>
      obtain ⟨b, hb, hbproj⟩ :=
        b10_project_origin_lift_step (hsafe a (SymbolicSteps.refl a)) hproj hstep
      let hbSteps : SymbolicSteps a b :=
        SymbolicSteps.next hb (SymbolicSteps.refl b)
      obtain ⟨c, hc, hcproj⟩ := ih
        (fun u hu => hsafe u (symbolic_steps_trans hbSteps hu)) hbproj
      exact ⟨c, symbolic_steps_trans hbSteps hc, hcproj⟩

theorem b10_projected_path_lifts_from_protected {origin : ℕ}
    {t u : Template} (ht : PermanentlyProtected t)
    (hs : SymbolicSteps (b10ProjectOrigin origin t) u) :
    ∃ v, SymbolicSteps t v ∧ b10ProjectOrigin origin v = u := by
  exact b10_project_origin_lift_steps (fun v hv => ht v hv) rfl hs

def b10Eventually {L : Template → Prop} (t : Template) : Prop :=
  ∃ u, SymbolicSteps t u ∧ L u

/-- A finite witness to membership in a predecessor language projects to a
finite witness whenever the target is closed under the same origin projection.
This is the forward half of the W2-AA single-origin reduction. -/
theorem b10_eventually_projects {L : Template → Prop} {origin : ℕ}
    (hL : ∀ u, L u → L (b10ProjectOrigin origin u)) {t : Template}
    (ht : b10Eventually (L := L) t) :
    b10Eventually (L := L) (b10ProjectOrigin origin t) := by
  rcases ht with ⟨u, hsteps, htarget⟩
  exact ⟨b10ProjectOrigin origin u,
    b10_project_origin_preserves_steps hsteps, hL u htarget⟩

theorem b10_erase_holes_eval {Q : Type} (s0 h0 : Q) (op : Q → Q → Q)
    (t : Template) :
    symbolicEval s0 h0 op (b10EraseHoles t) =
      eval s0 op (eraseTemplate t) := by
  induction t with
  | s => rfl
  | hole i => rfl
  | app l r ihl ihr =>
      simp [b10EraseHoles, eraseTemplate, symbolicEval, eval, ihl, ihr]

/-- Bottom-up product: erased state and the finite set of one-hole states. -/
def b10SingleMarkEval {Q : Type} [DecidableEq Q]
    (s0 h0 : Q) (op : Q → Q → Q) : Template → Q × Finset Q
  | .s => (s0, ∅)
  | .hole _ => (s0, {h0})
  | .app l r =>
      let vl := b10SingleMarkEval s0 h0 op l
      let vr := b10SingleMarkEval s0 h0 op r
      (op vl.1 vr.1,
        (vl.2.image (fun q => op q vr.1)) ∪
          (vr.2.image (fun q => op vl.1 q)))

theorem b10_single_mark_erased_state {Q : Type} [DecidableEq Q]
    (s0 h0 : Q) (op : Q → Q → Q) (t : Template) :
    (b10SingleMarkEval s0 h0 op t).1 =
      symbolicEval s0 h0 op (b10EraseHoles t) := by
  induction t with
  | s => rfl
  | hole i => rfl
  | app l r ihl ihr =>
      simp [b10SingleMarkEval, b10EraseHoles, symbolicEval, ihl, ihr]

theorem b10_image_toFinset_map {Q : Type} [DecidableEq Q]
    (f : Q → Q) (xs : List Q) :
    Finset.image f xs.toFinset = (xs.map f).toFinset := by
  ext q
  simp [List.mem_toFinset]

theorem b10_single_mark_states_exact {Q : Type} [DecidableEq Q]
    (s0 h0 : Q) (op : Q → Q → Q) (t : Template) :
    (b10SingleMarkEval s0 h0 op t).2 =
      ((b10SingleHoleProjections t).map (symbolicEval s0 h0 op)).toFinset := by
  induction t with
  | s => simp [b10SingleMarkEval, b10SingleHoleProjections]
  | hole i => simp [b10SingleMarkEval, b10SingleHoleProjections, symbolicEval]
  | app l r ihl ihr =>
      simp [b10SingleMarkEval, b10SingleHoleProjections, ihl, ihr,
        b10_single_mark_erased_state, b10_erase_holes_eval,
        b10_image_toFinset_map, List.map_map, Function.comp_def,
        List.toFinset_append, symbolicEval]

/-- The finite product automaton accepts exactly when every one-hole
projection is accepted by the original algebra. -/
def b10AllSingleMarkAccepts {Q : Type} [DecidableEq Q]
    (accept : Q → Bool) (st : Q × Finset Q) : Bool :=
  decide (∀ q ∈ st.2, accept q = true)

theorem b10_single_mark_acceptance_exact {Q : Type} [DecidableEq Q]
    (s0 h0 : Q) (op : Q → Q → Q) (accept : Q → Bool) (t : Template) :
    b10AllSingleMarkAccepts accept (b10SingleMarkEval s0 h0 op t) = true ↔
      ∀ p ∈ b10SingleHoleProjections t,
        accept (symbolicEval s0 h0 op p) = true := by
  rw [b10AllSingleMarkAccepts, b10_single_mark_states_exact]
  simp [List.mem_toFinset]

theorem b10_single_mark_product_state_finite {Q : Type} [Fintype Q]
    [DecidableEq Q] : Finite (Q × Finset Q) := by
  infer_instance

/-! ## The two-origin law for the fixed G algebra

The tuples below are the exact reachable product states for two independent
hole groups: coordinate one retains both groups, and coordinates two and
three retain one group each. The list is emitted in deterministic discovery
order by `b10_mark_triples.rs`. Closure and acceptance are checked below in
Lean, so the Rust run supplies the finite candidate set, not the proof.
-/

abbrev B10GMarkTriple := Fin 26 × Fin 26 × Fin 26

def b10GMarkTriples : List B10GMarkTriple := [
  (0, 0, 0), (1, 1, 0), (1, 0, 1), (2, 2, 2), (3, 3, 2), (4, 4, 2),
  (3, 2, 3), (4, 2, 4), (3, 4, 3), (3, 3, 4), (5, 5, 5), (6, 6, 6),
  (1, 1, 5), (3, 3, 6), (1, 5, 1), (3, 6, 3), (3, 3, 5), (3, 3, 1),
  (3, 3, 3), (4, 4, 6), (1, 1, 1), (4, 4, 5), (3, 5, 3), (3, 1, 3),
  (4, 6, 4), (4, 5, 4), (1, 4, 1), (1, 1, 4), (7, 7, 7), (3, 3, 7),
  (3, 7, 3), (8, 8, 8), (3, 3, 8), (1, 1, 8), (3, 8, 3), (1, 8, 1),
  (9, 9, 9), (10, 10, 10), (11, 11, 11), (1, 1, 10), (3, 3, 11),
  (1, 10, 1), (3, 11, 3), (12, 12, 12), (3, 3, 12), (13, 13, 8),
  (1, 1, 12), (3, 12, 3), (13, 8, 13), (1, 12, 1), (3, 13, 3), (3, 3, 13),
  (14, 14, 14), (4, 4, 7), (3, 3, 9), (1, 1, 9), (3, 3, 14), (3, 3, 10),
  (4, 7, 4), (3, 9, 3), (1, 9, 1), (3, 14, 3), (3, 10, 3), (4, 4, 11),
  (4, 4, 12), (1, 1, 13), (1, 1, 14), (4, 4, 4), (4, 11, 4), (4, 12, 4),
  (1, 13, 1), (1, 14, 1), (15, 15, 15), (16, 16, 16), (1, 1, 15),
  (3, 3, 16), (1, 15, 1), (3, 16, 3), (17, 17, 17), (3, 3, 17),
  (18, 18, 9), (1, 1, 17), (3, 17, 3), (18, 9, 18), (1, 17, 1),
  (3, 18, 3), (3, 3, 18), (1, 18, 1), (1, 1, 18), (3, 3, 15), (3, 15, 3),
  (4, 4, 16), (4, 16, 4), (19, 19, 19), (3, 3, 19), (3, 19, 3), (20, 20, 20),
  (21, 21, 21), (1, 1, 20), (3, 3, 21), (1, 20, 1), (3, 21, 3),
  (22, 22, 22), (3, 3, 22), (1, 1, 22), (3, 22, 3), (1, 22, 1),
  (3, 3, 20), (3, 20, 3), (4, 4, 17), (4, 17, 4), (4, 4, 21), (4, 4, 22),
  (13, 13, 13), (18, 18, 18), (4, 21, 4), (4, 22, 4), (23, 23, 23),
  (3, 3, 23), (1, 1, 23), (3, 23, 3), (1, 23, 1), (24, 24, 24),
  (3, 3, 24), (1, 1, 24), (3, 24, 3), (1, 24, 1), (18, 18, 14),
  (18, 14, 18), (4, 4, 24), (4, 24, 4), (25, 25, 19), (25, 19, 25),
  (3, 25, 3), (3, 3, 25), (25, 25, 25)
]

def b10GMarkAt (i : Fin 136) : B10GMarkTriple := b10GMarkTriples.getD i.val (0, 0, 0)

def b10GMarkOp (x y : B10GMarkTriple) : B10GMarkTriple :=
  (gOp x.1 y.1, gOp x.2.1 y.2.1, gOp x.2.2 y.2.2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_g_mark_table_length : b10GMarkTriples.length = 136 := by
  native_decide +revert

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_g_mark_table_closed (i j : Fin 136) :
    ∃ k : Fin 136, b10GMarkAt k = b10GMarkOp (b10GMarkAt i) (b10GMarkAt j) := by
  native_decide +revert

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_g_mark_table_independent (i : Fin 136) :
    gAccept (b10GMarkAt i).1 ↔
      gAccept (b10GMarkAt i).2.1 ∧ gAccept (b10GMarkAt i).2.2 := by
  native_decide +revert

inductive B10TwoGroupState : B10GMarkTriple → Prop where
  | s : B10TwoGroupState (0, 0, 0)
  | first : B10TwoGroupState (1, 1, 0)
  | second : B10TwoGroupState (1, 0, 1)
  | app {l r : B10GMarkTriple} : B10TwoGroupState l →
      B10TwoGroupState r → B10TwoGroupState (b10GMarkOp l r)

theorem b10_two_group_states_in_table {q : B10GMarkTriple}
    (h : B10TwoGroupState q) : ∃ i : Fin 136, b10GMarkAt i = q := by
  induction h with
  | s => exact ⟨0, by native_decide⟩
  | first => exact ⟨1, by native_decide⟩
  | second => exact ⟨2, by native_decide⟩
  | app hl hr ihl ihr =>
      rcases ihl with ⟨i, rfl⟩
      rcases ihr with ⟨j, rfl⟩
      rcases b10_g_mark_table_closed i j with ⟨k, hk⟩
      exact ⟨k, hk⟩

theorem b10_two_group_mark_independence {q : B10GMarkTriple}
    (h : B10TwoGroupState q) :
    gAccept q.1 ↔ gAccept q.2.1 ∧ gAccept q.2.2 := by
  rcases b10_two_group_states_in_table h with ⟨i, rfl⟩
  exact b10_g_mark_table_independent i

/-- Evaluate a template after retaining exactly the hole labels selected by
`keep`. The hole-free leaf is state 0 and every retained inert mark is state 1. -/
def b10ProjectOriginMap (keep : ℕ → Bool) : Template → Template
  | .s => .s
  | .hole i => if keep i then .hole 0 else .s
  | .app l r => .app (b10ProjectOriginMap keep l) (b10ProjectOriginMap keep r)

def b10MarkedEval (keep : ℕ → Bool) : Template → Fin 26
  | .s => 0
  | .hole i => if keep i then 1 else 0
  | .app l r => gOp (b10MarkedEval keep l) (b10MarkedEval keep r)

theorem b10_marked_eval_eq_symbolicEval (keep : ℕ → Bool) (t : Template) :
    b10MarkedEval keep t =
      symbolicEval 0 1 gOp (b10ProjectOriginMap keep t) := by
  induction t with
  | s => rfl
  | hole i =>
      simp only [b10MarkedEval, b10ProjectOriginMap]
      split <;> rfl
  | app l r ihl ihr => simp [b10MarkedEval, b10ProjectOriginMap,
      symbolicEval, ihl, ihr]

theorem b10_restrict_eval_eq_marked (keep : Finset ℕ) (t : Template) :
    symbolicEval 0 1 gOp (b10RestrictOrigins keep t) =
      b10MarkedEval (fun i => decide (i ∈ keep)) t := by
  induction t with
  | s => rfl
  | hole i => by_cases hi : i ∈ keep <;> simp [b10RestrictOrigins,
      b10MarkedEval, symbolicEval, hi]
  | app l r ihl ihr => simp [b10RestrictOrigins, b10MarkedEval,
      symbolicEval, ihl, ihr]

def b10TwoGroupEval (groupA : ℕ → Bool) (t : Template) : B10GMarkTriple :=
  (b10MarkedEval (fun _ => true) t,
    b10MarkedEval groupA t,
    b10MarkedEval (fun i => !groupA i) t)

theorem b10_two_group_eval_invariant (groupA : ℕ → Bool) (t : Template) :
    B10TwoGroupState (b10TwoGroupEval groupA t) := by
  induction t with
  | s => exact B10TwoGroupState.s
  | hole i =>
      simp only [b10TwoGroupEval]
      cases h : groupA i
      · simpa [b10MarkedEval, h] using B10TwoGroupState.second
      · simpa [b10MarkedEval, h] using B10TwoGroupState.first
  | app l r ihl ihr =>
      change B10TwoGroupState
        (b10GMarkOp (b10TwoGroupEval groupA l) (b10TwoGroupEval groupA r))
      exact B10TwoGroupState.app ihl ihr

theorem b10_two_group_eval_independence (groupA : ℕ → Bool) (t : Template) :
    gAccept (b10TwoGroupEval groupA t).1 ↔
      gAccept (b10TwoGroupEval groupA t).2.1 ∧
        gAccept (b10TwoGroupEval groupA t).2.2 :=
  b10_two_group_mark_independence (b10_two_group_eval_invariant groupA t)

theorem b10_two_group_projection_independence
    (groupA : ℕ → Bool) (t : Template) :
    gAccept (symbolicEval 0 1 gOp (b10ProjectOriginMap (fun _ => true) t)) ↔
      gAccept (symbolicEval 0 1 gOp (b10ProjectOriginMap groupA t)) ∧
      gAccept (symbolicEval 0 1 gOp
        (b10ProjectOriginMap (fun i => !groupA i) t)) := by
  simpa [b10TwoGroupEval, b10_marked_eval_eq_symbolicEval] using
    b10_two_group_eval_independence groupA t

theorem b10_all_marked_eval_eq (t : Template) :
    b10MarkedEval (fun _ => true) t = symbolicEval 0 1 gOp t := by
  induction t with
  | s => rfl
  | hole i => rfl
  | app l r ihl ihr => simp [b10MarkedEval, symbolicEval, ihl, ihr]

theorem b10_project_origin_eq_origin_map (origin : ℕ) (t : Template) :
    b10ProjectOrigin origin t =
      b10ProjectOriginMap (fun i => decide (i = origin)) t := by
  induction t with
  | s => rfl
  | hole i => simp [b10ProjectOrigin, b10ProjectOriginMap]
  | app l r ihl ihr => simp [b10ProjectOrigin, b10ProjectOriginMap, ihl, ihr]

theorem b10_origin_eval_eq_marked (origin : ℕ) (t : Template) :
    symbolicEval 0 1 gOp (b10ProjectOrigin origin t) =
      b10MarkedEval (fun i => decide (i = origin)) t := by
  rw [b10_project_origin_eq_origin_map]
  exact (b10_marked_eval_eq_symbolicEval (fun i => decide (i = origin)) t).symm

theorem b10_g_origin_projection_closed (origin : ℕ) (t : Template)
    (h : gAccept (symbolicEval 0 1 gOp t)) :
    gAccept (symbolicEval 0 1 gOp (b10ProjectOrigin origin t)) := by
  have htwo :=
    b10_two_group_projection_independence (fun i => decide (i = origin)) t
  have hall : gAccept
      (symbolicEval 0 1 gOp (b10ProjectOriginMap (fun _ => true) t)) := by
    rw [← b10_marked_eval_eq_symbolicEval (fun _ => true) t]
    rw [b10_all_marked_eval_eq]
    exact h
  have hgroups := htwo.mp hall
  rw [b10_project_origin_eq_origin_map origin t]
  exact hgroups.1

def b10GPredecessor (t : Template) : Prop :=
  ∃ u, SymbolicSteps t u ∧ gAccept (symbolicEval 0 1 gOp u)

theorem b10_g_predecessor_same_shape {t u : Template}
    (hshape : b10SameShape t u) :
    b10GPredecessor t ↔ b10GPredecessor u := by
  constructor
  · rintro ⟨v, hsteps, haccept⟩
    obtain ⟨v', hv', hvshape⟩ := b10_same_shape_steps hshape hsteps
    rw [b10_same_shape_eval hvshape] at haccept
    exact ⟨v', hv', haccept⟩
  · rintro ⟨v, hsteps, haccept⟩
    obtain ⟨v', hv', hvshape⟩ :=
      b10_same_shape_steps (b10_same_shape_symm hshape) hsteps
    rw [b10_same_shape_eval hvshape] at haccept
    exact ⟨v', hv', haccept⟩

theorem b10_f3_seed_one_hole : b10HoleCount f3Seed = 1 := by
  simp [b10HoleCount, f3Seed, f3D, f3P, f3A]

theorem b10_f3_seed_not_predecessor : ¬ b10GPredecessor f3Seed := by
  rintro ⟨u, hsteps, haccept⟩
  exact f3_no_g_table_descendant hsteps haccept

theorem b10_g_predecessor_projects (origin : ℕ) {t : Template}
    (h : b10GPredecessor t) :
    b10GPredecessor (b10ProjectOrigin origin t) := by
  rcases h with ⟨u, hs, hu⟩
  exact ⟨b10ProjectOrigin origin u, b10_project_origin_preserves_steps hs,
    b10_g_origin_projection_closed origin u hu⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_g_root_accept_closed (x y z : Fin 26)
    (h : gAccept (gOp (gOp (gOp 0 x) y) z)) :
    gAccept (gOp (gOp x z) (gOp y z)) := by
  native_decide +revert

def b10GPureStates : List (Fin 26) :=
  [0, 2, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 19, 20, 21, 22, 23, 24]

def b10GPureAt (i : Fin 20) : Fin 26 := b10GPureStates.getD i.val 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_g_pure_table_length : b10GPureStates.length = 20 := by
  native_decide +revert

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_g_pure_table_closed (i j : Fin 20) :
    ∃ k : Fin 20, b10GPureAt k = gOp (b10GPureAt i) (b10GPureAt j) := by
  native_decide +revert

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_g_pure_table_accepting (i : Fin 20) :
    gAccept (b10GPureAt i) := by
  native_decide +revert

theorem b10_g_pure_eval_in_table (t : Term) :
    ∃ i : Fin 20, b10GPureAt i = eval 0 gOp t := by
  induction t with
  | s => exact ⟨0, by decide⟩
  | app l r ihl ihr =>
      rcases ihl with ⟨i, hi⟩
      rcases ihr with ⟨j, hj⟩
      rcases b10_g_pure_table_closed i j with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      simpa [eval, hi, hj] using hk

theorem b10_g_pure_eval_accepting (t : Term) :
    gAccept (eval 0 gOp t) := by
  rcases b10_g_pure_eval_in_table t with ⟨i, hi⟩
  rw [← hi]
  exact b10_g_pure_table_accepting i

theorem b10_restrict_empty_eq_of_no_origins {t : Template}
    (h : ∀ i, i ∈ b10OriginSet t → False) : b10RestrictOrigins ∅ t = t := by
  induction t with
  | s => rfl
  | hole i => exact False.elim (h i (by simp [b10OriginSet]))
  | app l r ihl ihr =>
      have hl : ∀ i, i ∈ b10OriginSet l → False :=
        fun i hi => h i (Finset.mem_union_left _ hi)
      have hr : ∀ i, i ∈ b10OriginSet r → False :=
        fun i hi => h i (Finset.mem_union_right _ hi)
      simp [b10RestrictOrigins, ihl hl, ihr hr]

theorem b10_marked_eval_empty_eq_erasure (t : Template) :
    b10MarkedEval (fun _ => false) t =
      symbolicEval 0 1 gOp (b10EraseHoles t) := by
  induction t with
  | s => rfl
  | hole i => rfl
  | app l r ihl ihr => simp [b10MarkedEval, b10EraseHoles,
      symbolicEval, ihl, ihr]

theorem b10_eval_erasure_eq_term_eval (t : Template) :
    symbolicEval 0 1 gOp (b10EraseHoles t) =
      eval 0 gOp (eraseTemplate t) := by
  induction t with
  | s => rfl
  | hole i => rfl
  | app l r ihl ihr => simp [b10EraseHoles, eraseTemplate,
      symbolicEval, eval, ihl, ihr]

theorem b10_complement_eval_eq_restriction (a : ℕ) (S : Finset ℕ)
    (ha : a ∉ S) (t : Template) (hcover : b10OriginSet t ⊆ insert a S) :
    symbolicEval 0 1 gOp (b10ProjectOriginMap (fun i => !decide (i = a)) t) =
      symbolicEval 0 1 gOp (b10RestrictOrigins S t) := by
  induction t with
  | s => rfl
  | hole i =>
      have hmem : i ∈ insert a S := hcover (by simp [b10OriginSet])
      by_cases hi : i = a
      · subst i
        simp [b10ProjectOriginMap, b10RestrictOrigins, symbolicEval, ha]
      · have hiS : i ∈ S := by simpa [hi] using hmem
        simp [b10ProjectOriginMap, b10RestrictOrigins, symbolicEval, hi, hiS]
  | app l r ihl ihr =>
      have hcoverL : b10OriginSet l ⊆ insert a S :=
        fun i hi => hcover (Finset.mem_union_left _ hi)
      have hcoverR : b10OriginSet r ⊆ insert a S :=
        fun i hi => hcover (Finset.mem_union_right _ hi)
      simp [b10ProjectOriginMap, b10RestrictOrigins, symbolicEval,
        ihl hcoverL, ihr hcoverR]

/-- G acceptance is determined by the singleton-origin projections. -/
theorem b10_g_accept_from_all_origins (S : Finset ℕ) (t : Template)
    (hcover : b10OriginSet t ⊆ S)
    (hproj : ∀ i ∈ S,
      gAccept (symbolicEval 0 1 gOp (b10ProjectOrigin i t))) :
    gAccept (symbolicEval 0 1 gOp t) := by
  induction S using Finset.induction_on generalizing t with
  | empty =>
      have hno : ∀ i, i ∈ b10OriginSet t → False := by
        intro i hi
        have : i ∈ (∅ : Finset ℕ) := hcover hi
        simp at this
      have hrestrict := b10_restrict_empty_eq_of_no_origins hno
      have heval := b10_restrict_eval_eq_marked (∅ : Finset ℕ) t
      rw [hrestrict] at heval
      have hEval : symbolicEval 0 1 gOp t = eval 0 gOp (eraseTemplate t) := by
        calc
          symbolicEval 0 1 gOp t = b10MarkedEval (fun i => decide (i ∈ (∅ : Finset ℕ))) t := heval
          _ = b10MarkedEval (fun _ => false) t := by simp
          _ = symbolicEval 0 1 gOp (b10EraseHoles t) := b10_marked_eval_empty_eq_erasure t
          _ = eval 0 gOp (eraseTemplate t) := b10_eval_erasure_eq_term_eval t
      rw [hEval]
      exact b10_g_pure_eval_accepting (eraseTemplate t)
  | @insert a S ha ih =>
      let rest := b10RestrictOrigins S t
      have hrestCover : b10OriginSet rest ⊆ S := by
        rw [b10_restrict_origin_set]
        exact Finset.inter_subset_right
      have hrestProj : ∀ i ∈ S,
          gAccept (symbolicEval 0 1 gOp (b10ProjectOrigin i rest)) := by
        intro i hi
        rw [show b10ProjectOrigin i rest = b10ProjectOrigin i t from
          b10_project_restriction_eq i S hi t]
        exact hproj i (Finset.mem_insert_of_mem hi)
      have hrest : gAccept (symbolicEval 0 1 gOp rest) := ih rest hrestCover hrestProj
      have hsingle : gAccept (symbolicEval 0 1 gOp (b10ProjectOrigin a t)) :=
        hproj a (Finset.mem_insert_self a S)
      have hcomplement := b10_complement_eval_eq_restriction a S ha t hcover
      have hfirst : gAccept (symbolicEval 0 1 gOp
          (b10ProjectOriginMap (fun i => decide (i = a)) t)) := by
        simpa [b10_project_origin_eq_origin_map] using hsingle
      have hsecond : gAccept (symbolicEval 0 1 gOp
          (b10ProjectOriginMap (fun i => !decide (i = a)) t)) := by
        simpa [hcomplement] using hrest
      have hsplit := b10_two_group_projection_independence
        (fun i => decide (i = a)) t
      have hall : gAccept (symbolicEval 0 1 gOp
          (b10ProjectOriginMap (fun _ => true) t)) := hsplit.mpr ⟨hfirst, hsecond⟩
      have heq : symbolicEval 0 1 gOp
          (b10ProjectOriginMap (fun _ => true) t) =
          symbolicEval 0 1 gOp t := by
        rw [← b10_marked_eval_eq_symbolicEval (fun _ => true) t,
          b10_all_marked_eval_eq]
      rw [heq] at hall
      exact hall

/-- Any finite family of descendants of one source has a common descendant. -/
theorem b10_finite_descendant_join (S : Finset ℕ) (t : Template)
    (w : ℕ → Template) (h : ∀ i ∈ S, SymbolicSteps t (w i)) :
    ∃ v, SymbolicSteps t v ∧ ∀ i ∈ S, SymbolicSteps (w i) v := by
  induction S using Finset.induction_on generalizing t w with
  | empty => exact ⟨t, SymbolicSteps.refl t, by simp⟩
  | @insert a S ha ih =>
      obtain ⟨v, htv, hjoin⟩ := ih t w (by
        intro i hi
        exact h i (Finset.mem_insert_of_mem hi))
      obtain ⟨d, haw, hvd⟩ := symbolic_steps_confluent (h a (Finset.mem_insert_self a S)) htv
      refine ⟨d, symbolic_steps_trans htv hvd, ?_⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with hia | hiS
      · subst i
        exact haw
      · exact symbolic_steps_trans (hjoin i hiS) hvd

def b10GContextPairs : List (Fin 26 × Fin 26) := [
  (1, 1), (3, 1), (3, 3), (3, 4), (3, 13), (3, 18), (3, 25),
  (4, 4), (5, 5), (7, 7), (8, 8), (9, 9), (9, 19), (10, 10),
  (13, 13), (14, 9), (14, 14), (14, 19), (15, 15), (16, 16),
  (17, 17), (18, 18), (19, 19), (20, 20), (23, 23), (24, 24),
  (25, 25)
]

def b10GContextPairAt (i : Fin 27) : Fin 26 × Fin 26 :=
  b10GContextPairs.getD i.val (0, 0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_g_context_pairs_length : b10GContextPairs.length = 27 := by
  native_decide +revert

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_g_context_root_closed (x y z : Fin 26) :
    ∃ i : Fin 27, b10GContextPairAt i =
      (gOp (gOp (gOp 0 x) y) z, gOp (gOp x z) (gOp y z)) := by
  native_decide +revert

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_g_context_left_closed (i : Fin 27) (r : Fin 26) :
    ∃ j : Fin 27, b10GContextPairAt j =
      (gOp (b10GContextPairAt i).1 r, gOp (b10GContextPairAt i).2 r) := by
  native_decide +revert

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_g_context_right_closed (i : Fin 27) (l : Fin 26) :
    ∃ j : Fin 27, b10GContextPairAt j =
      (gOp l (b10GContextPairAt i).1, gOp l (b10GContextPairAt i).2) := by
  native_decide +revert

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b10_g_context_pair_accepts (i : Fin 27)
    (h : gAccept (b10GContextPairAt i).1) :
    gAccept (b10GContextPairAt i).2 := by
  native_decide +revert

inductive B10GContextPair : Fin 26 → Fin 26 → Prop where
  | root (x y z : Fin 26) :
      B10GContextPair (gOp (gOp (gOp 0 x) y) z)
        (gOp (gOp x z) (gOp y z))
  | left {a b : Fin 26} : B10GContextPair a b →
      (r : Fin 26) → B10GContextPair (gOp a r) (gOp b r)
  | right {a b : Fin 26} : B10GContextPair a b →
      (l : Fin 26) → B10GContextPair (gOp l a) (gOp l b)

theorem b10_g_context_pair_in_table {a b : Fin 26}
    (h : B10GContextPair a b) :
    ∃ i : Fin 27, b10GContextPairAt i = (a, b) := by
  induction h with
  | root x y z => exact b10_g_context_root_closed x y z
  | left hab r ih =>
      rcases ih with ⟨i, hi⟩
      obtain ⟨j, hj⟩ := b10_g_context_left_closed i r
      refine ⟨j, ?_⟩
      rw [hi] at hj
      exact hj
  | right hab l ih =>
      rcases ih with ⟨i, hi⟩
      obtain ⟨j, hj⟩ := b10_g_context_right_closed i l
      refine ⟨j, ?_⟩
      rw [hi] at hj
      exact hj

theorem b10_g_context_pair_accept {a b : Fin 26}
    (h : B10GContextPair a b) (ha : gAccept a) : gAccept b := by
  obtain ⟨i, hi⟩ := b10_g_context_pair_in_table h
  have ha' : gAccept (b10GContextPairAt i).1 := by simpa [hi] using ha
  have hb' := b10_g_context_pair_accepts i ha'
  simpa [hi] using hb'

theorem b10_g_symbolic_step_pair {a b : Template} (h : SymbolicStep a b) :
    B10GContextPair (symbolicEval 0 1 gOp a) (symbolicEval 0 1 gOp b) := by
  induction h with
  | root x y z => exact B10GContextPair.root _ _ _
  | left r hs ih => exact B10GContextPair.left ih (symbolicEval 0 1 gOp r)
  | right l hs ih => exact B10GContextPair.right ih (symbolicEval 0 1 gOp l)

theorem b10_g_accept_step {a b : Template} (h : SymbolicStep a b) :
    gAccept (symbolicEval 0 1 gOp a) →
      gAccept (symbolicEval 0 1 gOp b) := by
  obtain ⟨i, hi⟩ := b10_g_context_pair_in_table (b10_g_symbolic_step_pair h)
  intro ha
  have ha' : gAccept (b10GContextPairAt i).1 := by simpa [hi] using ha
  have hb' := b10_g_context_pair_accepts i ha'
  simpa [hi] using hb'

theorem b10_g_accept_steps {a b : Template} (h : SymbolicSteps a b) :
    gAccept (symbolicEval 0 1 gOp a) →
      gAccept (symbolicEval 0 1 gOp b) := by
  induction h with
  | refl _ => exact id
  | next hs ht ih => exact ih ∘ b10_g_accept_step hs

theorem symbolic_predecessor_step_iff_of_forward_closed
    {P : Template → Prop} {t u : Template}
    (hforward : ∀ {a b}, SymbolicSteps a b → P a → P b)
    (hstep : SymbolicStep t u) :
    (∃ v, SymbolicSteps t v ∧ P v) ↔ (∃ v, SymbolicSteps u v ∧ P v) := by
  constructor
  · rintro ⟨v, htv, hv⟩
    obtain ⟨w, huw, hvw⟩ := symbolic_steps_confluent
      (SymbolicSteps.next hstep (SymbolicSteps.refl u)) htv
    exact ⟨w, huw, hforward hvw hv⟩
  · rintro ⟨v, huv, hv⟩
    exact ⟨v, SymbolicSteps.next hstep huv, hv⟩

theorem symbolic_predecessor_steps_iff_of_forward_closed
    {P : Template → Prop} {t u : Template}
    (hforward : ∀ {a b}, SymbolicSteps a b → P a → P b)
    (hsteps : SymbolicSteps t u) :
    (∃ v, SymbolicSteps t v ∧ P v) ↔ (∃ v, SymbolicSteps u v ∧ P v) := by
  induction hsteps with
  | refl _ => exact Iff.rfl
  | next hstep hrest ih =>
      exact (symbolic_predecessor_step_iff_of_forward_closed hforward hstep).trans ih

theorem symbolic_predecessor_joinable_iff_of_forward_closed
    {P : Template → Prop} {t u v : Template}
    (hforward : ∀ {a b}, SymbolicSteps a b → P a → P b)
    (htv : SymbolicSteps t v) (huv : SymbolicSteps u v) :
    (∃ w, SymbolicSteps t w ∧ P w) ↔ (∃ w, SymbolicSteps u w ∧ P w) := by
  exact (symbolic_predecessor_steps_iff_of_forward_closed hforward htv).trans
    (symbolic_predecessor_steps_iff_of_forward_closed hforward huv).symm

theorem b10_g_predecessor_step_iff {t u : Template}
    (hstep : SymbolicStep t u) :
    b10GPredecessor t ↔ b10GPredecessor u := by
  exact symbolic_predecessor_step_iff_of_forward_closed
    b10_g_accept_steps hstep

theorem b10_g_predecessor_steps_iff {t u : Template}
    (hsteps : SymbolicSteps t u) :
    b10GPredecessor t ↔ b10GPredecessor u := by
  exact symbolic_predecessor_steps_iff_of_forward_closed b10_g_accept_steps hsteps

theorem b10_f3_joinable_not_predecessor {t v : Template}
    (htv : SymbolicSteps t v) (hseedv : SymbolicSteps f3Seed v) :
    ¬ b10GPredecessor t := by
  intro ht
  exact b10_f3_seed_not_predecessor
    ((symbolic_predecessor_joinable_iff_of_forward_closed
      b10_g_accept_steps htv hseedv).mp ht)

theorem b10_f3_ancestors_not_predecessor {t : Template}
    (hsteps : SymbolicSteps t f3Seed) : ¬ b10GPredecessor t := by
  exact b10_f3_joinable_not_predecessor hsteps (SymbolicSteps.refl f3Seed)

def b10GProtectionCertificate : SymbolicSafetyCertificate (Fin 26) where
  s0 := 0
  h0 := 1
  op := gOp
  rel := B10GContextPair
  bad := fun q => q = 3
  accept := gAccept
  root := B10GContextPair.root
  left := fun _ _ _ h => B10GContextPair.left h _
  right := fun _ _ _ h => B10GContextPair.right h _
  applied := by
    intro r
    fin_cases r <;> decide
  badLeft := by
    intro l r hl
    subst l
    fin_cases r <;> decide
  badRight := by
    intro l r hr
    subst r
    fin_cases l <;> decide
  closed := fun _ _ h ha => b10_g_context_pair_accept h ha
  disjoint := by
    intro q hq hbad
    subst q
    exact (by decide : ¬ gAccept (3 : Fin 26)) hq

theorem b10_g_accept_permanently_protected {t : Template}
    (h : gAccept (symbolicEval 0 1 gOp t)) : PermanentlyProtected t := by
  exact symbolic_certificate_sound b10GProtectionCertificate h

theorem b10_g_predecessor_permanently_protected {t : Template}
    (h : b10GPredecessor t) : PermanentlyProtected t := by
  rcases h with ⟨u, hs, hu⟩
  exact permanently_protected_predecessor hs
    (b10_g_accept_permanently_protected hu)

theorem b10_all_origin_predecessors_protected {t : Template}
    (hall : ∀ origin, b10HasOrigin t origin →
      b10GPredecessor (b10ProjectOrigin origin t)) :
    PermanentlyProtected t := by
  intro u hsteps hunsafe
  obtain ⟨origin, hhas, hbad⟩ := b10_unsafe_has_projected_origin hunsafe
  have hhasSource := b10_has_origin_steps_preserved_backward hsteps hhas
  have hprotected := b10_g_predecessor_permanently_protected (hall origin hhasSource)
  exact hprotected (b10ProjectOrigin origin u)
    (b10_project_origin_preserves_steps hsteps) hbad

/-- Reverse W2-AA direction: witnesses for every present single origin lift,
join by confluence, and their G endpoints combine by the finite-origin law. -/
theorem b10_g_predecessor_from_all_origin_projections {t : Template}
    (h : ∀ origin ∈ b10OriginSet t,
      b10GPredecessor (b10ProjectOrigin origin t)) :
    b10GPredecessor t := by
  classical
  let origins := b10OriginSet t
  have hprotect : PermanentlyProtected t :=
    b10_all_origin_predecessors_protected (fun origin hhas =>
      h origin ((b10_hasOrigin_iff_mem_originSet t origin).mp hhas))
  let endpoint (i : ℕ) : Template :=
    if hi : i ∈ origins then
      Classical.choose (h i hi)
    else t
  let lifted (i : ℕ) : Template :=
    if hi : i ∈ origins then
      Classical.choose (b10_projected_path_lifts_from_protected hprotect
        (Classical.choose_spec (h i hi)).1)
    else t
  have hliftPaths : ∀ i ∈ origins, SymbolicSteps t (lifted i) := by
    intro i hi
    dsimp [lifted]
    rw [dif_pos hi]
    exact (Classical.choose_spec
      (b10_projected_path_lifts_from_protected hprotect
        (Classical.choose_spec (h i hi)).1)).1
  obtain ⟨d, htd, hjoin⟩ := b10_finite_descendant_join origins t lifted hliftPaths
  have hjoinedProjections : ∀ i ∈ origins,
      gAccept (symbolicEval 0 1 gOp (b10ProjectOrigin i d)) := by
    intro i hi
    have hendpoint : gAccept (symbolicEval 0 1 gOp (endpoint i)) := by
      dsimp [endpoint]
      rw [dif_pos hi]
      exact (Classical.choose_spec (h i hi)).2
    have hliftProjection : b10ProjectOrigin i (lifted i) = endpoint i := by
      dsimp [lifted, endpoint]
      rw [dif_pos hi, dif_pos hi]
      exact (Classical.choose_spec
        (b10_projected_path_lifts_from_protected hprotect
          (Classical.choose_spec (h i hi)).1)).2
    have hacceptedLift : gAccept
        (symbolicEval 0 1 gOp (b10ProjectOrigin i (lifted i))) := by
      rw [hliftProjection]
      exact hendpoint
    exact b10_g_accept_steps (b10_project_origin_preserves_steps (hjoin i hi)) hacceptedLift
  have hdOrigins : b10OriginSet d ⊆ origins := by
    intro i hi
    have hhasD : b10HasOrigin d i :=
      (b10_hasOrigin_iff_mem_originSet d i).mpr hi
    have hhasT := b10_has_origin_steps_preserved_backward htd hhasD
    exact (b10_hasOrigin_iff_mem_originSet t i).mp hhasT
  have hd : gAccept (symbolicEval 0 1 gOp d) :=
    b10_g_accept_from_all_origins (b10OriginSet d) d Finset.Subset.rfl
      (fun i hi => hjoinedProjections i (hdOrigins hi))
  exact ⟨d, htd, hd⟩

theorem b10_g_predecessor_iff_all_origin_projections {t : Template} :
    b10GPredecessor t ↔
      ∀ origin ∈ b10OriginSet t,
        b10GPredecessor (b10ProjectOrigin origin t) := by
  constructor
  · intro h origin _
    exact b10_g_predecessor_projects origin h
  · exact b10_g_predecessor_from_all_origin_projections

theorem b10_g_predecessor_iff_all_occurrence_projections {t : Template}
    (hunique : b10DistinctOrigins t) :
    b10GPredecessor t ↔
      ∀ p ∈ b10SingleHoleProjections t, b10GPredecessor p := by
  constructor
  · intro ht p hp
    rcases b10_occurrence_pair_for_projection hp with ⟨origin, q, hpair, hqp⟩
    have horigin : origin ∈ b10OriginSet t := by
      rw [b10_origin_pair_set]
      apply List.mem_toFinset.mpr
      exact List.mem_map.mpr ⟨(origin, q), hpair, rfl⟩
    have hproj := b10_g_predecessor_projects origin ht
    rw [b10_occurrence_origin_projection_correct t hunique origin q hpair] at hproj
    simpa [hqp] using hproj
  · intro hall
    apply b10_g_predecessor_iff_all_origin_projections.mpr
    intro origin hi
    rcases b10_occurrence_pair_for_origin hi with ⟨p, hpair⟩
    have hp : p ∈ b10SingleHoleProjections t := by
      rw [← b10_occurrence_projection_list]
      apply List.mem_map.mpr
      exact ⟨(origin, p), hpair, rfl⟩
    have hacc := hall p hp
    rw [b10_occurrence_origin_projection_correct t hunique origin p hpair]
    exact hacc

theorem b10_g_predecessor_iff_all_occurrence_projections_any
    (t : Template) :
    b10GPredecessor t ↔
      ∀ p ∈ b10SingleHoleProjections t, b10GPredecessor p := by
  let fresh := b10FreshOccurrences t
  have hshape : b10SameShape t fresh := b10_fresh_occurrences_same_shape t
  have hdistinct : b10DistinctOrigins fresh := b10_fresh_occurrences_distinct t
  have hfresh := b10_g_predecessor_iff_all_occurrence_projections hdistinct
  rw [(b10_single_hole_projections_same_shape hshape).symm] at hfresh
  exact (b10_g_predecessor_same_shape hshape).trans hfresh

def b10OneMarkRecognizes (Q : Type) (s0 h0 : Q) (op : Q → Q → Q)
    (accept : Q → Bool) : Prop :=
  ∀ t, b10HoleCount t = 1 →
    (b10GPredecessor t ↔ accept (symbolicEval s0 h0 op t) = true)

/-- Conditional regularity transfer: if the one-occurrence predecessor
language is recognized by a finite algebra and B is characterized by all its
one-occurrence projections, the product construction recognizes B. -/
theorem b10_occurrence_product_recognizes_predecessor
    {Q : Type} [DecidableEq Q] (s0 h0 : Q) (op : Q → Q → Q)
    (accept : Q → Bool)
    (hone : b10OneMarkRecognizes Q s0 h0 op accept)
    (hcriterion : ∀ t,
      (b10GPredecessor t ↔
        ∀ p ∈ b10SingleHoleProjections t, b10GPredecessor p))
    {t : Template} :
    b10GPredecessor t ↔
      b10AllSingleMarkAccepts accept
        (b10SingleMarkEval s0 h0 op t) = true := by
  have hcrit := hcriterion t
  rw [b10_single_mark_acceptance_exact]
  rw [hcrit]
  constructor
  · intro h p hp
    exact (hone p (b10_single_hole_projection_count hp)).mp (h p hp)
  · intro h p hp
    exact (hone p (b10_single_hole_projection_count hp)).mpr (h p hp)

theorem b10_single_mark_product_recognizes_predecessor
    {Q : Type} [DecidableEq Q] (s0 h0 : Q) (op : Q → Q → Q)
    (accept : Q → Bool)
    (hone : b10OneMarkRecognizes Q s0 h0 op accept)
    {t : Template} :
    b10GPredecessor t ↔
      b10AllSingleMarkAccepts accept
        (b10SingleMarkEval s0 h0 op t) = true :=
  @b10_occurrence_product_recognizes_predecessor Q _ s0 h0 op accept hone
    (fun (u : Template) =>
      b10_g_predecessor_iff_all_occurrence_projections_any u) t

#print axioms b10_two_group_eval_invariant
#print axioms b10_marked_eval_eq_symbolicEval
#print axioms b10_two_group_eval_independence
#print axioms b10_two_group_projection_independence
#print axioms b10_all_marked_eval_eq
#print axioms b10_project_origin_eq_origin_map
#print axioms b10_g_origin_projection_closed
#print axioms b10_g_predecessor_projects
#print axioms b10_g_root_accept_closed
#print axioms b10_g_pure_table_closed
#print axioms b10_g_pure_table_accepting
#print axioms b10_g_pure_eval_in_table
#print axioms b10_g_pure_eval_accepting
#print axioms b10_g_context_root_closed
#print axioms b10_g_context_left_closed
#print axioms b10_g_context_right_closed
#print axioms b10_g_context_pair_accepts
#print axioms b10_g_context_pair_accept
#print axioms b10_g_accept_step
#print axioms b10_g_accept_steps
#print axioms b10GProtectionCertificate
#print axioms b10_g_accept_permanently_protected
#print axioms b10_g_predecessor_permanently_protected
#print axioms b10_all_origin_predecessors_protected
#print axioms b10_g_accept_from_all_origins
#print axioms b10_finite_descendant_join
#print axioms b10_g_predecessor_from_all_origin_projections
#print axioms b10_g_predecessor_iff_all_origin_projections
#print axioms b10_hole_count_erasure
#print axioms b10_single_hole_projection_count
#print axioms b10_occurrence_product_recognizes_predecessor
#print axioms b10_g_predecessor_iff_all_occurrence_projections
#print axioms b10_erase_holes_eval
#print axioms b10_project_origin_preserves_step
#print axioms b10_project_origin_preserves_steps
#print axioms b10_unsafe_has_projected_origin
#print axioms b10_has_origin_preserved_backward
#print axioms b10_has_origin_steps_preserved_backward
#print axioms b10_project_origin_lift_step
#print axioms b10_project_origin_lift_steps
#print axioms b10_projected_path_lifts_from_protected
#print axioms b10_eventually_projects
#print axioms b10_single_mark_states_exact
#print axioms b10_single_mark_acceptance_exact
#print axioms b10_single_mark_product_state_finite
#print axioms b10_g_mark_table_closed
#print axioms b10_g_mark_table_independent
#print axioms b10_two_group_states_in_table
#print axioms b10_two_group_mark_independence
#print axioms b10_origin_set_map_labels
#print axioms b10_distinct_map_labels
#print axioms b10_fresh_occurrences_same_shape
#print axioms b10_fresh_occurrences_distinct
#print axioms b10_erase_holes_same_shape
#print axioms b10_single_hole_projections_same_shape
#print axioms b10_g_predecessor_iff_all_occurrence_projections_any
#print axioms b10_occurrence_product_recognizes_predecessor
#print axioms b10_single_mark_product_recognizes_predecessor
#print axioms b10_same_shape_eval
#print axioms b10_same_shape_step
#print axioms b10_same_shape_steps
#print axioms b10_g_predecessor_same_shape
#print axioms symbolic_predecessor_step_iff_of_forward_closed
#print axioms symbolic_predecessor_steps_iff_of_forward_closed
#print axioms symbolic_predecessor_joinable_iff_of_forward_closed
#print axioms b10_g_predecessor_step_iff
#print axioms b10_g_predecessor_steps_iff
#print axioms b10_f3_seed_one_hole
#print axioms b10_f3_seed_not_predecessor
#print axioms b10_f3_joinable_not_predecessor
#print axioms b10_f3_ancestors_not_predecessor

end Lemora.PureS
