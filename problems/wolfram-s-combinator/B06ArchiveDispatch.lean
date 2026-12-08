import A01Selector

namespace Lemora.PureS.B06ArchiveDispatch

open Lemora.PureS.A01
open Tpl

/-- The normal archive frame produced by `archive_increment_step`. -/
def archiveFrame (n : Nat) : Tpl :=
  app (app s (tower n)) (tower (n + 1))

/-- The active tower pair opened when an archive frame is given its payload. -/
def archiveActive (n : Nat) (payload : Tpl) : Tpl :=
  app (app (tower n) payload) (app (tower (n + 1)) payload)

/-- Feed a continuation into the retained pair of adjacent tower levels. -/
def archiveInvoke (n : Nat) (x : Tpl) : Tpl :=
  app (archiveFrame n) (app s x)

def archiveSeed (n : Nat) (x : Tpl) : Tpl :=
  app (tower (n + 1)) (app s x)

/-- A finite tower payload stores a fixed archive continuation and a seed. -/
def archivePayload (k frameLevel : Nat) (seed : Tpl) : Tpl :=
  app (app (tower k) (app s (archiveFrame frameLevel))) seed

/-- A finite stack of positive tower wrappers around an archived frame. -/
def archiveTowerStack : List Nat → Tpl → Tpl
  | [], frame => frame
  | level :: rest, frame => app (tower level) (archiveTowerStack rest frame)

/-- Readback arguments emitted while a positive tower stack exposes its frame.
The inner wrappers are exposed first, so their predecessor records lead. -/
def archiveTowerStackHistory : List Nat → Tpl → Tpl → List Tpl
  | [], _frame, _seed => []
  | level :: rest, frame, seed =>
      archiveTowerStackHistory rest frame seed ++
        [app (app (tower (level - 1)) (archiveTowerStack rest frame)) seed]

/-- Readback records generated while a tower stack is applied to one seed.
This is the general form of the nested-seed record order used by the B06
phase recurrence. -/
def archiveTowerStackApplicationHistory : List Nat → Tpl → Tpl → List Tpl
  | [], _base, _seed => []
  | level :: rest, base, seed =>
      archiveTowerStackApplicationHistory rest base seed ++
        [app (app (tower (level - 1)) (archiveTowerStack rest base)) seed]

theorem archiveTowerStackHistory_eq_applicationHistory
    (levels : List Nat) (base seed : Tpl) :
    archiveTowerStackHistory levels base seed =
      archiveTowerStackApplicationHistory levels base seed := by
  induction levels with
  | nil => rfl
  | cons level rest ih =>
      simp [archiveTowerStackHistory, archiveTowerStackApplicationHistory, ih]

#print axioms archiveTowerStackHistory_eq_applicationHistory

def archiveTowerStackIterLevels (n : Nat) (levels : List Nat) : Nat → List Nat
  | 0 => levels
  | k + 1 => (n + 1) :: archiveTowerStackIterLevels n levels k

def archiveTowerStackRoundHistory (n : Nat) (frame : Tpl)
    (levels : List Nat) : List Tpl :=
  let payload := archiveTowerStack levels frame
  let nextPayload := app (tower (n + 1)) payload
  let generated := app (app (tower (n - 1)) payload) nextPayload
  archiveTowerStackHistory levels frame nextPayload ++ [generated]

def archiveTowerStackRunHistory (n : Nat) (frame : Tpl)
    (levels : List Nat) : Nat → List Tpl
  | 0 => []
  | k + 1 =>
      archiveTowerStackRoundHistory n frame (archiveTowerStackIterLevels n levels k) ++
        archiveTowerStackRunHistory n frame levels k

def archivePositivePayloadHistory (m k : Nat) (seed : Tpl) : List Tpl :=
  let current := archivePayload (k + 1) (m + 1) seed
  let predecessor := archivePayload k (m + 1) seed
  let outerSeed := app (tower (m + 2)) current
  let outerPredecessor := app (app (tower m) current) outerSeed
  [app seed predecessor, outerSeed, outerPredecessor]

/-- History emitted by the A-to-B phase for a positive tower-stack seed. -/
def archiveTowerStackAToBHistory (levels : List Nat) : List Tpl :=
  let frame := archiveFrame 2
  let base := archiveSeed 2 frame
  let seed := archiveTowerStack levels base
  let step := app s frame
  let tail := towerZeroIteratorTail step seed
  let zeroPayload := archivePayload 0 2 seed
  let outerSeed := app (tower 3) zeroPayload
  let outerPredecessor := app (app (tower 1) zeroPayload) outerSeed
  let pending := app (app step seed) tail
  let predecessor := archivePayload 2 2 tail
  app tail predecessor ::
    archiveTowerStackApplicationHistory levels base tail ++
      pending :: outerSeed :: outerPredecessor ::
        archivePositivePayloadHistory 1 0 seed ++
          archivePositivePayloadHistory 1 1 seed

/-- History emitted by the B-to-next-A phase for a positive tower-stack seed. -/
def archiveTowerStackBToNextAHistory (levels : List Nat) : List Tpl :=
  let frame := archiveFrame 2
  let base := archiveSeed 2 frame
  let seed := archiveTowerStack levels base
  let step := app s frame
  let Bseed := towerZeroIteratorTail step seed
  let tail := towerZeroIteratorTail step Bseed
  let zeroPayload := archivePayload 0 2 Bseed
  let outerSeed := app (tower 3) zeroPayload
  let outerPredecessor := app (app (tower 1) zeroPayload) outerSeed
  let pending := app (app step Bseed) tail
  let nextSeed := app (tower 3) seed
  let nextOuterPredecessor := app (app (tower 1) seed) nextSeed
  let predecessor := archivePayload 2 2 nextSeed
  let callback := app (app B step) seed
  app nextSeed predecessor ::
    archiveTowerStackApplicationHistory levels base nextSeed ++
      nextOuterPredecessor :: callback :: tail :: pending ::
        outerSeed :: outerPredecessor ::
          archivePositivePayloadHistory 1 0 Bseed ++
            archivePositivePayloadHistory 1 1 Bseed

def archiveTowerStackTwoPhaseHistory (levels : List Nat) : List Tpl :=
  archiveTowerStackBToNextAHistory levels ++
    archiveTowerStackAToBHistory levels

/-- Across repeated cycles, later phase records precede earlier records, as
required by the selected LO history convention. -/
def archiveTowerStackTwoPhaseRunHistory : Nat → List Nat → List Tpl
  | 0, _levels => []
  | rounds + 1, levels =>
      archiveTowerStackTwoPhaseHistory
          (archiveTowerStackIterLevels 2 levels rounds) ++
        archiveTowerStackTwoPhaseRunHistory rounds levels

/-- History emitted by the zero-counter A-to-B phase for a tower-stack seed. -/
def archiveZeroTowerStackAToBHistory (levels : List Nat) : List Tpl :=
  let frame := archiveFrame 2
  let base := archiveSeed 0 frame
  let seed := archiveTowerStack levels base
  let step := app s frame
  let tail := towerZeroIteratorTail step seed
  let zeroPayload := archivePayload 0 2 seed
  let outerSeed := app (tower 3) zeroPayload
  let outerPredecessor := app (app (tower 1) zeroPayload) outerSeed
  let pending := app (app step seed) tail
  let predecessor := archivePayload 0 2 tail
  app tail predecessor ::
    archiveTowerStackApplicationHistory levels base tail ++
      [pending, outerSeed, outerPredecessor]

/-- History emitted by the zero-counter B-to-next-A phase. -/
def archiveZeroTowerStackBToNextAHistory (levels : List Nat) : List Tpl :=
  let frame := archiveFrame 2
  let base := archiveSeed 0 frame
  let seed := archiveTowerStack levels base
  let step := app s frame
  let Bseed := towerZeroIteratorTail step seed
  let tail := towerZeroIteratorTail step Bseed
  let zeroPayload := archivePayload 0 2 Bseed
  let outerSeed := app (tower 3) zeroPayload
  let outerPredecessor := app (app (tower 1) zeroPayload) outerSeed
  let pending := app (app step Bseed) tail
  let nextSeed := app (tower 3) seed
  let nextOuterPredecessor := app (app (tower 1) seed) nextSeed
  let predecessor := archivePayload 0 2 nextSeed
  let callback := app (app B step) seed
  app nextSeed predecessor ::
    archiveTowerStackApplicationHistory levels base nextSeed ++
      nextOuterPredecessor ::
        [callback, tail, pending, outerSeed, outerPredecessor]

def archiveZeroTowerStackTwoPhaseHistory (levels : List Nat) : List Tpl :=
  archiveZeroTowerStackBToNextAHistory levels ++
    archiveZeroTowerStackAToBHistory levels

def archiveZeroTowerStackTwoPhaseRunHistory : Nat → List Nat → List Tpl
  | 0, _levels => []
  | rounds + 1, levels =>
      archiveZeroTowerStackTwoPhaseHistory
          (archiveTowerStackIterLevels 2 levels rounds) ++
        archiveZeroTowerStackTwoPhaseRunHistory rounds levels

def archiveZeroPayloadHistory (k : Nat) (seed : Tpl) : List Tpl :=
  let current := archivePayload (k + 1) 0 seed
  let predecessor := archivePayload k 0 seed
  let outerSeed := app (tower 1) current
  let tail := towerZeroIteratorTail current outerSeed
  let outerPredecessor := app (app (tower 0) current) tail
  let selected := app (app current outerSeed) tail
  [app seed predecessor, tail, outerPredecessor, selected]

def archivePositiveResidual (k : Nat) (x : Tpl) : Tpl :=
  let step := app s x
  let seed := archiveSeed (k + 1) x
  let predecessor := app (app (tower k) step) seed
  app (app x predecessor) (app seed predecessor)

def archiveZeroResidual (x : Tpl) : Tpl :=
  let step := app s x
  let seed := archiveSeed 0 x
  let tail := towerZeroIteratorTail step seed
  app (app seed tail) (app (app step seed) tail)

def archiveZeroCallbackResidual (x : Tpl) : Tpl :=
  let step := app s x
  let seed := archiveSeed 0 x
  let tail := towerZeroIteratorTail step seed
  let copiedTail := app (app step seed) tail
  let predecessor := app (app (tower 0) step) tail
  app (app (app x predecessor) (app tail predecessor)) copiedTail

theorem archiveInvoke_frame_lo (n : Nat) (x : Tpl) :
    LOStep (archiveInvoke n x)
      (app (app (tower n) (app s x)) (archiveSeed n x)) := by
  exact LOStep.root (tower n) (tower (n + 1)) (app s x)

/-- The archive-opening contraction remains leftmost when a register or any
other finite argument suffix is carried outside the active prefix. -/
theorem archiveInvoke_frame_suffix_lo (n : Nat) (x : Tpl)
    (suffix : List Tpl) :
    LOSteps
      (applyLOArguments (archiveInvoke n x) suffix)
      (applyLOArguments
        (app (app (tower n) (app s x)) (archiveSeed n x)) suffix) := by
  have hargs : 3 ≤ (spineArgs (archiveInvoke n x)).length := by
    simp [archiveInvoke, archiveFrame, spineArgs]
  exact loSteps_lift_over_argument_suffix
    (archiveInvoke_frame_lo n x) hargs suffix

/-- Supplying a payload and its next argument to a continuation archive frame
opens the next active tower pair and retains every later argument. -/
theorem archiveFrame_activate_lo (n : Nat) (payload nextArg : Tpl) :
    LOStep
      (applyLOArguments (archiveFrame n) [payload, nextArg])
      (applyLOArguments (archiveActive n payload) [nextArg]) := by
  simp only [applyLOArguments, archiveFrame, archiveActive]
  apply LOStep.left nextArg
  · exact appended_term_not_root_redex (by simp [spineArgs])
  · exact LOStep.root (tower n) (tower (n + 1)) payload

theorem archiveFrame_activate_suffix_lo (n : Nat) (payload nextArg : Tpl)
    (suffix : List Tpl) :
    LOSteps
      (applyLOArguments (archiveFrame n) (payload :: nextArg :: suffix))
      (applyLOArguments (archiveActive n payload) (nextArg :: suffix)) := by
  have hstep := archiveFrame_activate_lo n payload nextArg
  have hargs :
      3 ≤ (spineArgs (applyLOArguments (archiveFrame n)
        [payload, nextArg])).length := by
    simp [applyLOArguments, archiveFrame, spineArgs]
  have hlift := loSteps_lift_over_argument_suffix hstep hargs suffix
  simpa [applyLOArguments_append] using hlift

/-- The same continuation contraction remains leftmost with one retained
argument after its two active inputs. -/
theorem archiveFrame_activate_one_trailing_lo (n : Nat)
    (payload nextArg trailing : Tpl) :
    LOStep
      (applyLOArguments (archiveFrame n) [payload, nextArg, trailing])
      (applyLOArguments (archiveActive n payload) [nextArg, trailing]) := by
  simp only [applyLOArguments, archiveFrame, archiveActive]
  apply LOStep.left trailing
  · exact appended_term_not_root_redex (by simp [spineArgs])
  · apply LOStep.left nextArg
    · exact appended_term_not_root_redex (by simp [spineArgs])
    · exact LOStep.root (tower n) (tower (n + 1)) payload

/-- A two-step frame relay: first the surrounding S duplicates the selected
frame argument, then that frame activates its stored payload. This exact form
matches the final two contractions of the zero-payload reset trace. -/
theorem archiveFrame_s_continuation_activate_lo (n : Nat)
    (value : Tpl) (suffix : List Tpl) :
    LOSteps
      (applyLOArguments
        (app (app (app s (archiveFrame n)) value) (archiveFrame n)) suffix)
      (applyLOArguments (archiveActive n (archiveFrame n))
        (app value (archiveFrame n) :: suffix)) := by
  let frame := archiveFrame n
  let nextArg := app value frame
  have hcontinue := s_continuation_push_suffix_lo frame value frame suffix
  have hactivate := archiveFrame_activate_suffix_lo n frame nextArg suffix
  simpa [frame, nextArg, applyLOArguments, applyLOArguments_append,
    List.cons_append, List.append_assoc] using loSteps_trans hcontinue hactivate

/-- Positive tower iteration remains leftmost with an arbitrary external
suffix. This is used to analyze the counter pair opened by a continuation
relay. -/
theorem archiveTower_positive_iterator_suffix_lo (k : Nat)
    (step seed : Tpl) (suffix : List Tpl) :
    LOSteps
      (applyLOArguments (app (app (tower (k + 1)) step) seed) suffix)
      (applyLOArguments
        (app (app step seed) (app (app (tower k) step) seed)) suffix) := by
  let middle := app (app (app s step) (app (tower k) step)) seed
  have hfirst :
      LOStep (app (app (tower (k + 1)) step) seed) middle := by
    change LOStep (app (app (app (app s s) (tower k)) step) seed) middle
    dsimp [middle]
    apply LOStep.left seed
    · intro x y z h
      simp at h
    · exact LOStep.root s (tower k) step
  have hfirstArgs :
      3 ≤ (spineArgs (app (app (tower (k + 1)) step) seed)).length := by
    simp [tower, B, spineArgs]
  have hfirstSuffix :=
    loSteps_lift_over_argument_suffix hfirst hfirstArgs suffix
  have hsecond : LOStep middle
      (app (app step seed) (app (app (tower k) step) seed)) := by
    exact LOStep.root step (app (tower k) step) seed
  have hsecondArgs : 3 ≤ (spineArgs middle).length := by
    simp [middle, spineArgs]
  have hsecondSuffix :=
    loSteps_lift_over_argument_suffix hsecond hsecondArgs suffix
  simpa [applyLOArguments, middle] using
    loSteps_trans hfirstSuffix hsecondSuffix

/-- Unroll a positive tower stack above an archived frame. The iterator
readbacks are retained before the frame's own activation argument. -/
theorem archiveTowerStack_frame_activate_suffix_lo (n : Nat)
    (levels : List Nat) (hpositive : ∀ level, level ∈ levels → 0 < level)
    (seed generated : Tpl) (suffix : List Tpl) :
    LOSteps
      (applyLOArguments (archiveTowerStack levels (archiveFrame n))
        (seed :: generated :: suffix))
      (applyLOArguments (archiveActive n seed)
        (archiveTowerStackHistory levels (archiveFrame n) seed ++
          generated :: suffix)) := by
  induction levels generalizing seed generated suffix with
  | nil =>
      simpa [archiveTowerStack, archiveTowerStackHistory, applyLOArguments] using
        archiveFrame_activate_suffix_lo n seed generated suffix
  | cons level rest ih =>
      have hlevel : 0 < level := hpositive level (by simp)
      have hsub : level - 1 + 1 = level := by omega
      let inner := archiveTowerStack rest (archiveFrame n)
      let predecessor := app (app (tower (level - 1)) inner) seed
      have hiterate := archiveTower_positive_iterator_suffix_lo
        (level - 1) inner seed (generated :: suffix)
      have hunroll := ih (fun k hk => hpositive k (List.mem_cons_of_mem level hk))
        seed predecessor (generated :: suffix)
      simpa [archiveTowerStack, archiveTowerStackHistory, inner, predecessor,
        applyLOArguments, List.append_assoc, hsub] using
        loSteps_trans hiterate hunroll

/-- Iterate the native two-argument S term `B = S S` over an arbitrary base.
Every positive layer peels in two exact LO contractions, with an arbitrary
external suffix retained. -/
def bIter : Nat → Tpl → Tpl
  | 0, base => base
  | k + 1, base => app B (bIter k base)

/-- Candidate relay at index `j` in the empirically observed nested-B history
block. The `j=0` relay uses the archived frame; subsequent relays use the
corresponding B-iterate of that frame. This definition is a formal target,
not yet a theorem that the LO orbit emits this block. -/
def archiveBPowerHistoryRelay (n j : Nat) : Tpl :=
  let frame := archiveFrame 0
  let current := bIter n frame
  let next := bIter (n + 1) frame
  let seed := app (tower 1) current
  if j = 0 then app (app frame next) seed
  else app (app (bIter j frame) next) seed

/-- Three entries contributed by relay index `j` in the candidate history
block for the transition from B-depth `n` to B-depth `n+1`. -/
def archiveBPowerHistoryEntry (n j : Nat) : List Tpl :=
  let frame := archiveFrame 0
  let current := bIter n frame
  let seed := app (tower 1) current
  let relay := archiveBPowerHistoryRelay n j
  let generated := app (app (tower 0) current) relay
  [generated,
    app (app (bIter (n - 1) frame) relay) generated,
    app (app current seed) relay]

/-- Empirical candidate prefix P_n: one seed followed by three entries for
each relay index `0..n`. The raw traces verified this exact list structure
for `2 <= n <= 9`; the n=1 transition has a separate base shape. -/
def archiveBPowerHistoryBlock (n : Nat) : List Tpl :=
  let frame := archiveFrame 0
  let seed := app (tower 1) (bIter n frame)
  seed :: (List.range (n + 1)).flatMap (archiveBPowerHistoryEntry n)

theorem archiveBPowerHistoryEntry_length (n j : Nat) :
    (archiveBPowerHistoryEntry n j).length = 3 := by
  rfl

theorem archiveBPowerHistoryBlock_length (n : Nat) :
    (archiveBPowerHistoryBlock n).length = 3 * n + 4 := by
  have hflat (xs : List Nat) :
      (xs.flatMap (archiveBPowerHistoryEntry n)).length = 3 * xs.length := by
    induction xs with
    | nil => simp
    | cons j xs ih =>
        simp [archiveBPowerHistoryEntry_length, ih, Nat.mul_add, Nat.add_comm]
  simp only [archiveBPowerHistoryBlock, List.length_cons, hflat,
    List.length_range]
  omega

#print axioms archiveBPowerHistoryEntry_length
#print axioms archiveBPowerHistoryBlock_length

theorem bIter_positive_iterator_suffix_lo (k : Nat) (base step seed : Tpl)
    (suffix : List Tpl) :
    LOSteps
      (applyLOArguments (app (app (bIter (k + 1) base) step) seed) suffix)
      (applyLOArguments
        (app (app step seed) (app (app (bIter k base) step) seed)) suffix) := by
  let middle := app (app (app s step) (app (bIter k base) step)) seed
  have hfirst :
      LOStep (app (app (bIter (k + 1) base) step) seed) middle := by
    change LOStep
      (app (app (app (app s s) (bIter k base)) step) seed) middle
    dsimp [middle]
    apply LOStep.left seed
    · intro x y z h
      simp at h
    · exact LOStep.root s (bIter k base) step
  have hfirstArgs :
      3 ≤ (spineArgs (app (app (bIter (k + 1) base) step) seed)).length := by
    simp [bIter, B, spineArgs]
  have hfirstSuffix :=
    loSteps_lift_over_argument_suffix hfirst hfirstArgs suffix
  have hsecond : LOStep middle
      (app (app step seed) (app (app (bIter k base) step) seed)) := by
    exact LOStep.root step (app (bIter k base) step) seed
  have hsecondArgs : 3 ≤ (spineArgs middle).length := by
    simp [middle, spineArgs]
  have hsecondSuffix :=
    loSteps_lift_over_argument_suffix hsecond hsecondArgs suffix
  simpa [applyLOArguments, middle] using
    loSteps_trans hfirstSuffix hsecondSuffix

#print axioms bIter_positive_iterator_suffix_lo

/-- Exact-length leftmost-outermost paths. Unlike `LOSteps`, the natural
index records the number of contractions and can support runtime recurrences. -/
inductive LOStepsExact : Nat → Tpl → Tpl → Prop where
  | refl (term : Tpl) : LOStepsExact 0 term term
  | next {n : Nat} {a b c : Tpl} :
      LOStep a b → LOStepsExact n b c → LOStepsExact (n + 1) a c

theorem loStepsExact_to_loSteps {n : Nat} {a b : Tpl}
    (h : LOStepsExact n a b) : LOSteps a b := by
  induction h with
  | refl _ => exact LOSteps.refl _
  | next hstep _ ih => exact LOSteps.next hstep ih

theorem loStepsExact_trans {n m : Nat} {a b c : Tpl}
    (h : LOStepsExact n a b) (k : LOStepsExact m b c) :
    LOStepsExact (n + m) a c := by
  induction h generalizing m with
  | refl _ => simpa using k
  | next hstep _ ih =>
      have hnext := LOStepsExact.next hstep (ih k)
      convert hnext using 1 <;> omega

theorem loStep_lift_over_argument_suffix {a b : Tpl}
    (hstep : LOStep a b) (hargs : 3 ≤ (spineArgs a).length)
    (suffix : List Tpl) :
    LOStep (applyLOArguments a suffix) (applyLOArguments b suffix) := by
  induction suffix generalizing a b with
  | nil => simpa [applyLOArguments] using hstep
  | cons argument rest ih =>
      have hstep' : LOStep (app a argument) (app b argument) := by
        apply LOStep.left argument
        · exact appended_term_not_root_redex hargs
        · exact hstep
      have hargs' : 3 ≤ (spineArgs (app a argument)).length := by
        simp [spineArgs]
        omega
      simpa [applyLOArguments] using ih hstep' hargs'

theorem archiveFrame_activate_suffix_lo_exact (n : Nat)
    (payload nextArg : Tpl) (suffix : List Tpl) :
    LOStepsExact 1
      (applyLOArguments (archiveFrame n) (payload :: nextArg :: suffix))
      (applyLOArguments (archiveActive n payload) (nextArg :: suffix)) := by
  have hstep := archiveFrame_activate_lo n payload nextArg
  have hargs :
      3 ≤ (spineArgs (applyLOArguments (archiveFrame n)
        [payload, nextArg])).length := by
    simp [applyLOArguments, archiveFrame, spineArgs]
  have hlift := loStep_lift_over_argument_suffix hstep hargs suffix
  simpa [applyLOArguments_append] using
    LOStepsExact.next hlift (LOStepsExact.refl _)

#print axioms archiveFrame_activate_suffix_lo_exact

/-- Exact-length five-step zero iterator path, with arbitrary caller arguments
preserved. This sits beside the exact-path relation used by B06 macros. -/
theorem tower_zero_iterator_suffix_lo_exact (step seed : Tpl)
    (suffix : List Tpl) :
    LOStepsExact 5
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
  have h1' := loStep_lift_over_argument_suffix h1 h1Args suffix
  have h2 : LOStep b1 b2 := by
    apply LOStep.left seed
    · exact appended_term_not_root_redex (by simp [spineArgs, B])
    · exact LOStep.root s step (app B step)
  have h2Args : 3 ≤ (spineArgs b1).length := by
    simp [b1, spineArgs, B]
  have h2' := loStep_lift_over_argument_suffix h2 h2Args suffix
  have h3 : LOStep b2 b3 :=
    LOStep.root (app B step) (app step (app B step)) seed
  have h3Args : 3 ≤ (spineArgs b2).length := by
    simp [b2, spineArgs]
  have h3' := loStep_lift_over_argument_suffix h3 h3Args suffix
  have h4 : LOStep b3 b4 := by
    apply LOStep.left (towerZeroIteratorTail step seed)
    · exact appended_term_not_root_redex (by simp [spineArgs, B])
    · exact LOStep.root s step seed
  have h4Args : 3 ≤ (spineArgs b3).length := by
    simp [b3, spineArgs, B]
  have h4' := loStep_lift_over_argument_suffix h4 h4Args suffix
  have h5 : LOStep b4
      (app (app seed (towerZeroIteratorTail step seed))
        (app (app step seed) (towerZeroIteratorTail step seed))) :=
    LOStep.root seed (app step seed) (towerZeroIteratorTail step seed)
  have h5Args : 3 ≤ (spineArgs b4).length := by
    simp [b4, spineArgs]
  have h5' := loStep_lift_over_argument_suffix h5 h5Args suffix
  simpa [applyLOArguments, b1, b2, b3, b4, towerZeroIteratorTail,
    tower, A, B] using
      LOStepsExact.next h1'
        (LOStepsExact.next h2'
          (LOStepsExact.next h3'
            (LOStepsExact.next h4'
              (LOStepsExact.next h5' (LOStepsExact.refl _)))))

#print axioms tower_zero_iterator_suffix_lo_exact

theorem s_continuation_push_suffix_lo_exact (a b payload : Tpl)
    (suffix : List Tpl) :
    LOStepsExact 1
      (applyLOArguments (app (app (app s a) b) payload) suffix)
      (applyLOArguments (app (app a payload) (app b payload)) suffix) := by
  have hstep :
      LOStep (app (app (app s a) b) payload)
        (app (app a payload) (app b payload)) :=
    LOStep.root a b payload
  have hargs :
      3 ≤ (spineArgs (app (app (app s a) b) payload)).length := by
    simp [spineArgs]
  have hlift := loStep_lift_over_argument_suffix hstep hargs suffix
  exact LOStepsExact.next hlift (LOStepsExact.refl _)

/-- Exact two-contraction form of a frame relay after one S continuation
duplicates the selected frame argument. -/
theorem archiveFrame_s_continuation_activate_lo_exact (n : Nat)
    (value : Tpl) (suffix : List Tpl) :
    LOStepsExact 2
      (applyLOArguments
        (app (app (app s (archiveFrame n)) value) (archiveFrame n)) suffix)
      (applyLOArguments (archiveActive n (archiveFrame n))
        (app value (archiveFrame n) :: suffix)) := by
  let frame := archiveFrame n
  let nextArg := app value frame
  have hcontinue := s_continuation_push_suffix_lo_exact frame value frame suffix
  have hactivate := archiveFrame_activate_suffix_lo_exact n frame nextArg suffix
  simpa [frame, nextArg, archiveFrame, archiveActive, applyLOArguments,
    applyLOArguments_append, List.cons_append, List.append_assoc] using
      loStepsExact_trans hcontinue hactivate

#print axioms archiveFrame_s_continuation_activate_lo_exact

/-- Every positive arbitrary-base B-iterator layer takes exactly two LO
contractions, even with an arbitrary caller suffix. -/
theorem bIter_positive_iterator_suffix_lo_exact (k : Nat) (base step seed : Tpl)
    (suffix : List Tpl) :
    LOStepsExact 2
      (applyLOArguments (app (app (bIter (k + 1) base) step) seed) suffix)
      (applyLOArguments
        (app (app step seed) (app (app (bIter k base) step) seed)) suffix) := by
  let middle := app (app (app s step) (app (bIter k base) step)) seed
  have hfirst :
      LOStep (app (app (bIter (k + 1) base) step) seed) middle := by
    change LOStep
      (app (app (app (app s s) (bIter k base)) step) seed) middle
    dsimp [middle]
    apply LOStep.left seed
    · intro x y z h
      simp at h
    · exact LOStep.root s (bIter k base) step
  have hfirstArgs :
      3 ≤ (spineArgs (app (app (bIter (k + 1) base) step) seed)).length := by
    simp [bIter, B, spineArgs]
  have hfirst' := loStep_lift_over_argument_suffix hfirst hfirstArgs suffix
  have hsecond : LOStep middle
      (app (app step seed) (app (app (bIter k base) step) seed)) := by
    exact LOStep.root step (app (bIter k base) step) seed
  have hsecondArgs : 3 ≤ (spineArgs middle).length := by
    simp [middle, spineArgs]
  have hsecond' := loStep_lift_over_argument_suffix hsecond hsecondArgs suffix
  simpa [applyLOArguments, middle] using
    LOStepsExact.next hfirst'
      (LOStepsExact.next hsecond' (LOStepsExact.refl _))

#print axioms bIter_positive_iterator_suffix_lo_exact

theorem archiveTower_positive_iterator_suffix_lo_exact (k : Nat)
    (step seed : Tpl) (suffix : List Tpl) :
    LOStepsExact 2
      (applyLOArguments (app (app (tower (k + 1)) step) seed) suffix)
      (applyLOArguments
        (app (app step seed) (app (app (tower k) step) seed)) suffix) := by
  let middle := app (app (app s step) (app (tower k) step)) seed
  have hfirst :
      LOStep (app (app (tower (k + 1)) step) seed) middle := by
    change LOStep (app (app (app (app s s) (tower k)) step) seed) middle
    dsimp [middle]
    apply LOStep.left seed
    · intro x y z h
      simp at h
    · exact LOStep.root s (tower k) step
  have hfirstArgs :
      3 ≤ (spineArgs (app (app (tower (k + 1)) step) seed)).length := by
    simp [tower, B, spineArgs]
  have hfirst' := loStep_lift_over_argument_suffix hfirst hfirstArgs suffix
  have hsecond : LOStep middle
      (app (app step seed) (app (app (tower k) step) seed)) := by
    exact LOStep.root step (app (tower k) step) seed
  have hsecondArgs : 3 ≤ (spineArgs middle).length := by
    simp [middle, spineArgs]
  have hsecond' := loStep_lift_over_argument_suffix hsecond hsecondArgs suffix
  simpa [applyLOArguments, middle] using
    LOStepsExact.next hfirst'
      (LOStepsExact.next hsecond' (LOStepsExact.refl _))

/-- Peel two nested positive tower iterators in four exact LO contractions.
The outer predecessor is retained while the inner iterator is exposed, so
this is the local step needed to induct over the repeated tower-three seed
wrappers in the observed two-phase orbit. -/
theorem archiveTower_nested_positive_iterators_suffix_lo_exact
    (outerLevel innerLevel : Nat) (step seed : Tpl)
    (suffix : List Tpl) :
    let inner := app (tower (innerLevel + 1)) step
    let outerRecord := app (app (tower outerLevel) inner) seed
    LOStepsExact 4
      (applyLOArguments (app (app (tower (outerLevel + 1)) inner) seed)
        suffix)
      (applyLOArguments
        (app (app step seed) (app (app (tower innerLevel) step) seed))
        (outerRecord :: suffix)) := by
  dsimp only
  let inner := app (tower (innerLevel + 1)) step
  let outerRecord := app (app (tower outerLevel) inner) seed
  have hOuter := archiveTower_positive_iterator_suffix_lo_exact
    outerLevel inner seed suffix
  have hInner := archiveTower_positive_iterator_suffix_lo_exact
    innerLevel step seed (outerRecord :: suffix)
  have hOuter' :
      LOStepsExact 2
        (applyLOArguments (app (app (tower (outerLevel + 1)) inner) seed)
          suffix)
        (applyLOArguments (app (app inner seed) outerRecord) suffix) := by
    simpa [inner, outerRecord, applyLOArguments] using hOuter
  have hInner' :
      LOStepsExact 2
        (applyLOArguments (app (app inner seed) outerRecord) suffix)
        (applyLOArguments
          (app (app step seed) (app (app (tower innerLevel) step) seed))
          (outerRecord :: suffix)) := by
    simpa [inner, outerRecord, applyLOArguments, List.cons_append] using hInner
  simpa [inner, outerRecord, Nat.reduceAdd] using
    loStepsExact_trans hOuter' hInner'

#print axioms archiveTower_nested_positive_iterators_suffix_lo_exact

/-- Applying any finite stack of positive tower wrappers to a seed peels in
exactly two LO contractions per wrapper. The nested predecessor records are
emitted inner first, before every caller-supplied suffix. -/
theorem archiveTowerStack_application_suffix_lo_exact
    (levels : List Nat) (base seed : Tpl)
    (hpositive : ∀ level, level ∈ levels → 0 < level)
    (suffix : List Tpl) :
    LOStepsExact (2 * levels.length)
      (applyLOArguments (app (archiveTowerStack levels base) seed) suffix)
      (applyLOArguments (app base seed)
        (archiveTowerStackApplicationHistory levels base seed ++ suffix)) := by
  induction levels generalizing suffix with
  | nil =>
      exact LOStepsExact.refl _
  | cons level rest ih =>
      have hlevel : 0 < level := hpositive level (by simp)
      have hsub : level - 1 + 1 = level := by omega
      let inner := archiveTowerStack rest base
      let record := app (app (tower (level - 1)) inner) seed
      have hiterate := archiveTower_positive_iterator_suffix_lo_exact
        (level - 1) inner seed suffix
      have hiterate' :
          LOStepsExact 2
            (applyLOArguments (app (app (tower level) inner) seed) suffix)
            (applyLOArguments (app inner seed) (record :: suffix)) := by
        simpa [inner, record, hsub, applyLOArguments_append,
          applyLOArguments, List.cons_append] using hiterate
      have hrest := ih
        (fun k hk => hpositive k (List.mem_cons_of_mem level hk))
        (record :: suffix)
      have htotal := loStepsExact_trans hiterate' hrest
      have hcount : 2 + 2 * rest.length = 2 * (rest.length + 1) := by omega
      rw [hcount] at htotal
      simpa [archiveTowerStack, archiveTowerStackApplicationHistory,
        inner, record, applyLOArguments, List.append_assoc,
        List.length_cons, Nat.mul_add, hsub] using htotal

#print axioms archiveTowerStack_application_suffix_lo_exact

/-- Exact contraction count for exposing a positive tower stack over an
archived frame and activating that frame on its first two arguments. -/
theorem archiveTowerStack_frame_activate_suffix_lo_exact (n : Nat)
    (levels : List Nat) (hpositive : ∀ level, level ∈ levels → 0 < level)
    (seed generated : Tpl) (suffix : List Tpl) :
    LOStepsExact (2 * levels.length + 1)
      (applyLOArguments (archiveTowerStack levels (archiveFrame n))
        (seed :: generated :: suffix))
      (applyLOArguments (archiveActive n seed)
        (archiveTowerStackHistory levels (archiveFrame n) seed ++
          generated :: suffix)) := by
  induction levels generalizing seed generated suffix with
  | nil =>
      simpa [archiveTowerStack, archiveTowerStackHistory, applyLOArguments] using
        archiveFrame_activate_suffix_lo_exact n seed generated suffix
  | cons level rest ih =>
      have hlevel : 0 < level := hpositive level (by simp)
      have hsub : level - 1 + 1 = level := by omega
      let inner := archiveTowerStack rest (archiveFrame n)
      let predecessor := app (app (tower (level - 1)) inner) seed
      have hiterate := archiveTower_positive_iterator_suffix_lo_exact
        (level - 1) inner seed (generated :: suffix)
      have hunroll := ih
        (fun k hk => hpositive k (List.mem_cons_of_mem level hk))
        seed predecessor (generated :: suffix)
      have hstep :
          LOStepsExact (2 + (2 * rest.length + 1))
            (applyLOArguments
              (app (app (tower level) inner) seed)
              (generated :: suffix))
            (applyLOArguments (archiveActive n seed)
              (archiveTowerStackHistory (level :: rest) (archiveFrame n) seed ++
                generated :: suffix)) := by
        simpa [inner, predecessor, archiveTowerStackHistory,
          archiveTowerStack, applyLOArguments, List.cons_append,
          List.append_assoc, hsub] using loStepsExact_trans hiterate hunroll
      have hcount : 2 + (2 * rest.length + 1) =
          2 * (level :: rest).length + 1 := by simp; omega
      rw [hcount] at hstep
      simpa [archiveTowerStack, applyLOArguments] using hstep

#print axioms archiveTowerStack_frame_activate_suffix_lo_exact

/-- The positive terminal cell's tower layer and its `B x` payload expose a
four-contraction subpath. This is the inner cell calculation used by the
candidate eight-step macro; it does not by itself prove the enclosing macro. -/
def terminalRuntimeCell (n : Nat) (a : Tpl) : Tpl :=
  app (app (tower n) a) (app (tower 1) a)

theorem terminalRuntimeCell_positive_expand_lo (k : Nat) (x : Tpl)
    (suffix : List Tpl) :
    LOSteps
      (applyLOArguments (terminalRuntimeCell (k + 1) (app B x)) suffix)
      (applyLOArguments
        (app
          (app (app (tower 1) (app B x)) (terminalRuntimeCell k (app B x)))
          (app (app x (app (tower 1) (app B x)))
            (terminalRuntimeCell k (app B x))))
        suffix) := by
  have hTower := archiveTower_positive_iterator_suffix_lo k (app B x)
    (app (tower 1) (app B x)) suffix
  have hPayload := bIter_positive_iterator_suffix_lo 0 x
    (app (tower 1) (app B x)) (terminalRuntimeCell k (app B x)) suffix
  have hPayload' :
      LOSteps
        (applyLOArguments
          (app (app (app B x) (app (tower 1) (app B x)))
            (terminalRuntimeCell k (app B x))) suffix)
        (applyLOArguments
          (app
            (app (app (tower 1) (app B x)) (terminalRuntimeCell k (app B x)))
            (app (app x (app (tower 1) (app B x)))
              (terminalRuntimeCell k (app B x)))) suffix) := by
    simpa [bIter] using hPayload
  have hTower' :
      LOSteps
        (applyLOArguments (terminalRuntimeCell (k + 1) (app B x)) suffix)
        (applyLOArguments
          (app (app (app B x) (app (tower 1) (app B x)))
            (terminalRuntimeCell k (app B x))) suffix) := by
    simpa [terminalRuntimeCell] using hTower
  exact loSteps_trans hTower' hPayload'

#print axioms terminalRuntimeCell_positive_expand_lo

theorem terminalRuntimeCell_positive_expand_lo_exact (k : Nat) (x : Tpl)
    (suffix : List Tpl) :
    let a := app B x
    LOStepsExact 4
      (applyLOArguments (terminalRuntimeCell (k + 1) a) suffix)
      (applyLOArguments
        (app
          (app (app (tower 1) a) (terminalRuntimeCell k a))
          (app (app x (app (tower 1) a)) (terminalRuntimeCell k a)))
        suffix) := by
  dsimp
  let a := app B x
  let predecessor := terminalRuntimeCell k a
  let t1a := app (tower 1) a
  have hTower :
      LOStepsExact 2
        (applyLOArguments (terminalRuntimeCell (k + 1) a) suffix)
        (applyLOArguments (app (app a t1a) predecessor) suffix) := by
    simpa [terminalRuntimeCell, a, predecessor, t1a] using
      archiveTower_positive_iterator_suffix_lo_exact k a t1a suffix
  have hPayload :
      LOStepsExact 2
        (applyLOArguments (app (app a t1a) predecessor) suffix)
        (applyLOArguments (app (app t1a predecessor)
          (app (app x t1a) predecessor)) suffix) := by
    simpa [a, t1a, predecessor, B, bIter, terminalRuntimeCell] using
      bIter_positive_iterator_suffix_lo_exact 0 x t1a predecessor suffix
  simpa [terminalRuntimeCell, a, predecessor, t1a] using
    loStepsExact_trans hTower hPayload

#print axioms terminalRuntimeCell_positive_expand_lo_exact

/-- Active four-argument core in the positive terminal macro. -/
def terminalPositiveMacroCoreArgs (k : Nat) (x : Tpl) : List Tpl :=
  let a := app B x
  let cell := terminalRuntimeCell k a
  let t0a := app (tower 0) a
  let t1a := app (tower 1) a
  [cell, app x cell, app t0a cell, app (app x t1a) cell]

/-- Three history arguments retained by one positive macro decrement. -/
def terminalPositiveMacroRecord (k : Nat) (x : Tpl) : List Tpl :=
  let a := app B x
  let cell := terminalRuntimeCell k a
  let t0a := app (tower 0) a
  let t1a := app (tower 1) a
  let z := app t0a cell
  [z, app (app x cell) z, app (app x t1a) cell]

/-- The raw terminal cell itself has an eight-step positive-layer
recurrence. Each layer lowers `T_(k+1) a (T_1 a)` to
`T_k a (T_1 a)` and prepends the three records generated at the lower cell.
The active prefix and arbitrary suffix are kept explicit. -/
theorem terminalRuntimeCell_positive_layer_lo (k : Nat) (x : Tpl)
    (suffix : List Tpl) :
    let a := app B x
    LOSteps
      (applyLOArguments (terminalRuntimeCell (k + 1) a) suffix)
      (applyLOArguments (terminalRuntimeCell k a)
        (terminalPositiveMacroRecord k x ++ suffix)) := by
  dsimp
  let a := app B x
  let predecessor := terminalRuntimeCell k a
  let t1a := app (tower 1) a
  let z := app (app (tower 0) a) predecessor
  let v := app (app x predecessor) z
  let r := app (app x t1a) predecessor
  have hCell := terminalRuntimeCell_positive_expand_lo k x suffix
  have hTower := archiveTower_positive_iterator_suffix_lo 0 a predecessor
    (r :: suffix)
  have hPayload := bIter_positive_iterator_suffix_lo 0 x predecessor z
    (r :: suffix)
  have hCell' :
      LOSteps
        (applyLOArguments (terminalRuntimeCell (k + 1) a) suffix)
        (applyLOArguments (app (app (app (tower 1) a) predecessor) r) suffix) := by
    simpa [terminalRuntimeCell, applyLOArguments, a, predecessor, t1a,
      r, B] using hCell
  have hTower' :
      LOSteps
        (applyLOArguments (app (app (app (tower 1) a) predecessor) r) suffix)
        (applyLOArguments (app (app a predecessor) z) (r :: suffix)) := by
    simpa [applyLOArguments] using hTower
  have hPayload' :
      LOSteps
        (applyLOArguments (app (app a predecessor) z) (r :: suffix))
        (applyLOArguments predecessor (z :: v :: r :: suffix)) := by
    simpa [bIter, applyLOArguments, a, predecessor, v, B] using hPayload
  simpa [terminalPositiveMacroRecord, terminalRuntimeCell,
    applyLOArguments, a, predecessor, t1a, z, v, r, B,
    List.append_assoc] using
      loSteps_trans hCell' (loSteps_trans hTower' hPayload')

def terminalRuntimeCellHistory (n : Nat) (x : Tpl) : List Tpl :=
  match n with
  | 0 => []
  | k + 1 => terminalRuntimeCellHistory k x ++ terminalPositiveMacroRecord k x

/-- Iterate the raw eight-step terminal-cell recurrence to the zero cell;
every generated record remains as a suffix in its strict-LO order. -/
theorem terminalRuntimeCell_countdown_lo (n : Nat) (x : Tpl)
    (suffix : List Tpl) :
    let a := app B x
    LOSteps
      (applyLOArguments (terminalRuntimeCell n a) suffix)
      (applyLOArguments (terminalRuntimeCell 0 a)
        (terminalRuntimeCellHistory n x ++ suffix)) := by
  induction n generalizing suffix with
  | zero => exact LOSteps.refl _
  | succ n ih =>
      let a := app B x
      have hLayer := terminalRuntimeCell_positive_layer_lo n x suffix
      have hRest := ih (terminalPositiveMacroRecord n x ++ suffix)
      simpa [terminalRuntimeCellHistory, a, List.append_assoc] using
        loSteps_trans hLayer hRest

#print axioms terminalRuntimeCell_positive_layer_lo
#print axioms terminalRuntimeCell_countdown_lo

theorem terminalRuntimeCell_positive_layer_lo_exact (k : Nat) (x : Tpl)
    (suffix : List Tpl) :
    let a := app B x
    LOStepsExact 8
      (applyLOArguments (terminalRuntimeCell (k + 1) a) suffix)
      (applyLOArguments (terminalRuntimeCell k a)
        (terminalPositiveMacroRecord k x ++ suffix)) := by
  dsimp
  let a := app B x
  let predecessor := terminalRuntimeCell k a
  let t1a := app (tower 1) a
  let z := app (app (tower 0) a) predecessor
  let v := app (app x predecessor) z
  let r := app (app x t1a) predecessor
  have hCell := terminalRuntimeCell_positive_expand_lo_exact k x suffix
  have hTower := archiveTower_positive_iterator_suffix_lo_exact 0 a predecessor
    (r :: suffix)
  have hPayload := bIter_positive_iterator_suffix_lo_exact 0 x predecessor z
    (r :: suffix)
  have hCell' :
      LOStepsExact 4
        (applyLOArguments (terminalRuntimeCell (k + 1) a) suffix)
        (applyLOArguments
          (app (app (app (tower 1) a) predecessor) r) suffix) := by
    simpa [terminalRuntimeCell, applyLOArguments, a, predecessor, t1a, r, B]
      using hCell
  have hTower' :
      LOStepsExact 2
        (applyLOArguments
          (app (app (app (tower 1) a) predecessor) r) suffix)
        (applyLOArguments (app (app a predecessor) z) (r :: suffix)) := by
    simpa [applyLOArguments] using hTower
  have hPayload' :
      LOStepsExact 2
        (applyLOArguments (app (app a predecessor) z) (r :: suffix))
        (applyLOArguments predecessor (z :: v :: r :: suffix)) := by
    simpa [bIter, applyLOArguments, a, predecessor, v, B] using hPayload
  have h := loStepsExact_trans hCell' (loStepsExact_trans hTower' hPayload')
  simpa [terminalPositiveMacroRecord, terminalRuntimeCell,
    applyLOArguments, a, predecessor, t1a, z, v, r, B,
    List.append_assoc] using h

#print axioms terminalRuntimeCell_positive_layer_lo_exact

theorem terminalRuntimeCell_countdown_lo_exact (n : Nat) (x : Tpl)
    (suffix : List Tpl) :
    let a := app B x
    LOStepsExact (8 * n)
      (applyLOArguments (terminalRuntimeCell n a) suffix)
      (applyLOArguments (terminalRuntimeCell 0 a)
        (terminalRuntimeCellHistory n x ++ suffix)) := by
  induction n generalizing suffix with
  | zero => exact LOStepsExact.refl _
  | succ n ih =>
      let a := app B x
      let record := terminalPositiveMacroRecord n x
      have hLayer := terminalRuntimeCell_positive_layer_lo_exact n x suffix
      have hRest := ih (record ++ suffix)
      have h := loStepsExact_trans hLayer hRest
      simpa [terminalRuntimeCellHistory, record, List.append_assoc,
        Nat.mul_succ, Nat.add_comm] using h

#print axioms terminalRuntimeCell_countdown_lo_exact

/-- The zero terminal cell takes three strict-LO contractions to re-arm the
queue dispatcher. The supplied suffix is retained after the rebuilt cell. -/
theorem terminalRuntimeCell_zero_queue_return_lo (a : Tpl)
    (suffix : List Tpl) :
    let t1a := app (tower 1) a
    let nextCell := app (app a (app B a)) t1a
    LOSteps
      (applyLOArguments (terminalRuntimeCell 0 a) suffix)
      (applyLOArguments (app (app (app s s) a) t1a) (nextCell :: suffix)) := by
  dsimp
  let t1a := app (tower 1) a
  let nextCell := app (app a (app B a)) t1a
  have h1 := loSteps_lift_over_argument_suffix
    (LOStep.root B B a) (by simp [spineArgs]) (t1a :: suffix)
  have h2 := loSteps_lift_over_argument_suffix
    (LOStep.root s a (app B a)) (by simp [spineArgs]) (t1a :: suffix)
  have h3 := loSteps_lift_over_argument_suffix
    (LOStep.root (app B a) (app a (app B a)) t1a)
    (by simp [spineArgs]) suffix
  have h1' :
      LOSteps
        (applyLOArguments (terminalRuntimeCell 0 a) suffix)
        (applyLOArguments (app (app B a) (app B a)) (t1a :: suffix)) := by
    simpa [terminalRuntimeCell, tower, A, B, applyLOArguments, t1a] using h1
  have h2' :
      LOSteps
        (applyLOArguments (app (app B a) (app B a)) (t1a :: suffix))
        (applyLOArguments
          (app (app s (app B a)) (app a (app B a))) (t1a :: suffix)) := by
    simpa [B, applyLOArguments] using h2
  have h3' :
      LOSteps
        (applyLOArguments
          (app (app s (app B a)) (app a (app B a))) (t1a :: suffix))
        (applyLOArguments (app (app (app s s) a) t1a)
          (nextCell :: suffix)) := by
    simpa [B, applyLOArguments, nextCell] using h3
  simpa [applyLOArguments, t1a, nextCell] using
    loSteps_trans h1' (loSteps_trans h2' h3')

#print axioms terminalRuntimeCell_zero_queue_return_lo

theorem terminalRuntimeCell_zero_queue_return_lo_exact (a : Tpl)
    (suffix : List Tpl) :
    let t1a := app (tower 1) a
    let nextCell := app (app a (app B a)) t1a
    LOStepsExact 3
      (applyLOArguments (terminalRuntimeCell 0 a) suffix)
      (applyLOArguments (app (app (app s s) a) t1a) (nextCell :: suffix)) := by
  dsimp
  let t1a := app (tower 1) a
  let nextCell := app (app a (app B a)) t1a
  have h1 := loStep_lift_over_argument_suffix
    (LOStep.root B B a) (by simp [spineArgs]) (t1a :: suffix)
  have h2 := loStep_lift_over_argument_suffix
    (LOStep.root s a (app B a)) (by simp [spineArgs]) (t1a :: suffix)
  have h3 := loStep_lift_over_argument_suffix
    (LOStep.root (app B a) (app a (app B a)) t1a)
    (by simp [spineArgs]) suffix
  have h1' : LOStepsExact 1
      (applyLOArguments (terminalRuntimeCell 0 a) suffix)
      (applyLOArguments (app (app B a) (app B a)) (t1a :: suffix)) := by
    simpa [terminalRuntimeCell, tower, A, B, applyLOArguments, t1a] using
      LOStepsExact.next h1 (LOStepsExact.refl _)
  have h2' : LOStepsExact 1
      (applyLOArguments (app (app B a) (app B a)) (t1a :: suffix))
      (applyLOArguments
        (app (app s (app B a)) (app a (app B a))) (t1a :: suffix)) := by
    simpa [B, applyLOArguments] using LOStepsExact.next h2 (LOStepsExact.refl _)
  have h3' : LOStepsExact 1
      (applyLOArguments
        (app (app s (app B a)) (app a (app B a))) (t1a :: suffix))
      (applyLOArguments (app (app (app s s) a) t1a)
        (nextCell :: suffix)) := by
    simpa [B, applyLOArguments, nextCell] using
      LOStepsExact.next h3 (LOStepsExact.refl _)
  simpa [applyLOArguments, t1a, nextCell] using
    loStepsExact_trans h1' (loStepsExact_trans h2' h3')

#print axioms terminalRuntimeCell_zero_queue_return_lo_exact

/-- Apply the positive terminal core and any passive argument suffix. -/
def terminalPositiveMacroState (k : Nat) (x : Tpl) (suffix : List Tpl) : Tpl :=
  applyLOArguments s (terminalPositiveMacroCoreArgs k x ++ suffix)

/-- The complete experimentally discovered positive decrement is now
kernel-proved: one outer S expansion, the four-step terminal-cell expansion,
the two-step next tower peel, and one S contraction of the `B x` payload.
The generated three-term record and arbitrary suffix are retained. -/
theorem terminalPositiveMacro_step_lo (k : Nat) (x : Tpl)
    (suffix : List Tpl) :
    LOSteps (terminalPositiveMacroState (k + 1) x suffix)
      (terminalPositiveMacroState k x
        (terminalPositiveMacroRecord (k + 1) x ++ suffix)) := by
  let a := app B x
  let cell := terminalRuntimeCell (k + 1) a
  let predecessor := terminalRuntimeCell k a
  let t0a := app (tower 0) a
  let t1a := app (tower 1) a
  let z := app t0a cell
  let recordMiddle := app (app x cell) z
  let v := app (app x t1a) cell
  let zPred := app t0a predecessor
  let vPred := app (app x t1a) predecessor
  have hOuter := s_continuation_push_suffix_lo cell (app x cell) z
    (v :: suffix)
  have hCell := terminalRuntimeCell_positive_expand_lo k x
    (z :: recordMiddle :: v :: suffix)
  have hTower := archiveTower_positive_iterator_suffix_lo 0 a predecessor
    (vPred :: z :: recordMiddle :: v :: suffix)
  have hPayload := s_continuation_push_suffix_lo s x predecessor
    (zPred :: vPred :: z :: recordMiddle :: v :: suffix)
  have hOuter' :
      LOSteps (terminalPositiveMacroState (k + 1) x suffix)
        (applyLOArguments cell (z :: recordMiddle :: v :: suffix)) := by
    simpa [terminalPositiveMacroState, terminalPositiveMacroCoreArgs,
      applyLOArguments, List.append_assoc, a, cell, t0a, t1a, z, v] using hOuter
  have hCell' :
      LOSteps
        (applyLOArguments cell (z :: recordMiddle :: v :: suffix))
        (applyLOArguments
          (app (app t1a predecessor) (app (app x t1a) predecessor))
          (z :: recordMiddle :: v :: suffix)) := by
    simpa [terminalRuntimeCell, applyLOArguments, a, cell, predecessor,
      t1a, z, recordMiddle, v, List.append_assoc] using hCell
  have hTower' :
      LOSteps
        (applyLOArguments
          (app (app t1a predecessor) (app (app x t1a) predecessor))
          (z :: recordMiddle :: v :: suffix))
        (applyLOArguments (app (app a predecessor) zPred)
          (vPred :: z :: recordMiddle :: v :: suffix)) := by
    simpa [applyLOArguments, a, predecessor, t0a, t1a, z, recordMiddle,
      v, zPred, vPred, List.append_assoc] using hTower
  have hPayload' :
      LOSteps
        (applyLOArguments (app (app a predecessor) zPred)
          (vPred :: z :: recordMiddle :: v :: suffix))
        (terminalPositiveMacroState k x
          (terminalPositiveMacroRecord (k + 1) x ++ suffix)) := by
    simpa [terminalPositiveMacroState, terminalPositiveMacroCoreArgs,
      terminalPositiveMacroRecord, applyLOArguments, List.append_assoc, B,
      a, cell, predecessor, t0a, t1a, z, recordMiddle, v, zPred, vPred] using
      hPayload
  exact loSteps_trans hOuter'
    (loSteps_trans hCell' (loSteps_trans hTower' hPayload'))

#print axioms terminalPositiveMacro_step_lo

/-- At the zero boundary the core takes the outer S step and the five-step
zero-tower iterator path. The caller suffix and the final positive history
record remain attached to the distinct zero residual. -/
theorem terminalZeroMacro_boundary_lo (x : Tpl) (suffix : List Tpl) :
    let a := app B x
    let cell := terminalRuntimeCell 0 a
    let t1a := app (tower 1) a
    let z := app (app (tower 0) a) cell
    let recordMiddle := app (app x cell) z
    let v := app (app x t1a) cell
    LOSteps (terminalPositiveMacroState 0 x suffix)
      (applyLOArguments
        (app
          (app t1a (towerZeroIteratorTail a t1a))
          (app (app a t1a) (towerZeroIteratorTail a t1a)))
        (z :: recordMiddle :: v :: suffix)) := by
  dsimp
  let a := app B x
  let cell := terminalRuntimeCell 0 a
  let t1a := app (tower 1) a
  let z := app (app (tower 0) a) cell
  let recordMiddle := app (app x cell) z
  let v := app (app x t1a) cell
  have hOuter := s_continuation_push_suffix_lo cell (app x cell) z
    (v :: suffix)
  have hZero := tower_zero_iterator_suffix_lo a t1a
    (z :: recordMiddle :: v :: suffix)
  have hOuter' :
      LOSteps (terminalPositiveMacroState 0 x suffix)
        (applyLOArguments cell (z :: recordMiddle :: v :: suffix)) := by
    simpa [terminalPositiveMacroState, terminalPositiveMacroCoreArgs,
      applyLOArguments, List.append_assoc, a, cell, t1a, z, v] using hOuter
  have hZero' :
      LOSteps
        (applyLOArguments cell (z :: recordMiddle :: v :: suffix))
        (applyLOArguments
          (app
            (app t1a (towerZeroIteratorTail a t1a))
            (app (app a t1a) (towerZeroIteratorTail a t1a)))
          (z :: recordMiddle :: v :: suffix)) := by
    simpa [terminalRuntimeCell, applyLOArguments, a, cell, t1a, z,
      recordMiddle, v, List.append_assoc] using hZero
  exact loSteps_trans hOuter' hZero'

#print axioms terminalZeroMacro_boundary_lo

/-- The zero-boundary residual's leading positive tower invocation consumes
two further strict-LO contractions; all history and caller arguments remain
to its right. -/
theorem terminalZeroMacro_boundary_positive_iterator_lo (x : Tpl)
    (suffix : List Tpl) :
    let a := app B x
    let t1a := app (tower 1) a
    let tail := towerZeroIteratorTail a t1a
    let z := app (app (tower 0) a) (app (app (tower 0) a) t1a)
    let recordMiddle := app (app x (app (app (tower 0) a) t1a)) z
    let v := app (app x t1a) (app (app (tower 0) a) t1a)
    let rightArg := app (app a t1a) tail
    LOSteps
      (applyLOArguments
        (app (app t1a tail) rightArg)
        (z :: recordMiddle :: v :: suffix))
      (applyLOArguments
        (app (app a tail) (app (app (tower 0) a) tail))
        (rightArg :: z :: recordMiddle :: v :: suffix)) := by
  dsimp
  let a := app B x
  let t1a := app (tower 1) a
  let tail := towerZeroIteratorTail a t1a
  let z := app (app (tower 0) a) (app (app (tower 0) a) t1a)
  let recordMiddle := app (app x (app (app (tower 0) a) t1a)) z
  let v := app (app x t1a) (app (app (tower 0) a) t1a)
  let rightArg := app (app a t1a) tail
  let middle := app (app (app s a) (app (tower 0) a)) tail
  let predecessor := app (app (tower 0) a) tail
  have hfirst :
      LOStep (app (app (app (app s s) (tower 0)) a) tail) middle := by
    apply LOStep.left tail
    · intro u w r h
      simp at h
    · exact LOStep.root s (tower 0) a
  have hfirstArgs : 3 ≤ (spineArgs (app t1a tail)).length := by
    simp [t1a, spineArgs, tower, B]
  let trailing := rightArg :: z :: recordMiddle :: v :: suffix
  have hfirst' := loSteps_lift_over_argument_suffix hfirst hfirstArgs trailing
  have hsecond : LOStep middle (app (app a tail) predecessor) :=
    LOStep.root a (app (tower 0) a) tail
  have hmiddleArgs : 3 ≤ (spineArgs middle).length := by
    simp [middle, spineArgs]
  have hsecond' := loSteps_lift_over_argument_suffix hsecond hmiddleArgs trailing
  simpa [applyLOArguments, a, t1a, tail, z, recordMiddle, v, rightArg,
    middle, predecessor, trailing, tower, B, List.cons_append] using
      loSteps_trans hfirst' hsecond'

#print axioms terminalZeroMacro_boundary_positive_iterator_lo

/-- Combine the zero-boundary macro path and its leading positive iterator
peel into one exact eight-step theorem. -/
theorem terminalZeroMacro_eight_step_lo (x : Tpl) (suffix : List Tpl) :
    let a := app B x
    let t1a := app (tower 1) a
    let tail := towerZeroIteratorTail a t1a
    let cell := app (app (tower 0) a) t1a
    let z := app (app (tower 0) a) cell
    let recordMiddle := app (app x cell) z
    let v := app (app x t1a) cell
    let rightArg := app (app a t1a) tail
    LOSteps (terminalPositiveMacroState 0 x suffix)
      (applyLOArguments
        (app (app a tail) (app (app (tower 0) a) tail))
        (rightArg :: z :: recordMiddle :: v :: suffix)) := by
  dsimp
  exact loSteps_trans
    (terminalZeroMacro_boundary_lo x suffix)
    (terminalZeroMacro_boundary_positive_iterator_lo x suffix)

#print axioms terminalZeroMacro_eight_step_lo

/-- Continue the zero-boundary term through the next positive B-iterator
peel. The zero tail becomes the head with a predecessor payload; the
right-hand active argument and all history/caller terms remain retained. -/
theorem terminalZeroMacro_ten_step_lo (x : Tpl) (suffix : List Tpl) :
    let a := app B x
    let t1a := app (tower 1) a
    let tail := towerZeroIteratorTail a t1a
    let cell := app (app (tower 0) a) t1a
    let z := app (app (tower 0) a) cell
    let recordMiddle := app (app x cell) z
    let v := app (app x t1a) cell
    let rightArg := app (app a t1a) tail
    let predecessor := app (app (tower 0) a) tail
    LOSteps (terminalPositiveMacroState 0 x suffix)
      (applyLOArguments
        (app (app tail predecessor) (app (app x tail) predecessor))
        (rightArg :: z :: recordMiddle :: v :: suffix)) := by
  dsimp
  let a := app B x
  let t1a := app (tower 1) a
  let tail := towerZeroIteratorTail a t1a
  let cell := app (app (tower 0) a) t1a
  let z := app (app (tower 0) a) cell
  let recordMiddle := app (app x cell) z
  let v := app (app x t1a) cell
  let rightArg := app (app a t1a) tail
  let predecessor := app (app (tower 0) a) tail
  let trailing := rightArg :: z :: recordMiddle :: v :: suffix
  have hBoundary := terminalZeroMacro_boundary_lo x suffix
  have hIterator := terminalZeroMacro_boundary_positive_iterator_lo x suffix
  have hBIter := bIter_positive_iterator_suffix_lo 0 x tail predecessor trailing
  simpa [applyLOArguments, a, t1a, tail, cell, z, recordMiddle, v,
    rightArg, predecessor, trailing, bIter, tower, B, List.cons_append] using
      loSteps_trans hBoundary (loSteps_trans hIterator hBIter)

#print axioms terminalZeroMacro_ten_step_lo

theorem terminalSpineArgs_applyLOArguments (term : Tpl)
    (suffix : List Tpl) :
    spineArgs (applyLOArguments term suffix) = spineArgs term ++ suffix := by
  induction suffix generalizing term with
  | nil => simp [applyLOArguments]
  | cons argument rest ih =>
      simpa [applyLOArguments, spineArgs, List.append_assoc] using
        ih (app term argument)

/-- The zero-boundary residual has four more left-spine arguments than the
active four-argument macro core with the same passive suffix. This is an
external syntactic signature, not a term-level decoder. -/
theorem terminalZeroMacro_boundary_spine_arity (x : Tpl)
    (suffix : List Tpl) :
    let a := app B x
    let cell := terminalRuntimeCell 0 a
    let t1a := app (tower 1) a
    let z := app (app (tower 0) a) cell
    let recordMiddle := app (app x cell) z
    let v := app (app x t1a) cell
    (spineArgs
      (applyLOArguments
        (app
          (app t1a (towerZeroIteratorTail a t1a))
          (app (app a t1a) (towerZeroIteratorTail a t1a)))
        (z :: recordMiddle :: v :: suffix))).length = suffix.length + 8 := by
  dsimp
  rw [terminalSpineArgs_applyLOArguments]
  simp [spineArgs, tower, B, List.length_append, List.append_assoc]

/-- Positive macro states retain the four active arguments before their
passive suffix. -/
theorem terminalPositiveMacroState_spine_arity (k : Nat) (x : Tpl)
    (suffix : List Tpl) :
    (spineArgs (terminalPositiveMacroState k x suffix)).length =
      suffix.length + 4 := by
  rw [terminalPositiveMacroState, terminalSpineArgs_applyLOArguments]
  simp [terminalPositiveMacroCoreArgs, spineArgs, List.length_append,
    List.append_assoc]

/-- The exact next state of a positive active tower-pair dispatch. -/
def archiveActivePositiveIteratorNext (k : Nat) (payload : Tpl) : Tpl :=
  app
    (app payload (app (tower (k + 2)) payload))
    (app (app (tower k) payload) (app (tower (k + 2)) payload))

/-- The exact next state at the zero boundary of an active tower-pair dispatch. -/
def archiveActiveZeroIteratorNext (payload : Tpl) : Tpl :=
  let seed := app (tower 1) payload
  let tail := towerZeroIteratorTail payload seed
  app (app seed tail) (app (app payload seed) tail)

theorem applyLOArguments_suffix_left_injective (left right : Tpl)
    (suffix : List Tpl)
    (h : applyLOArguments left suffix = applyLOArguments right suffix) :
    left = right := by
  induction suffix generalizing left right with
  | nil => exact h
  | cons argument rest ih =>
      have h' :
          applyLOArguments (app left argument) rest =
            applyLOArguments (app right argument) rest := by
        simpa [applyLOArguments] using h
      exact (Tpl.app.inj (ih (app left argument) (app right argument) h')).1

/-- The positive second-dispatch result retains the payload injectively. -/
theorem archiveActivePositiveIteratorNext_injective (k : Nat)
    {left right : Tpl}
    (h : archiveActivePositiveIteratorNext k left =
      archiveActivePositiveIteratorNext k right) :
    left = right := by
  exact (Tpl.app.inj (Tpl.app.inj h).1).1

/-- The zero-boundary second-dispatch result also retains the payload
injectively. -/
theorem archiveActiveZeroIteratorNext_injective
    {left right : Tpl}
    (h : archiveActiveZeroIteratorNext left =
      archiveActiveZeroIteratorNext right) :
    left = right := by
  have hRoot := Tpl.app.inj h
  have hSeeds := Tpl.app.inj hRoot.1
  exact (Tpl.app.inj hSeeds.1).2

/-- Equal positive dispatch results after any common caller suffix imply equal
payloads. -/
theorem archiveActivePositiveIteratorNext_suffix_injective (k : Nat)
    (suffix : List Tpl) {left right : Tpl}
    (h : applyLOArguments (archiveActivePositiveIteratorNext k left) suffix =
      applyLOArguments (archiveActivePositiveIteratorNext k right) suffix) :
    left = right := by
  apply archiveActivePositiveIteratorNext_injective k
  exact applyLOArguments_suffix_left_injective _ _ suffix h

/-- Equal zero-boundary dispatch results after any common caller suffix imply
equal payloads. -/
theorem archiveActiveZeroIteratorNext_suffix_injective (suffix : List Tpl)
    {left right : Tpl}
    (h : applyLOArguments (archiveActiveZeroIteratorNext left) suffix =
      applyLOArguments (archiveActiveZeroIteratorNext right) suffix) :
    left = right := by
  apply archiveActiveZeroIteratorNext_injective
  exact applyLOArguments_suffix_left_injective _ _ suffix h

/-- The positive second counter iteration uses the relayed payload as its
step and leaves every outer argument available after the recursive result. -/
theorem archiveActive_positive_iterator_suffix_lo (k : Nat)
    (payload : Tpl) (suffix : List Tpl) :
    LOSteps
      (applyLOArguments (archiveActive (k + 1) payload) suffix)
      (applyLOArguments
        (app
          (app payload (app (tower (k + 2)) payload))
          (app (app (tower k) payload) (app (tower (k + 2)) payload)))
        suffix) := by
  simpa [archiveActive, applyLOArguments] using
    archiveTower_positive_iterator_suffix_lo k payload
      (app (tower (k + 2)) payload) suffix

/-- At the zero second-counter boundary, the generic zero iterator applies
with the relayed payload as its step and preserves all trailing data. -/
theorem archiveActive_zero_iterator_suffix_lo (payload : Tpl)
    (suffix : List Tpl) :
    LOSteps
      (applyLOArguments (archiveActive 0 payload) suffix)
      (applyLOArguments
        (app
          (app (app (tower 1) payload)
            (towerZeroIteratorTail payload (app (tower 1) payload)))
          (app (app payload (app (tower 1) payload))
            (towerZeroIteratorTail payload (app (tower 1) payload))))
        suffix) := by
  simpa [archiveActive, applyLOArguments] using
    tower_zero_iterator_suffix_lo payload (app (tower 1) payload) suffix

/-- Six selected contractions preprocess one arbitrary queue cell and expose
it as the head of the residual. The cell is then applied to the same derived
argument twice; its behavior can drive the next dispatch. Any later queue
suffix is retained verbatim. This is a local dispatcher interface, not yet a
closed queue-machine transition. -/
theorem archiveQueue_cell_dispatch_prefix_lo (q cell : Tpl)
    (suffix : List Tpl) :
    let x := app B q
    let y := app (tower 1) x
    let z := app (app (tower 0) x) cell
    LOSteps
      (applyLOArguments (app (app (app s s) x) y) (cell :: suffix))
      (applyLOArguments
        (app (app cell z) (app (app q cell) z))
        (app (app x y) cell :: suffix)) := by
  dsimp only
  let x := app B q
  let y := app (tower 1) x
  let z := app (app (tower 0) x) cell
  have h0 := s_continuation_push_suffix_lo s x y (cell :: suffix)
  have h1 := s_continuation_push_suffix_lo y (app x y) cell suffix
  have h2 := archiveTower_positive_iterator_suffix_lo 0 x cell
    (app (app x y) cell :: suffix)
  have h3 := s_continuation_push_suffix_lo s q cell
    (z :: app (app x y) cell :: suffix)
  have h4 := s_continuation_push_suffix_lo cell (app q cell) z
    (app (app x y) cell :: suffix)
  have h01 := loSteps_trans h0 h1
  have h012 : LOSteps
      (applyLOArguments (app (app (app s s) x) y) (cell :: suffix))
      (applyLOArguments
        (app (app x cell) (app (app (tower 0) x) cell))
        (app (app x y) cell :: suffix)) := by
    simpa [applyLOArguments, y] using loSteps_trans h01 h2
  have h0123 : LOSteps
      (applyLOArguments (app (app (app s s) x) y) (cell :: suffix))
      (applyLOArguments
        (app (app s cell) (app q cell))
        (z :: app (app x y) cell :: suffix)) := by
    have hbase := loSteps_trans h012 h3
    simpa [x, B, applyLOArguments] using hbase
  have hfinal := loSteps_trans h0123 h4
  simpa [applyLOArguments] using hfinal

#print axioms archiveQueue_cell_dispatch_prefix_lo

/-- Count the six selected contractions in the generic archive-cell
dispatcher, retaining the arbitrary caller suffix. -/
theorem archiveQueue_cell_dispatch_prefix_lo_exact (q cell : Tpl)
    (suffix : List Tpl) :
    let x := app B q
    let y := app (tower 1) x
    let z := app (app (tower 0) x) cell
    LOStepsExact 6
      (applyLOArguments (app (app (app s s) x) y) (cell :: suffix))
      (applyLOArguments
        (app (app cell z) (app (app q cell) z))
        (app (app x y) cell :: suffix)) := by
  dsimp
  let x := app B q
  let y := app (tower 1) x
  let z := app (app (tower 0) x) cell
  let g := app (app x y) cell
  have h0 := s_continuation_push_suffix_lo_exact s x y (cell :: suffix)
  have h1 := s_continuation_push_suffix_lo_exact y (app x y) cell suffix
  have h2 := archiveTower_positive_iterator_suffix_lo_exact 0 x cell
    (g :: suffix)
  have h3 := s_continuation_push_suffix_lo_exact s q cell
    (z :: g :: suffix)
  have h4 := s_continuation_push_suffix_lo_exact cell (app q cell) z
    (g :: suffix)
  have h01 := loStepsExact_trans h0 h1
  have h012 := loStepsExact_trans h01 h2
  have h0123 := loStepsExact_trans h012 h3
  have hfinal := loStepsExact_trans h0123 h4
  simpa [applyLOArguments, x, y, z, g, B] using hfinal

#print axioms archiveQueue_cell_dispatch_prefix_lo_exact

/-- After the six-step generic dispatch, the S-rooted tower-pair cell exposes
its `T_i a (T_1 a)` iterator call in one further strict-LO contraction.
This fixes the exact start state for a positive-layer terminal macro; it is
not by itself a return-to-dispatcher theorem. -/
theorem archiveQueue_tower_pair_terminal_seed_lo (q : Tpl) (i : Nat)
    (suffix : List Tpl) :
    let x := app B q
    let y := app (tower 1) x
    let a := app B x
    let base := app (app s (tower i)) (tower 1)
    let cell := app (app base a) y
    let z := app (app (tower 0) x) cell
    let qCell := app (app q cell) z
    let g := app (app x y) cell
    LOSteps
      (applyLOArguments (app (app (app s s) x) y) (cell :: suffix))
      (applyLOArguments
        (app (app (app (tower i) a) (app (tower 1) a)) y)
        (z :: qCell :: g :: suffix)) := by
  dsimp
  let x := app B q
  let y := app (tower 1) x
  let a := app B x
  let base := app (app s (tower i)) (tower 1)
  let cell := app (app base a) y
  let z := app (app (tower 0) x) cell
  let qCell := app (app q cell) z
  let g := app (app x y) cell
  have hDispatch := archiveQueue_cell_dispatch_prefix_lo q cell suffix
  have hArgs : 3 ≤ (spineArgs (app (app (app s (tower i)) (tower 1)) a)).length := by
    simp [spineArgs]
  have hRoot := loSteps_lift_over_argument_suffix
    (LOStep.root (tower i) (tower 1) a) hArgs
    (y :: z :: qCell :: g :: suffix)
  have hRoot' :
      LOSteps
        (applyLOArguments (app (app cell z) qCell) (g :: suffix))
        (applyLOArguments
          (app (app (app (tower i) a) (app (tower 1) a)) y)
          (z :: qCell :: g :: suffix)) := by
    simpa [applyLOArguments, cell, base] using hRoot
  simpa [x, y, a, base, cell, z, qCell, g, applyLOArguments] using
    loSteps_trans hDispatch hRoot'

#print axioms archiveQueue_tower_pair_terminal_seed_lo

theorem archiveQueue_tower_pair_terminal_seed_lo_exact (q : Tpl) (i : Nat)
    (suffix : List Tpl) :
    let x := app B q
    let y := app (tower 1) x
    let a := app B x
    let base := app (app s (tower i)) (tower 1)
    let cell := app (app base a) y
    let z := app (app (tower 0) x) cell
    let qCell := app (app q cell) z
    let g := app (app x y) cell
    LOStepsExact 7
      (applyLOArguments (app (app (app s s) x) y) (cell :: suffix))
      (applyLOArguments
        (app (app (app (tower i) a) (app (tower 1) a)) y)
        (z :: qCell :: g :: suffix)) := by
  dsimp
  let x := app B q
  let y := app (tower 1) x
  let a := app B x
  let base := app (app s (tower i)) (tower 1)
  let cell := app (app base a) y
  let z := app (app (tower 0) x) cell
  let qCell := app (app q cell) z
  let g := app (app x y) cell
  have hDispatch := archiveQueue_cell_dispatch_prefix_lo_exact q cell suffix
  have hArgs : 3 ≤ (spineArgs (app (app (app s (tower i)) (tower 1)) a)).length := by
    simp [spineArgs]
  have hRoot := loStep_lift_over_argument_suffix
    (LOStep.root (tower i) (tower 1) a) hArgs
    (y :: z :: qCell :: g :: suffix)
  have hRootExact := LOStepsExact.next hRoot (LOStepsExact.refl _)
  have hDispatch' :
      LOStepsExact 6
        (applyLOArguments (app (app (app s s) x) y) (cell :: suffix))
        (applyLOArguments (app (app cell z) qCell) (g :: suffix)) := by
    simpa [applyLOArguments, x, y, z, qCell, g] using hDispatch
  have hRoot' :
      LOStepsExact 1
        (applyLOArguments (app (app cell z) qCell) (g :: suffix))
        (applyLOArguments
          (app (app (app (tower i) a) (app (tower 1) a)) y)
          (z :: qCell :: g :: suffix)) := by
    simpa [applyLOArguments, cell, base] using hRootExact
  have h := loStepsExact_trans hDispatch' hRoot'
  simpa [applyLOArguments, x, y, a, base, cell, z, qCell, g] using h

#print axioms archiveQueue_tower_pair_terminal_seed_lo_exact

/-- The tower-pair queue cell has an exact all-index return route. Six
dispatcher steps and one S-cell exposure reach `T_i a (T_1 a)`; every
positive layer then costs eight contractions and prepends its three history
terms; the zero cell re-arms the dispatcher in three contractions. This is
one deterministic queue orbit, not a zero/nonzero branch or machine. -/
theorem archiveQueue_tower_pair_terminal_return_lo (q : Tpl) (i : Nat)
    (suffix : List Tpl) :
    let x := app B q
    let a := app B x
    let y := app (tower 1) x
    let base := app (app s (tower i)) (tower 1)
    let cell := app (app base a) y
    let z := app (app (tower 0) x) cell
    let qCell := app (app q cell) z
    let g := app (app x y) cell
    let nextCell := app (app a (app B a)) (app (tower 1) a)
    LOSteps
      (applyLOArguments (app (app (app s s) x) y) (cell :: suffix))
      (applyLOArguments (app (app (app s s) a) (app (tower 1) a))
        (nextCell :: terminalRuntimeCellHistory i x ++
          (y :: z :: qCell :: g :: suffix))) := by
  dsimp
  let x := app B q
  let a := app B x
  let y := app (tower 1) x
  let base := app (app s (tower i)) (tower 1)
  let cell := app (app base a) y
  let z := app (app (tower 0) x) cell
  let qCell := app (app q cell) z
  let g := app (app x y) cell
  let nextCell := app (app a (app B a)) (app (tower 1) a)
  have hSeed := archiveQueue_tower_pair_terminal_seed_lo q i suffix
  have hCountdown := terminalRuntimeCell_countdown_lo i x
    (y :: z :: qCell :: g :: suffix)
  have hZero := terminalRuntimeCell_zero_queue_return_lo a
    (terminalRuntimeCellHistory i x ++ (y :: z :: qCell :: g :: suffix))
  have hSeed' :
      LOSteps
        (applyLOArguments (app (app (app s s) x) y) (cell :: suffix))
        (applyLOArguments (terminalRuntimeCell i a)
          (y :: z :: qCell :: g :: suffix)) := by
    simpa [terminalRuntimeCell, x, a, y, base, cell, z, qCell, g,
      applyLOArguments] using hSeed
  have hCountdown' :
      LOSteps
        (applyLOArguments (terminalRuntimeCell i a)
          (y :: z :: qCell :: g :: suffix))
        (applyLOArguments (terminalRuntimeCell 0 a)
          (terminalRuntimeCellHistory i x ++ (y :: z :: qCell :: g :: suffix))) := by
    simpa [x, a, applyLOArguments] using hCountdown
  have hZero' :
      LOSteps
        (applyLOArguments (terminalRuntimeCell 0 a)
          (terminalRuntimeCellHistory i x ++ (y :: z :: qCell :: g :: suffix)))
        (applyLOArguments (app (app (app s s) a) (app (tower 1) a))
          (nextCell :: terminalRuntimeCellHistory i x ++
            (y :: z :: qCell :: g :: suffix))) := by
    simpa [applyLOArguments, nextCell, a] using hZero
  simpa [applyLOArguments, x, a, y, base, cell, z, qCell, g, nextCell,
    List.append_assoc] using
      loSteps_trans hSeed' (loSteps_trans hCountdown' hZero')

#print axioms archiveQueue_tower_pair_terminal_return_lo

/-- The all-index tower-pair terminal return takes exactly `8*i+10`
leftmost-outermost contractions, including arbitrary caller suffixes. -/
theorem archiveQueue_tower_pair_terminal_return_lo_exact (q : Tpl) (i : Nat)
    (suffix : List Tpl) :
    let x := app B q
    let a := app B x
    let y := app (tower 1) x
    let base := app (app s (tower i)) (tower 1)
    let cell := app (app base a) y
    let z := app (app (tower 0) x) cell
    let qCell := app (app q cell) z
    let g := app (app x y) cell
    let nextCell := app (app a (app B a)) (app (tower 1) a)
    LOStepsExact (8 * i + 10)
      (applyLOArguments (app (app (app s s) x) y) (cell :: suffix))
      (applyLOArguments (app (app (app s s) a) (app (tower 1) a))
        (nextCell :: terminalRuntimeCellHistory i x ++
          (y :: z :: qCell :: g :: suffix))) := by
  dsimp
  let x := app B q
  let a := app B x
  let y := app (tower 1) x
  let base := app (app s (tower i)) (tower 1)
  let cell := app (app base a) y
  let z := app (app (tower 0) x) cell
  let qCell := app (app q cell) z
  let g := app (app x y) cell
  let nextCell := app (app a (app B a)) (app (tower 1) a)
  have hSeed := archiveQueue_tower_pair_terminal_seed_lo_exact q i suffix
  have hCountdown := terminalRuntimeCell_countdown_lo_exact i x
    (y :: z :: qCell :: g :: suffix)
  have hZero := terminalRuntimeCell_zero_queue_return_lo_exact a
    (terminalRuntimeCellHistory i x ++ (y :: z :: qCell :: g :: suffix))
  have hSeed' :
      LOStepsExact 7
        (applyLOArguments (app (app (app s s) x) y) (cell :: suffix))
        (applyLOArguments (terminalRuntimeCell i a)
          (y :: z :: qCell :: g :: suffix)) := by
    simpa [terminalRuntimeCell, x, a, y, base, cell, z, qCell, g,
      applyLOArguments] using hSeed
  have hCountdown' :
      LOStepsExact (8 * i)
        (applyLOArguments (terminalRuntimeCell i a)
          (y :: z :: qCell :: g :: suffix))
        (applyLOArguments (terminalRuntimeCell 0 a)
          (terminalRuntimeCellHistory i x ++ (y :: z :: qCell :: g :: suffix))) := by
    simpa [x, a, applyLOArguments] using hCountdown
  have hZero' :
      LOStepsExact 3
        (applyLOArguments (terminalRuntimeCell 0 a)
          (terminalRuntimeCellHistory i x ++ (y :: z :: qCell :: g :: suffix)))
        (applyLOArguments (app (app (app s s) a) (app (tower 1) a))
          (nextCell :: terminalRuntimeCellHistory i x ++
            (y :: z :: qCell :: g :: suffix))) := by
    simpa [applyLOArguments, nextCell, a] using hZero
  have h := loStepsExact_trans hSeed' (loStepsExact_trans hCountdown' hZero')
  have hCount : 7 + (8 * i + 3) = 8 * i + 10 := by omega
  rw [hCount] at h
  exact h

#print axioms archiveQueue_tower_pair_terminal_return_lo_exact

/-- The generic queue-cell interface branches into distinct one-step
continuations for the closed cells `S` and `B`. The suffix remains available
after the branch contraction. -/
theorem archiveQueue_cell_S_transition_lo (q : Tpl) (suffix : List Tpl) :
    let x := app B q
    let y := app (tower 1) x
    let z := app (app (tower 0) x) s
    let v := app (app x y) s
    LOSteps
      (applyLOArguments (app (app (app s s) x) y) (s :: suffix))
      (applyLOArguments
        (app (app z v) (app (app (app q s) z) v)) suffix) := by
  let x := app B q
  let y := app (tower 1) x
  let z := app (app (tower 0) x) s
  let v := app (app x y) s
  have hdispatch := archiveQueue_cell_dispatch_prefix_lo q s suffix
  have hbranch := s_continuation_push_suffix_lo z (app (app q s) z) v suffix
  simpa [x, y, z, v, applyLOArguments] using loSteps_trans hdispatch hbranch

/-- The `B` cell follows a different two-contraction continuation from the
same generic interface, distinguishing it from the `S` cell. -/
theorem archiveQueue_cell_B_transition_lo (q : Tpl) (suffix : List Tpl) :
    let x := app B q
    let y := app (tower 1) x
    let z := app (app (tower 0) x) B
    let v := app (app x y) B
    let w := app (app q B) z
    LOSteps
      (applyLOArguments (app (app (app s s) x) y) (B :: suffix))
      (applyLOArguments (app (app w v) (app (app z w) v)) suffix) := by
  let x := app B q
  let y := app (tower 1) x
  let z := app (app (tower 0) x) B
  let v := app (app x y) B
  let w := app (app q B) z
  have hdispatch := archiveQueue_cell_dispatch_prefix_lo q B suffix
  have hfirst := s_continuation_push_suffix_lo s z w (v :: suffix)
  have hsecond := s_continuation_push_suffix_lo w (app z w) v suffix
  have hbranch := loSteps_trans hfirst hsecond
  simpa [x, y, z, v, w, B, applyLOArguments] using
    loSteps_trans hdispatch hbranch

/-- A tower-valued queue cell decrements its tower index while returning to
the same dispatcher prefix. The three terms generated by the generic dispatch
are retained after the new cell, before the arbitrary external suffix. -/
theorem archiveQueue_tower_cell_decrement_lo (q : Tpl) (k : Nat)
    (suffix : List Tpl) :
    let x := app B q
    let y := app (tower 1) x
    let a := app B x
    let oldCell := app (app (tower (k + 1)) a) y
    let newCell := app (app (tower k) a) y
    let z := app (app (tower 0) x) oldCell
    let w := app (app q oldCell) z
    let v := app (app x y) oldCell
    LOSteps
      (applyLOArguments (app (app (app s s) x) y) (oldCell :: suffix))
      (applyLOArguments (app (app (app s s) x) y)
        (newCell :: z :: w :: v :: suffix)) := by
  let x := app B q
  let y := app (tower 1) x
  let a := app B x
  let oldCell := app (app (tower (k + 1)) a) y
  let newCell := app (app (tower k) a) y
  let z := app (app (tower 0) x) oldCell
  let w := app (app q oldCell) z
  let v := app (app x y) oldCell
  have hdispatch := archiveQueue_cell_dispatch_prefix_lo q oldCell suffix
  have hdecrement := archiveTower_positive_iterator_suffix_lo k a y
    (z :: w :: v :: suffix)
  simpa [x, y, a, oldCell, newCell, z, w, v, B, applyLOArguments,
    List.append_assoc] using loSteps_trans hdispatch hdecrement

/-- History produced while a tower-valued queue cell counts down. The order
matches strict LO: each lower cell prepends its three records ahead of the
records retained from higher cells. -/
def archiveQueueTowerCellHistory (q x y : Tpl) : Nat → List Tpl
  | 0 => []
  | k + 1 =>
      let a := app B x
      let cell := app (app (tower (k + 1)) a) y
      let z := app (app (tower 0) x) cell
      let w := app (app q cell) z
      let v := app (app x y) cell
      archiveQueueTowerCellHistory q x y k ++ [z, w, v]

/-- A tower-valued cell returns to the same dispatcher prefix until its
index reaches zero. The theorem composes all positive-index decrements and
records the complete retained history for arbitrary trailing arguments. -/
theorem archiveQueue_tower_countdown_lo (q : Tpl) (n : Nat)
    (suffix : List Tpl) :
    let x := app B q
    let y := app (tower 1) x
    let a := app B x
    let initialCell := app (app (tower (n + 1)) a) y
    let zeroCell := app (app (tower 0) a) y
    LOSteps
      (applyLOArguments (app (app (app s s) x) y) (initialCell :: suffix))
      (applyLOArguments (app (app (app s s) x) y)
        (zeroCell :: archiveQueueTowerCellHistory q x y (n + 1) ++ suffix)) := by
  induction n generalizing suffix with
  | zero =>
      simpa [B, applyLOArguments, archiveQueueTowerCellHistory] using
        archiveQueue_tower_cell_decrement_lo q 0 suffix
  | succ n ih =>
      let x := app B q
      let y := app (tower 1) x
      let a := app B x
      let oldCell := app (app (tower (n + 2)) a) y
      let z := app (app (tower 0) x) oldCell
      let w := app (app q oldCell) z
      let v := app (app x y) oldCell
      have hfirst :
          LOSteps
            (applyLOArguments (app (app (app s s) x) y) (oldCell :: suffix))
            (applyLOArguments (app (app (app s s) x) y)
              (app (app (tower (n + 1)) a) y :: z :: w :: v :: suffix)) := by
        simpa [x, y, a, oldCell, z, w, v, B, applyLOArguments,
          Nat.add_assoc] using
          archiveQueue_tower_cell_decrement_lo q (n + 1) suffix
      have hrest := ih (z :: w :: v :: suffix)
      have h := loSteps_trans hfirst hrest
      simpa [x, y, a, oldCell, z, w, v, B, applyLOArguments,
        archiveQueueTowerCellHistory, List.append_assoc] using h

/-- The same selected-path decrement works for a unary B-iterator over any
base term, not only the fixed tower base `T_0`. -/
theorem archiveQueue_base_cell_decrement_lo (q base : Tpl) (k : Nat)
    (suffix : List Tpl) :
    let x := app B q
    let y := app (tower 1) x
    let a := app B x
    let oldCell := app (app (bIter (k + 1) base) a) y
    let newCell := app (app (bIter k base) a) y
    let z := app (app (tower 0) x) oldCell
    let w := app (app q oldCell) z
    let v := app (app x y) oldCell
    LOSteps
      (applyLOArguments (app (app (app s s) x) y) (oldCell :: suffix))
      (applyLOArguments (app (app (app s s) x) y)
        (newCell :: z :: w :: v :: suffix)) := by
  let x := app B q
  let y := app (tower 1) x
  let a := app B x
  let oldCell := app (app (bIter (k + 1) base) a) y
  let newCell := app (app (bIter k base) a) y
  let z := app (app (tower 0) x) oldCell
  let w := app (app q oldCell) z
  let v := app (app x y) oldCell
  have hdispatch := archiveQueue_cell_dispatch_prefix_lo q oldCell suffix
  have hdecrement := bIter_positive_iterator_suffix_lo k base a y
    (z :: w :: v :: suffix)
  simpa [x, y, a, oldCell, newCell, z, w, v, bIter, B,
    applyLOArguments, List.append_assoc] using loSteps_trans hdispatch hdecrement

/-- Accumulate arbitrary-base B-iterator cell decrements, retaining every
dispatch record and the caller's suffix exactly. -/
def archiveQueueBaseCellHistory (q x y base : Tpl) : Nat → List Tpl
  | 0 => []
  | k + 1 =>
      let a := app B x
      let cell := app (app (bIter (k + 1) base) a) y
      let z := app (app (tower 0) x) cell
      let w := app (app q cell) z
      let v := app (app x y) cell
      archiveQueueBaseCellHistory q x y base k ++ [z, w, v]

/-- The arbitrary-base counter cell reaches its base instance, retaining all
generated records in exact strict-LO order. -/
theorem archiveQueue_base_cell_countdown_lo (q base : Tpl) (n : Nat)
    (suffix : List Tpl) :
    let x := app B q
    let y := app (tower 1) x
    let a := app B x
    let initialCell := app (app (bIter (n + 1) base) a) y
    let baseCell := app (app base a) y
    LOSteps
      (applyLOArguments (app (app (app s s) x) y) (initialCell :: suffix))
      (applyLOArguments (app (app (app s s) x) y)
        (baseCell :: archiveQueueBaseCellHistory q x y base (n + 1) ++ suffix)) := by
  induction n generalizing suffix with
  | zero =>
      simpa [B, bIter, applyLOArguments, archiveQueueBaseCellHistory] using
        archiveQueue_base_cell_decrement_lo q base 0 suffix
  | succ n ih =>
      let x := app B q
      let y := app (tower 1) x
      let a := app B x
      let oldCell := app (app (bIter (n + 2) base) a) y
      let z := app (app (tower 0) x) oldCell
      let w := app (app q oldCell) z
      let v := app (app x y) oldCell
      have hfirst :
          LOSteps
            (applyLOArguments (app (app (app s s) x) y)
              (oldCell :: suffix))
            (applyLOArguments (app (app (app s s) x) y)
              (app (app (bIter (n + 1) base) a) y :: z :: w :: v :: suffix)) := by
        simpa [x, y, a, oldCell, z, w, v, B, bIter,
          applyLOArguments, Nat.add_assoc] using
            archiveQueue_base_cell_decrement_lo q base (n + 1) suffix
      have hrest := ih (z :: w :: v :: suffix)
      simpa [x, y, a, oldCell, z, w, v, B, bIter,
        archiveQueueBaseCellHistory, applyLOArguments,
        Nat.add_assoc, List.append_assoc] using loSteps_trans hfirst hrest

#print axioms archiveQueue_base_cell_decrement_lo
#print axioms archiveQueue_base_cell_countdown_lo

theorem archiveQueue_base_cell_decrement_lo_exact (q base : Tpl) (k : Nat)
    (suffix : List Tpl) :
    let x := app B q
    let y := app (tower 1) x
    let a := app B x
    let oldCell := app (app (bIter (k + 1) base) a) y
    let newCell := app (app (bIter k base) a) y
    let z := app (app (tower 0) x) oldCell
    let w := app (app q oldCell) z
    let v := app (app x y) oldCell
    LOStepsExact 8
      (applyLOArguments (app (app (app s s) x) y) (oldCell :: suffix))
      (applyLOArguments (app (app (app s s) x) y)
        (newCell :: z :: w :: v :: suffix)) := by
  dsimp
  let x := app B q
  let y := app (tower 1) x
  let a := app B x
  let oldCell := app (app (bIter (k + 1) base) a) y
  let newCell := app (app (bIter k base) a) y
  let z := app (app (tower 0) x) oldCell
  let w := app (app q oldCell) z
  let v := app (app x y) oldCell
  have hDispatch := archiveQueue_cell_dispatch_prefix_lo_exact q oldCell suffix
  have hDecrement := bIter_positive_iterator_suffix_lo_exact k base a y
    (z :: w :: v :: suffix)
  simpa [x, y, a, oldCell, newCell, z, w, v, bIter, B,
    applyLOArguments, List.append_assoc] using
      loStepsExact_trans hDispatch hDecrement

#print axioms archiveQueue_base_cell_decrement_lo_exact

theorem archiveQueue_base_cell_countdown_lo_exact (q base : Tpl) (n : Nat)
    (suffix : List Tpl) :
    let x := app B q
    let y := app (tower 1) x
    let a := app B x
    let initialCell := app (app (bIter (n + 1) base) a) y
    let baseCell := app (app base a) y
    LOStepsExact (8 * (n + 1))
      (applyLOArguments (app (app (app s s) x) y) (initialCell :: suffix))
      (applyLOArguments (app (app (app s s) x) y)
        (baseCell :: archiveQueueBaseCellHistory q x y base (n + 1) ++ suffix)) := by
  induction n generalizing suffix with
  | zero =>
      simpa [B, bIter, archiveQueueBaseCellHistory,
        applyLOArguments, List.append_assoc] using
          archiveQueue_base_cell_decrement_lo_exact q base 0 suffix
  | succ n ih =>
      let x := app B q
      let y := app (tower 1) x
      let a := app B x
      let oldCell := app (app (bIter (n + 2) base) a) y
      let z := app (app (tower 0) x) oldCell
      let w := app (app q oldCell) z
      let v := app (app x y) oldCell
      have hFirst := archiveQueue_base_cell_decrement_lo_exact q base (n + 1) suffix
      have hRest := ih (z :: w :: v :: suffix)
      have h := loStepsExact_trans hFirst hRest
      have hCount : 8 + 8 * (n + 1) = 8 * (n + 2) := by omega
      rw [hCount] at h
      simpa [x, y, a, oldCell, z, w, v, B, bIter,
        archiveQueueBaseCellHistory, applyLOArguments,
        List.append_assoc] using h

#print axioms archiveQueue_base_cell_countdown_lo_exact

/-- Canonical active cell expected by the queue-dispatch grammar for a
control argument `q`. -/
def archiveQueueCanonicalCell (q : Tpl) : Tpl :=
  let x := app B q
  let a := app B x
  app (app x a) (app (tower 1) x)

theorem sStep_lift_over_apply_args {t u : Tpl} (h : Step t u)
    (suffix : List Tpl) :
    Step (applyLOArguments t suffix) (applyLOArguments u suffix) := by
  induction suffix generalizing t u with
  | nil => simpa [applyLOArguments] using h
  | cons arg suffix ih =>
      have h' : Step (app t arg) (app u arg) := Step.left arg h
      simpa [applyLOArguments] using ih h'

/-- Arbitrary contextual S-reduction can contract the cell's internal `B q`
redex before the dispatcher selects it. This keeps the outer dispatcher
prefix but changes the canonical active cell. The candidate canonical
configuration family is therefore not closed under unrestricted reduction. -/
theorem archiveQueue_canonical_config_alternate_step (q : Tpl)
    (suffix : List Tpl) :
    let x := app B q
    let y := app (tower 1) x
    let a := app B x
    let brokenCell := app (app (app s a) (app q a)) y
    Step
      (applyLOArguments (app (app (app s s) x) y)
        (archiveQueueCanonicalCell q :: suffix))
      (applyLOArguments (app (app (app s s) x) y)
        (brokenCell :: suffix)) ∧
      ∀ q' : Tpl, brokenCell ≠ archiveQueueCanonicalCell q' := by
  dsimp
  let x := app B q
  let y := app (tower 1) x
  let a := app B x
  let canonicalCell := app (app x a) y
  let brokenCell := app (app (app s a) (app q a)) y
  have hCell : Step canonicalCell brokenCell := by
    change Step
      (app (app (app (app s s) q) a) y)
      (app (app (app s a) (app q a)) y)
    exact Step.left y (Step.root s q a)
  have hInDispatcher :
      Step
        (app (app (app (app s s) x) y) canonicalCell)
        (app (app (app (app s s) x) y) brokenCell) :=
    Step.right (app (app (app s s) x) y) hCell
  have hWithSuffix := sStep_lift_over_apply_args
    (t := app (app (app (app s s) x) y) canonicalCell)
    (u := app (app (app (app s s) x) y) brokenCell) hInDispatcher suffix
  have hDifferent : ∀ q' : Tpl, brokenCell ≠ archiveQueueCanonicalCell q' := by
    have hBrokenLen : (spineArgs brokenCell).length = 3 := by
      simp [brokenCell, spineArgs]
    intro q' h
    have hCanonicalLen : (spineArgs (archiveQueueCanonicalCell q')).length = 4 := by
      simp [archiveQueueCanonicalCell, spineArgs, B]
    have hlen := congrArg (fun t => (spineArgs t).length) h
    rw [hBrokenLen, hCanonicalLen] at hlen
    omega
  constructor
  · simpa [archiveQueueCanonicalCell, x, y, a, canonicalCell,
      brokenCell, applyLOArguments] using hWithSuffix
  · simpa [archiveQueueCanonicalCell, x, y, a, canonicalCell,
      brokenCell] using hDifferent

#print axioms archiveQueue_canonical_config_alternate_step

/-- Retained suffix block produced by one tower-pair cycle at B-depth `m`.
The terminal tower history comes first, then the four dispatcher records,
then the arbitrary-base countdown records. -/
def archiveQueueTowerPairCycleBlock (i m : Nat) : List Tpl :=
  let base := app (app s (tower i)) (tower 1)
  let q := bIter m base
  let x := app B q
  let y := app (tower 1) x
  let a := app B x
  let z := app (app (tower 0) x) (app (app base a) y)
  let qCell := app (app q (app (app base a) y)) z
  let g := app (app x y) (app (app base a) y)
  terminalRuntimeCellHistory i x ++
    ([y, z, qCell, g] ++ archiveQueueBaseCellHistory q x y base (m + 1))

private theorem archiveQueueBaseCellHistory_eq_flatMap (q x y base : Tpl)
    (k : Nat) :
    archiveQueueBaseCellHistory q x y base k =
      (List.range k).flatMap (fun j =>
        let cell := app (app (bIter (j + 1) base) (app B x)) y
        let z := app (app (tower 0) x) cell
        [z, app (app q cell) z, app (app x y) cell]) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp [archiveQueueBaseCellHistory, ih, List.range_succ,
        List.flatMap_append, List.flatMap_singleton]

/-- The B-power history block is exactly the corresponding arbitrary-base
queue-cycle block at `i=0,m=n-1`. -/
theorem archiveBPowerHistoryBlock_eq_archiveQueueTowerPairCycleBlock
    (m : Nat) :
    archiveBPowerHistoryBlock (m + 1) =
      archiveQueueTowerPairCycleBlock 0 m := by
  let base := archiveFrame 0
  let q := bIter m base
  let x := app B q
  let y := app (tower 1) x
  let a := app B x
  let cell := app (app base a) y
  let z := app (app (tower 0) x) cell
  let qCell := app (app q cell) z
  let g := app (app x y) cell
  have hEntry (j : Nat) :
      archiveBPowerHistoryEntry (m + 1) j =
        let relay := app (app (bIter j base) a) y
        let generated := app (app (tower 0) x) relay
        [generated, app (app q relay) generated, app (app x y) relay] := by
    cases j <;>
      simp [archiveBPowerHistoryEntry, archiveBPowerHistoryRelay,
        archiveFrame, base, q, x, y, a, bIter, B, tower,
        Nat.add_sub_cancel, Nat.succ_sub_one]
  have hEntries :
      (List.range (m + 2)).flatMap (archiveBPowerHistoryEntry (m + 1)) =
        [z, qCell, g] ++ archiveQueueBaseCellHistory q x y base (m + 1) := by
    rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    rw [hEntry 0]
    simp only [List.flatMap_singleton, List.flatMap_append]
    simp_rw [hEntry]
    rw [archiveQueueBaseCellHistory_eq_flatMap]
    rfl
  simp [archiveBPowerHistoryBlock, archiveQueueTowerPairCycleBlock,
    archiveQueueBaseCellHistory, archiveBPowerHistoryEntry,
    archiveBPowerHistoryRelay, archiveQueueBaseCellHistory_eq_flatMap,
    archiveFrame, base, q, x, y, a, cell, terminalRuntimeCellHistory,
    z, qCell, g, bIter, B, tower, hEntries]

#print axioms archiveBPowerHistoryBlock_eq_archiveQueueTowerPairCycleBlock

/-- Three deterministic LO contractions put every zero-index active payload
into the outer queue dispatcher shape, with its canonical queue cell. -/
theorem archiveActive_zero_queue_dispatch_source_lo_exact (x : Tpl)
    (suffix : List Tpl) :
    let y := app (tower 1) x
    let cell := app (app x (app B x)) y
    LOStepsExact 3
      (applyLOArguments (archiveActive 0 x) suffix)
      (applyLOArguments (app (app (app s s) x) y) (cell :: suffix)) := by
  dsimp only
  let y := app (tower 1) x
  let cell := app (app x (app B x)) y
  have h1 : LOStep (archiveActive 0 x)
      (app (app (app B x) (app B x)) y) := by
    change LOStep (app (app (tower 0) x) y)
      (app (app (app B x) (app B x)) y)
    apply LOStep.left y
    · exact appended_term_not_root_redex (by simp [spineArgs, tower, A, B])
    · change LOStep (app (app (app s B) B) x)
        (app (app B x) (app B x))
      exact LOStep.root B B x
  have h1' := loStep_lift_over_argument_suffix h1
    (by simp [spineArgs, archiveActive, tower, A, B]) suffix
  have h2core : LOStep
      (app (app (app B x) (app B x)) y)
      (app (app (app s (app B x)) (app x (app B x))) y) := by
    have hroot : LOStep
        (app (app (app s s) x) (app B x))
        (app (app s (app B x)) (app x (app B x))) :=
      LOStep.root s x (app B x)
    exact loStep_lift_over_argument_suffix hroot
      (by simp [spineArgs, B]) [y]
  have h2' := loStep_lift_over_argument_suffix h2core
    (by simp [spineArgs, B]) suffix
  have h3 : LOStep
      (app (app (app s (app B x)) (app x (app B x))) y)
      (app (app (app B x) y) cell) := by
    simpa [cell] using LOStep.root (app B x) (app x (app B x)) y
  have h3' := loStep_lift_over_argument_suffix h3
    (by simp [spineArgs, B]) suffix
  have e1 := LOStepsExact.next h1' (LOStepsExact.refl _)
  have e2 := LOStepsExact.next h2' (LOStepsExact.refl _)
  have e3 := LOStepsExact.next h3' (LOStepsExact.refl _)
  simpa [archiveActive, y, cell, B, applyLOArguments, List.cons_append] using
    loStepsExact_trans e1 (loStepsExact_trans e2 e3)

#print axioms archiveActive_zero_queue_dispatch_source_lo_exact

/-- Across `n` repeated cycles the most recently generated history is at the
front of the retained suffix. -/
def archiveQueueTowerPairCycleHistory (i m : Nat) : Nat → List Tpl
  | 0 => []
  | n + 1 =>
      archiveQueueTowerPairCycleHistory i (m + 1) n ++
        archiveQueueTowerPairCycleBlock i m

/-- Exact number of LO contractions in `n` successive cycles starting at
B-depth `m`. Each cycle drains depth `m` before incrementing it. -/
def archiveQueueTowerPairCycleSteps (i m : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 =>
      (8 * m + 8 * i + 18) + archiveQueueTowerPairCycleSteps i (m + 1) n

theorem archiveQueueTowerPairCycleSteps_formula (i m n : Nat) :
    archiveQueueTowerPairCycleSteps i m n =
      4 * n ^ 2 + (8 * m + 8 * i + 14) * n := by
  induction n generalizing m with
  | zero => simp [archiveQueueTowerPairCycleSteps]
  | succ n ih =>
      rw [archiveQueueTowerPairCycleSteps, ih (m + 1)]
      ring

theorem archiveQueueTowerPairCycleSteps_from_depth_three (i n : Nat) :
    archiveQueueTowerPairCycleSteps i 3 n =
      4 * n ^ 2 + (8 * i + 38) * n := by
  rw [archiveQueueTowerPairCycleSteps_formula]
  ring

#print axioms archiveQueueTowerPairCycleSteps_formula
#print axioms archiveQueueTowerPairCycleSteps_from_depth_three

/-- A canonical queue state whose control is `B^m (S T_i T_1)` completes one
native cycle: first the `(m+1)` generic B-cell countdowns drain the active
cell to `S T_i T_1`; then the all-index terminal return advances the control
by one B layer and rebuilds the canonical cell. Every generated record and
caller suffix is retained. -/
theorem archiveQueue_tower_pair_cycle_lo (i m : Nat)
    (suffix : List Tpl) :
    let base := app (app s (tower i)) (tower 1)
    let q := bIter m base
    let x := app B q
    let y := app (tower 1) x
    let a := app B x
    let startCell := app (app x a) y
    let nextCell := app (app a (app B a)) (app (tower 1) a)
    let z := app (app (tower 0) x) (app (app base a) y)
    let qCell := app (app q (app (app base a) y)) z
    let g := app (app x y) (app (app base a) y)
    LOSteps
      (applyLOArguments (app (app (app s s) x) y) (startCell :: suffix))
      (applyLOArguments (app (app (app s s) a) (app (tower 1) a))
        (nextCell :: archiveQueueTowerPairCycleBlock i m ++ suffix)) := by
  dsimp
  let base := app (app s (tower i)) (tower 1)
  let q := bIter m base
  let x := app B q
  let y := app (tower 1) x
  let a := app B x
  let startCell := app (app x a) y
  let nextCell := app (app a (app B a)) (app (tower 1) a)
  let z := app (app (tower 0) x) (app (app base a) y)
  let qCell := app (app q (app (app base a) y)) z
  let g := app (app x y) (app (app base a) y)
  let drainHistory := archiveQueueBaseCellHistory q x y base (m + 1)
  have hDrain := archiveQueue_base_cell_countdown_lo q base m suffix
  have hTerminal := archiveQueue_tower_pair_terminal_return_lo q i
    (drainHistory ++ suffix)
  have hDrain' :
      LOSteps
        (applyLOArguments (app (app (app s s) x) y) (startCell :: suffix))
        (applyLOArguments (app (app (app s s) x) y)
          (app (app base a) y :: drainHistory ++ suffix)) := by
    simpa [archiveQueueCanonicalCell, base, q, x, y, a, startCell,
      drainHistory, B, bIter, applyLOArguments, List.append_assoc] using hDrain
  have hTerminal' :
      LOSteps
        (applyLOArguments (app (app (app s s) x) y)
          (app (app base a) y :: drainHistory ++ suffix))
        (applyLOArguments (app (app (app s s) a) (app (tower 1) a))
          (nextCell :: terminalRuntimeCellHistory i x ++
            (y :: z :: qCell :: g :: (drainHistory ++ suffix)))) := by
    simpa [base, q, x, y, a, nextCell, z, qCell, g, drainHistory,
      applyLOArguments, List.append_assoc] using hTerminal
  simpa [archiveQueueTowerPairCycleBlock, base, q, x, y, a, startCell,
    nextCell, z, qCell, g, drainHistory, applyLOArguments,
    List.append_assoc] using loSteps_trans hDrain' hTerminal'

#print axioms archiveQueue_tower_pair_cycle_lo

/-- An arbitrary-base drain contributes eight contractions per B-layer;
the terminal tower return contributes `8*i+10`. This gives the exact
selected-path duration for one B-depth increment. -/
theorem archiveQueue_tower_pair_cycle_lo_exact (i m : Nat)
    (suffix : List Tpl) :
    let base := app (app s (tower i)) (tower 1)
    let q := bIter m base
    let x := app B q
    let y := app (tower 1) x
    let a := app B x
    let startCell := app (app x a) y
    let nextCell := app (app a (app B a)) (app (tower 1) a)
    let z := app (app (tower 0) x) (app (app base a) y)
    let qCell := app (app q (app (app base a) y)) z
    let g := app (app x y) (app (app base a) y)
    LOStepsExact (8 * m + 8 * i + 18)
      (applyLOArguments (app (app (app s s) x) y) (startCell :: suffix))
      (applyLOArguments (app (app (app s s) a) (app (tower 1) a))
        (nextCell :: archiveQueueTowerPairCycleBlock i m ++ suffix)) := by
  dsimp
  let base := app (app s (tower i)) (tower 1)
  let q := bIter m base
  let x := app B q
  let y := app (tower 1) x
  let a := app B x
  let startCell := app (app x a) y
  let nextCell := app (app a (app B a)) (app (tower 1) a)
  let z := app (app (tower 0) x) (app (app base a) y)
  let qCell := app (app q (app (app base a) y)) z
  let g := app (app x y) (app (app base a) y)
  let drainHistory := archiveQueueBaseCellHistory q x y base (m + 1)
  have hDrain := archiveQueue_base_cell_countdown_lo_exact q base m suffix
  have hTerminal := archiveQueue_tower_pair_terminal_return_lo_exact q i
    (drainHistory ++ suffix)
  have hDrain' :
      LOStepsExact (8 * (m + 1))
        (applyLOArguments (app (app (app s s) x) y) (startCell :: suffix))
        (applyLOArguments (app (app (app s s) x) y)
          (app (app base a) y :: drainHistory ++ suffix)) := by
    simpa [archiveQueueCanonicalCell, base, q, x, y, a, startCell,
      drainHistory, B, bIter, applyLOArguments, List.append_assoc] using hDrain
  have hTerminal' :
      LOStepsExact (8 * i + 10)
        (applyLOArguments (app (app (app s s) x) y)
          (app (app base a) y :: drainHistory ++ suffix))
        (applyLOArguments (app (app (app s s) a) (app (tower 1) a))
          (nextCell :: terminalRuntimeCellHistory i x ++
            (y :: z :: qCell :: g :: (drainHistory ++ suffix)))) := by
    simpa [base, q, x, y, a, nextCell, z, qCell, g, drainHistory,
      applyLOArguments, List.append_assoc] using hTerminal
  have h := loStepsExact_trans hDrain' hTerminal'
  have hCount : 8 * (m + 1) + (8 * i + 10) = 8 * m + 8 * i + 18 := by omega
  rw [hCount] at h
  simpa [archiveQueueTowerPairCycleBlock, base, q, x, y, a, startCell,
    nextCell, z, qCell, g, drainHistory, applyLOArguments,
    List.append_assoc] using h

#print axioms archiveQueue_tower_pair_cycle_lo_exact

/-- The queue-cycle macro has exactly the candidate B-power duration and
history block. Its endpoint is a queue state; the active-state theorem below
uses the shared countdown and terminal-seed sublemmas directly. -/
theorem archiveQueue_tower_pair_cycle_lo_exact_BPowerHistory (m : Nat)
    (suffix : List Tpl) :
    let base := archiveFrame 0
    let q := bIter m base
    let x := app B q
    let y := app (tower 1) x
    let a := app B x
    let startCell := archiveQueueCanonicalCell q
    let nextCell := archiveQueueCanonicalCell (app B q)
    LOStepsExact (8 * (m + 1) + 10)
      (applyLOArguments (app (app (app s s) x) y) (startCell :: suffix))
      (applyLOArguments (app (app (app s s) a) (app (tower 1) a))
        (nextCell :: archiveBPowerHistoryBlock (m + 1) ++ suffix)) := by
  dsimp
  have h := archiveQueue_tower_pair_cycle_lo_exact 0 m suffix
  have hcount : 8 * m + 18 = 8 * (m + 1) + 10 := by omega
  rw [hcount] at h
  rw [← archiveBPowerHistoryBlock_eq_archiveQueueTowerPairCycleBlock m] at h
  simpa [archiveQueueCanonicalCell, archiveFrame, bIter, B, applyLOArguments,
    List.append_assoc] using h

#print axioms archiveQueue_tower_pair_cycle_lo_exact_BPowerHistory

/-- Three contractions enter the matching queue dispatcher, `8*(m+1)` drain
the nested frame levels, and seven terminal-seed contractions return to the
active archive state. The resulting active transition has exact cost
`8*(m+1)+10` and retains the generated block before any caller suffix. -/
theorem archiveActive_zero_BPower_indexed_transition_lo_exact (m : Nat)
    (suffix : List Tpl) :
    let base := archiveFrame 0
    let payload := bIter (m + 1) base
    let nextPayload := bIter (m + 2) base
    LOStepsExact (8 * (m + 1) + 10)
      (applyLOArguments (archiveActive 0 payload) suffix)
      (applyLOArguments (archiveActive 0 nextPayload)
        (archiveBPowerHistoryBlock (m + 1) ++ suffix)) := by
  dsimp only
  let base := archiveFrame 0
  let q := bIter m base
  let x := app B q
  let y := app (tower 1) x
  let a := app B x
  let cell := app (app base a) y
  let z := app (app (tower 0) x) cell
  let qCell := app (app q cell) z
  let g := app (app x y) cell
  let drainHistory := archiveQueueBaseCellHistory q x y base (m + 1)
  have hBlock : archiveBPowerHistoryBlock (m + 1) =
      y :: z :: qCell :: g :: drainHistory := by
    calc
      archiveBPowerHistoryBlock (m + 1) =
          archiveQueueTowerPairCycleBlock 0 m :=
        archiveBPowerHistoryBlock_eq_archiveQueueTowerPairCycleBlock m
      _ = y :: z :: qCell :: g :: drainHistory := by
        simp [archiveQueueTowerPairCycleBlock, terminalRuntimeCellHistory,
          archiveFrame, base, q, x, y, a, cell, z, qCell, g, drainHistory,
          bIter, B, tower]
  have hBridge := archiveActive_zero_queue_dispatch_source_lo_exact x suffix
  have hDrain := archiveQueue_base_cell_countdown_lo_exact q base m suffix
  have hDrain' :
      LOStepsExact (8 * (m + 1))
        (applyLOArguments (app (app (app s s) x) y)
          (app (app x a) y :: suffix))
        (applyLOArguments (app (app (app s s) x) y)
          (cell :: drainHistory ++ suffix)) := by
    simpa [archiveQueueCanonicalCell, archiveFrame, base, q, x, y, a,
      cell, drainHistory, bIter, B, applyLOArguments, List.append_assoc] using hDrain
  have hSeed := archiveQueue_tower_pair_terminal_seed_lo_exact q 0
    (drainHistory ++ suffix)
  have hSeed' :
      LOStepsExact 7
        (applyLOArguments (app (app (app s s) x) y)
          (cell :: drainHistory ++ suffix))
        (applyLOArguments (archiveActive 0 a)
          (y :: z :: qCell :: g :: drainHistory ++ suffix)) := by
    simpa [archiveActive, archiveFrame, base, q, x, y, a, cell, z,
      qCell, g, drainHistory, B, bIter, applyLOArguments,
      List.append_assoc] using hSeed
  have h := loStepsExact_trans hBridge (loStepsExact_trans hDrain' hSeed')
  have hCount : 3 + (8 * (m + 1) + 7) = 8 * (m + 1) + 10 := by omega
  rw [hCount] at h
  have hHistory :
      (y :: z :: qCell :: g :: drainHistory) ++ suffix =
        archiveBPowerHistoryBlock (m + 1) ++ suffix := by
    rw [← hBlock]
  rw [hHistory] at h
  simpa [archiveActive, archiveFrame, base, q, x, a, bIter, B,
    List.append_assoc] using h

#print axioms archiveActive_zero_BPower_indexed_transition_lo_exact

/-- Repeat the B-depth-incrementing native cycle any finite number of times.
The control reaches `B^(m+n) (S T_i T_1)` and the complete retained history
is given by `archiveQueueTowerPairCycleHistory`. This is an unbounded family
of verified finite paths, not by itself a universal-machine encoding. -/
theorem archiveQueue_tower_pair_iterated_cycle_lo (i m cycles : Nat)
    (suffix : List Tpl) :
    let base := app (app s (tower i)) (tower 1)
    let startQ := bIter m base
    let startX := app B startQ
    let startY := app (tower 1) startX
    let startCell := archiveQueueCanonicalCell startQ
    let finalQ := bIter (cycles + m) base
    let finalX := app B finalQ
    let finalY := app (tower 1) finalX
    let finalCell := archiveQueueCanonicalCell finalQ
    LOSteps
      (applyLOArguments (app (app (app s s) startX) startY)
        (startCell :: suffix))
      (applyLOArguments (app (app (app s s) finalX) finalY)
        (finalCell :: archiveQueueTowerPairCycleHistory i m cycles ++ suffix)) := by
  induction cycles generalizing m suffix with
  | zero =>
      simp only [archiveQueueTowerPairCycleHistory, Nat.zero_add]
      exact LOSteps.refl _
  | succ cycles ih =>
      let base := app (app s (tower i)) (tower 1)
      let q := bIter m base
      let x := app B q
      let y := app (tower 1) x
      let a := app B x
      let block := archiveQueueTowerPairCycleBlock i m
      have hFirst := archiveQueue_tower_pair_cycle_lo i m suffix
      have hRest := ih (m + 1) (block ++ suffix)
      have hFirst' :
          LOSteps
            (applyLOArguments (app (app (app s s) x) y)
              (archiveQueueCanonicalCell q :: suffix))
            (applyLOArguments (app (app (app s s) a) (app (tower 1) a))
              (archiveQueueCanonicalCell (app B q) :: block ++ suffix)) := by
        simpa [base, q, x, y, a, archiveQueueCanonicalCell,
          archiveQueueTowerPairCycleBlock, block, applyLOArguments,
          List.append_assoc] using hFirst
      have hRest' :
          LOSteps
            (applyLOArguments (app (app (app s s) a) (app (tower 1) a))
              (archiveQueueCanonicalCell (app B q) :: block ++ suffix))
            (applyLOArguments
              (app (app (app s s) (app B (bIter (cycles + (m + 1)) base)))
                (app (tower 1) (app B (bIter (cycles + (m + 1)) base))))
              (archiveQueueCanonicalCell (bIter (cycles + (m + 1)) base) ::
                archiveQueueTowerPairCycleHistory i (m + 1) cycles ++
                  block ++ suffix)) := by
        simpa [base, q, x, y, a, archiveQueueCanonicalCell,
          bIter, applyLOArguments, Nat.add_assoc, Nat.add_comm,
          Nat.add_left_comm] using hRest
      simpa [archiveQueueTowerPairCycleHistory, archiveQueueCanonicalCell,
        base, q, x, y, a, block, bIter, applyLOArguments, Nat.add_assoc,
        Nat.add_comm, Nat.add_left_comm, List.append_assoc] using
        loSteps_trans hFirst' hRest'

#print axioms archiveQueue_tower_pair_iterated_cycle_lo

theorem archiveQueue_tower_pair_iterated_cycle_lo_exact (i m cycles : Nat)
    (suffix : List Tpl) :
    let base := app (app s (tower i)) (tower 1)
    let startQ := bIter m base
    let startX := app B startQ
    let startY := app (tower 1) startX
    let startCell := archiveQueueCanonicalCell startQ
    let finalQ := bIter (cycles + m) base
    let finalX := app B finalQ
    let finalY := app (tower 1) finalX
    let finalCell := archiveQueueCanonicalCell finalQ
    LOStepsExact (archiveQueueTowerPairCycleSteps i m cycles)
      (applyLOArguments (app (app (app s s) startX) startY)
        (startCell :: suffix))
      (applyLOArguments (app (app (app s s) finalX) finalY)
        (finalCell :: archiveQueueTowerPairCycleHistory i m cycles ++ suffix)) := by
  induction cycles generalizing m suffix with
  | zero =>
      simp only [archiveQueueTowerPairCycleSteps, archiveQueueTowerPairCycleHistory,
        Nat.zero_add]
      exact LOStepsExact.refl _
  | succ cycles ih =>
      let base := app (app s (tower i)) (tower 1)
      let q := bIter m base
      let x := app B q
      let y := app (tower 1) x
      let a := app B x
      let block := archiveQueueTowerPairCycleBlock i m
      have hFirst := archiveQueue_tower_pair_cycle_lo_exact i m suffix
      have hRest := ih (m + 1) (block ++ suffix)
      have hFirst' :
          LOStepsExact (8 * m + 8 * i + 18)
            (applyLOArguments (app (app (app s s) x) y)
              (archiveQueueCanonicalCell q :: suffix))
            (applyLOArguments (app (app (app s s) a) (app (tower 1) a))
              (archiveQueueCanonicalCell (app B q) :: block ++ suffix)) := by
        simpa [base, q, x, y, a, archiveQueueCanonicalCell,
          archiveQueueTowerPairCycleBlock, block, applyLOArguments,
          List.append_assoc] using hFirst
      have hRest' :
          LOStepsExact (archiveQueueTowerPairCycleSteps i (m + 1) cycles)
            (applyLOArguments (app (app (app s s) a) (app (tower 1) a))
              (archiveQueueCanonicalCell (app B q) :: block ++ suffix))
            (applyLOArguments
              (app (app (app s s) (app B (bIter (cycles + (m + 1)) base)))
                (app (tower 1) (app B (bIter (cycles + (m + 1)) base))))
              (archiveQueueCanonicalCell (bIter (cycles + (m + 1)) base) ::
                archiveQueueTowerPairCycleHistory i (m + 1) cycles ++
                  block ++ suffix)) := by
        simpa [base, q, x, y, a, archiveQueueCanonicalCell,
          bIter, applyLOArguments, Nat.add_assoc, Nat.add_comm,
          Nat.add_left_comm] using hRest
      have h := loStepsExact_trans hFirst' hRest'
      simpa [archiveQueueTowerPairCycleSteps, archiveQueueTowerPairCycleHistory,
        archiveQueueCanonicalCell, base, q, x, y, a, block, bIter,
        applyLOArguments, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm,
        List.append_assoc] using h

#print axioms archiveQueue_tower_pair_iterated_cycle_lo_exact

theorem archiveQueue_tower_pair_iterated_cycle_lo_exact_formula
    (i m cycles : Nat) (suffix : List Tpl) :
    let base := app (app s (tower i)) (tower 1)
    let startQ := bIter m base
    let startX := app B startQ
    let startY := app (tower 1) startX
    let startCell := archiveQueueCanonicalCell startQ
    let finalQ := bIter (cycles + m) base
    let finalX := app B finalQ
    let finalY := app (tower 1) finalX
    let finalCell := archiveQueueCanonicalCell finalQ
    LOStepsExact (4 * cycles ^ 2 + (8 * m + 8 * i + 14) * cycles)
      (applyLOArguments (app (app (app s s) startX) startY)
        (startCell :: suffix))
      (applyLOArguments (app (app (app s s) finalX) finalY)
        (finalCell :: archiveQueueTowerPairCycleHistory i m cycles ++ suffix)) := by
  simpa [archiveQueueTowerPairCycleSteps_formula] using
    archiveQueue_tower_pair_iterated_cycle_lo_exact i m cycles suffix

#print axioms archiveQueue_tower_pair_iterated_cycle_lo_exact_formula

/-- Each additional native cycle adds exactly two S leaves to the queued
control. -/
theorem bIter_tplLeaves (n : Nat) (base : Tpl) :
    tplLeaves (bIter n base) = 2 * n + tplLeaves base := by
  induction n with
  | zero => simp [bIter]
  | succ n ih =>
      simp [bIter, B, tplLeaves, ih]
      omega

theorem archiveQueue_tower_pair_iterated_control_growth (i m cycles : Nat) :
    let base := app (app s (tower i)) (tower 1)
    tplLeaves (bIter (cycles + m) base) =
      tplLeaves (bIter m base) + 2 * cycles := by
  dsimp
  rw [bIter_tplLeaves, bIter_tplLeaves]
  omega

#print axioms bIter_tplLeaves
#print axioms archiveQueue_tower_pair_iterated_control_growth

/-- Instantiate the arbitrary-base countdown at the exact first-return
shape observed for `q₀ = S (T_i) T_1`: three B-prefix levels in the active
cell drain while the outer control `B (B q₀)` stays fixed. -/
theorem archiveQueue_tower_pair_cell_countdown_lo (i : Nat)
    (suffix : List Tpl) :
    let base := app (app s (tower i)) (tower 1)
    let q := app B (app B base)
    let x := app B q
    let y := app (tower 1) x
    let a := app B x
    let initialCell := app (app (bIter 3 base) a) y
    let baseCell := app (app base a) y
    LOSteps
      (applyLOArguments (app (app (app s s) x) y)
        (initialCell :: suffix))
      (applyLOArguments (app (app (app s s) x) y)
        (baseCell :: archiveQueueBaseCellHistory q x y base 3 ++ suffix)) := by
  dsimp only
  let base := app (app s (tower i)) (tower 1)
  let q := app B (app B base)
  let x := app B q
  let y := app (tower 1) x
  let a := app B x
  let initialCell := app (app (bIter 3 base) a) y
  let baseCell := app (app base a) y
  simpa [base, q, x, y, a, initialCell, baseCell, B, bIter,
    applyLOArguments] using archiveQueue_base_cell_countdown_lo q base 2 suffix

#print axioms archiveQueue_tower_pair_cell_countdown_lo

/-- The first contraction after the generic queue dispatch unfolds the
zero-index cell `C_0 = T_0 (B X) (T_1 X)`. It exposes two copies of `B (B X)`
and leaves the cell's iterator argument and every generated/history suffix
in place. This is an exact zero-endpoint prefix, not a readout or a
nontermination theorem. -/
theorem archiveQueue_zero_cell_unfold_lo (q : Tpl) (suffix : List Tpl) :
    let x := app B q
    let y := app (tower 1) x
    let a := app B x
    let zeroCell := app (app (tower 0) a) y
    let z := app (app (tower 0) x) zeroCell
    let w := app (app q zeroCell) z
    let v := app (app x y) zeroCell
    LOSteps
      (applyLOArguments (app (app (app s s) x) y) (zeroCell :: suffix))
      (applyLOArguments (app (app B a) (app B a))
        (y :: z :: w :: v :: suffix)) := by
  let x := app B q
  let y := app (tower 1) x
  let a := app B x
  let zeroCell := app (app (tower 0) a) y
  let z := app (app (tower 0) x) zeroCell
  let w := app (app q zeroCell) z
  let v := app (app x y) zeroCell
  have hdispatch := archiveQueue_cell_dispatch_prefix_lo q zeroCell suffix
  have hargs : 3 ≤ (spineArgs (app (app (app s B) B) a)).length := by
    simp [spineArgs]
  have hunfold := loSteps_lift_over_argument_suffix
    (LOStep.root B B a) hargs (y :: z :: w :: v :: suffix)
  simpa [x, y, a, zeroCell, z, w, v, B, tower, applyLOArguments,
    List.append_assoc] using loSteps_trans hdispatch hunfold

/-- After the zero cell unfolds, its selected continuation evaluates the
positive iterator and then reaches the original control `q` with a new
payload. The old iterator branch and all dispatch-history terms remain as an
explicit suffix. This is a selected-path control handoff, not yet a closed
zero/nonzero machine. -/
theorem archiveQueue_zero_cell_control_handoff_lo (q : Tpl)
    (suffix : List Tpl) :
    let x := app B q
    let y := app (tower 1) x
    let a := app B x
    let zeroCell := app (app (tower 0) a) y
    let z := app (app (tower 0) x) zeroCell
    let w := app (app q zeroCell) z
    let v := app (app x y) zeroCell
    let e := app (app a (app B a)) y
    let r := app (app (tower 0) x) e
    let g := app (app a y) e
    LOSteps
      (applyLOArguments (app (app (app s s) x) y) (zeroCell :: suffix))
      (applyLOArguments (app (app e r) (app (app q e) r))
        (g :: z :: w :: v :: suffix)) := by
  let x := app B q
  let y := app (tower 1) x
  let a := app B x
  let zeroCell := app (app (tower 0) a) y
  let z := app (app (tower 0) x) zeroCell
  let w := app (app q zeroCell) z
  let v := app (app x y) zeroCell
  let e := app (app a (app B a)) y
  let r := app (app (tower 0) x) e
  let g := app (app a y) e
  have h0 := archiveQueue_zero_cell_unfold_lo q suffix
  have hargs1 : 3 ≤ (spineArgs (app (app (app s s) a) (app B a))).length := by
    simp [spineArgs]
  have h1 := loSteps_lift_over_argument_suffix
    (LOStep.root s a (app B a)) hargs1 (y :: z :: w :: v :: suffix)
  have hargs2 : 3 ≤ (spineArgs (app (app (app s (app B a))
      (app a (app B a))) y)).length := by
    simp [spineArgs]
  have h2 := loSteps_lift_over_argument_suffix
    (LOStep.root (app B a) (app a (app B a)) y) hargs2
    (z :: w :: v :: suffix)
  have hargs3 : 3 ≤ (spineArgs (app (app (app s s) a) y)).length := by
    simp [spineArgs]
  have h3 := loSteps_lift_over_argument_suffix
    (LOStep.root s a y) hargs3 (e :: z :: w :: v :: suffix)
  have hargs4 : 3 ≤ (spineArgs (app (app (app s y) (app a y)) e)).length := by
    simp [spineArgs]
  have h4 := loSteps_lift_over_argument_suffix
    (LOStep.root y (app a y) e) hargs4 (z :: w :: v :: suffix)
  have h5 := archiveTower_positive_iterator_suffix_lo 0 x e
    (g :: z :: w :: v :: suffix)
  have h6 := s_continuation_push_suffix_lo s q e
    (r :: g :: z :: w :: v :: suffix)
  have h7 := s_continuation_push_suffix_lo e (app q e) r
    (g :: z :: w :: v :: suffix)
  have hfinal := loSteps_trans h0
    (loSteps_trans h1 (loSteps_trans h2 (loSteps_trans h3
      (loSteps_trans h4 (loSteps_trans h5 (loSteps_trans h6 h7))))))
  simpa [x, y, a, zeroCell, z, w, v, e, r, g, B, tower,
    applyLOArguments, List.append_assoc] using hfinal

/-- One further leftmost-outermost step after the zero-cell handoff unfolds
the leading `B X (B A)` redex. The original control call and the complete
archive/history suffix remain applied. This is an exact continuation prefix,
not a zero-test decoder. -/
theorem archiveQueue_zero_cell_control_handoff_next_lo (q : Tpl)
    (suffix : List Tpl) :
    let x := app B q
    let a := app B x
    let y := app (tower 1) x
    let e := app (app a (app B a)) y
    let r := app (app (tower 0) x) e
    let qCall := app (app q e) r
    let g := app (app a y) e
    let zeroCell := app (app (tower 0) a) y
    let z := app (app (tower 0) x) zeroCell
    let w := app (app q zeroCell) z
    let v := app (app x y) zeroCell
    let eNext := app (app (app s (app B a)) (app x (app B a))) y
    LOSteps
      (applyLOArguments (app (app e r) qCall)
        (g :: z :: w :: v :: suffix))
      (applyLOArguments (app (app eNext r) qCall)
        (g :: z :: w :: v :: suffix)) := by
  dsimp only
  let x := app B q
  let a := app B x
  let y := app (tower 1) x
  let e := app (app a (app B a)) y
  let r := app (app (tower 0) x) e
  let qCall := app (app q e) r
  let g := app (app a y) e
  let zeroCell := app (app (tower 0) a) y
  let z := app (app (tower 0) x) zeroCell
  let w := app (app q zeroCell) z
  let v := app (app x y) zeroCell
  let eNext := app (app (app s (app B a)) (app x (app B a))) y
  have hargs :
      3 ≤ (spineArgs (app (app (app s s) x) (app B a))).length := by
    simp [spineArgs]
  exact loSteps_lift_over_argument_suffix
    (LOStep.root s x (app B a)) hargs
    (y :: r :: qCall :: g :: z :: w :: v :: suffix)

/-- Lift one selected LO contraction over a finite saturated left-spine suffix. -/
theorem archiveQueue_lo_step_lift_suffix_one {a b : Tpl}
    (hstep : LOStep a b) (hargs : 3 ≤ (spineArgs a).length)
    (suffix : List Tpl) :
    LOStep (applyLOArguments a suffix) (applyLOArguments b suffix) := by
  induction suffix generalizing a b with
  | nil => simpa [applyLOArguments] using hstep
  | cons argument rest ih =>
      have hstep' : LOStep (app a argument) (app b argument) := by
        apply LOStep.left argument
        · exact appended_term_not_root_redex hargs
        · exact hstep
      have hargs' : 3 ≤ (spineArgs (app a argument)).length := by
        simp [spineArgs]
        omega
      simpa [applyLOArguments] using ih hstep' hargs'

/-- For every control and retained suffix, the first five strict-LO steps
after the zero-cell handoff have this exact residual. -/
theorem archiveQueue_control_post_handoff_five_lo
    (q : Tpl) (suffix : List Tpl) :
    let x := app B q
    let a := app B x
    let y := app (tower 1) x
    let e := app (app a (app B a)) y
    let r := app (app (tower 0) x) e
    let qCall := app (app q e) r
    let g := app (app a y) e
    let zeroCell := app (app (tower 0) a) y
    let z := app (app (tower 0) x) zeroCell
    let w := app (app q zeroCell) z
    let v := app (app x y) zeroCell
    let eNext := app (app (app s (app B a)) (app x (app B a))) y
    let p := app B a
    let u := app (app x p) y
    let v1 := app (app (tower 0) x) u
    let uy := app (app a y) u
    let hist := [r, qCall, g, z, w, v] ++ suffix
    LOSteps
      (applyLOArguments eNext hist)
      (applyLOArguments (app (app x u) v1) (uy :: hist)) := by
  dsimp only
  let x := app B q
  let a := app B x
  let y := app (tower 1) x
  let e := app (app a (app B a)) y
  let r := app (app (tower 0) x) e
  let qCall := app (app q e) r
  let g := app (app a y) e
  let zeroCell := app (app (tower 0) a) y
  let z := app (app (tower 0) x) zeroCell
  let w := app (app q zeroCell) z
  let v := app (app x y) zeroCell
  let eNext := app (app (app s (app B a)) (app x (app B a))) y
  let p := app B a
  let u := app (app x p) y
  let v1 := app (app (tower 0) x) u
  let uy := app (app a y) u
  let hist := [r, qCall, g, z, w, v] ++ suffix
  have h1 : LOStep (applyLOArguments eNext hist)
      (applyLOArguments (app (app p y) u) hist) := by
    simpa [eNext, u, p, B, applyLOArguments] using
      archiveQueue_lo_step_lift_suffix_one
        (LOStep.root p (app x p) y)
        (by simp [spineArgs]) hist
  have h2 : LOStep
      (applyLOArguments (app (app p y) u) hist)
      (applyLOArguments (app (app s y) (app a y)) (u :: hist)) := by
    simpa [p, B, applyLOArguments] using
      archiveQueue_lo_step_lift_suffix_one
        (LOStep.root s a y) (by simp [spineArgs])
        (u :: hist)
  have h3 : LOStep
      (applyLOArguments (app (app s y) (app a y)) (u :: hist))
      (applyLOArguments (app (app y u) uy) hist) := by
    simpa [uy, applyLOArguments] using
      archiveQueue_lo_step_lift_suffix_one
        (LOStep.root y (app a y) u)
        (by simp [spineArgs]) hist
  have h4 : LOStep
      (applyLOArguments (app (app y u) uy) hist)
      (applyLOArguments (app (app s x) (app (tower 0) x))
        (u :: uy :: hist)) := by
    simpa [y, B, tower, applyLOArguments] using
      archiveQueue_lo_step_lift_suffix_one
        (LOStep.root s (tower 0) x) (by simp [spineArgs])
        (u :: uy :: hist)
  have h5 : LOStep
      (applyLOArguments (app (app s x) (app (tower 0) x))
        (u :: uy :: hist))
      (applyLOArguments (app (app x u) v1) (uy :: hist)) := by
    simpa [v1, applyLOArguments] using
      archiveQueue_lo_step_lift_suffix_one
        (LOStep.root x (app (tower 0) x) u) (by simp [spineArgs])
        (uy :: hist)
  have hchain := loSteps_trans (LOSteps.next h1 (LOSteps.refl _))
    (loSteps_trans (LOSteps.next h2 (LOSteps.refl _))
    (loSteps_trans (LOSteps.next h3 (LOSteps.refl _))
    (loSteps_trans (LOSteps.next h4 (LOSteps.refl _))
      (LOSteps.next h5 (LOSteps.refl _)))))
  simpa [x, a, y, e, r, qCall, g, zeroCell, z, w, v, eNext, p,
    u, v1, uy, hist, B, tower, applyLOArguments,
    List.append_assoc] using hchain

#print axioms archiveQueue_control_post_handoff_five_lo

/-- The sixth post-handoff LO contraction exposes the control `q` in the
residual. This records exactly where the fixed-`B` continuation stops being
uniform; it is still a selected finite prefix, not a dispatcher theorem. -/
theorem archiveQueue_control_post_handoff_six_lo
    (q : Tpl) (suffix : List Tpl) :
    let x := app B q
    let a := app B x
    let y := app (tower 1) x
    let e := app (app a (app B a)) y
    let r := app (app (tower 0) x) e
    let qCall := app (app q e) r
    let g := app (app a y) e
    let zeroCell := app (app (tower 0) a) y
    let z := app (app (tower 0) x) zeroCell
    let w := app (app q zeroCell) z
    let v := app (app x y) zeroCell
    let eNext := app (app (app s (app B a)) (app x (app B a))) y
    let p := app B a
    let u := app (app x p) y
    let v1 := app (app (tower 0) x) u
    let uy := app (app a y) u
    let hist := [r, qCall, g, z, w, v] ++ suffix
    LOSteps
      (applyLOArguments eNext hist)
      (applyLOArguments (app (app s u) (app q u)) (v1 :: uy :: hist)) := by
  dsimp only
  let x := app B q
  let a := app B x
  let y := app (tower 1) x
  let e := app (app a (app B a)) y
  let r := app (app (tower 0) x) e
  let qCall := app (app q e) r
  let g := app (app a y) e
  let zeroCell := app (app (tower 0) a) y
  let z := app (app (tower 0) x) zeroCell
  let w := app (app q zeroCell) z
  let v := app (app x y) zeroCell
  let eNext := app (app (app s (app B a)) (app x (app B a))) y
  let p := app B a
  let u := app (app x p) y
  let v1 := app (app (tower 0) x) u
  let uy := app (app a y) u
  let hist := [r, qCall, g, z, w, v] ++ suffix
  have hfive := archiveQueue_control_post_handoff_five_lo q suffix
  have hsix : LOStep
      (applyLOArguments (app (app x u) v1) (uy :: hist))
      (applyLOArguments (app (app s u) (app q u)) (v1 :: uy :: hist)) := by
    simpa [x, B, applyLOArguments] using
      archiveQueue_lo_step_lift_suffix_one
        (LOStep.root s q u) (by simp [spineArgs])
        (v1 :: uy :: hist)
  simpa [x, a, y, e, r, qCall, g, zeroCell, z, w, v, eNext,
    p, u, v1, uy, hist, B, tower, applyLOArguments,
    List.append_assoc] using
      loSteps_trans hfive (LOSteps.next hsix (LOSteps.refl _))

#print axioms archiveQueue_control_post_handoff_six_lo

/-- The next contraction is also uniform: the S-headed residual dispatches
`v1` to both `u` and `q u`, while preserving the older history. -/
theorem archiveQueue_control_post_handoff_seven_lo
    (q : Tpl) (suffix : List Tpl) :
    let x := app B q
    let a := app B x
    let y := app (tower 1) x
    let e := app (app a (app B a)) y
    let r := app (app (tower 0) x) e
    let qCall := app (app q e) r
    let g := app (app a y) e
    let zeroCell := app (app (tower 0) a) y
    let z := app (app (tower 0) x) zeroCell
    let w := app (app q zeroCell) z
    let v := app (app x y) zeroCell
    let eNext := app (app (app s (app B a)) (app x (app B a))) y
    let p := app B a
    let u := app (app x p) y
    let v1 := app (app (tower 0) x) u
    let uy := app (app a y) u
    let qU := app q u
    let qUV1 := app qU v1
    let hist := [r, qCall, g, z, w, v] ++ suffix
    LOSteps
      (applyLOArguments eNext hist)
      (applyLOArguments (app (app u v1) qUV1) (uy :: hist)) := by
  dsimp only
  let x := app B q
  let a := app B x
  let y := app (tower 1) x
  let e := app (app a (app B a)) y
  let r := app (app (tower 0) x) e
  let qCall := app (app q e) r
  let g := app (app a y) e
  let zeroCell := app (app (tower 0) a) y
  let z := app (app (tower 0) x) zeroCell
  let w := app (app q zeroCell) z
  let v := app (app x y) zeroCell
  let eNext := app (app (app s (app B a)) (app x (app B a))) y
  let p := app B a
  let u := app (app x p) y
  let v1 := app (app (tower 0) x) u
  let uy := app (app a y) u
  let qU := app q u
  let qUV1 := app qU v1
  let hist := [r, qCall, g, z, w, v] ++ suffix
  have hsix := archiveQueue_control_post_handoff_six_lo q suffix
  have hstep : LOStep
      (applyLOArguments (app (app s u) (app q u)) (v1 :: uy :: hist))
      (applyLOArguments (app (app u v1) qUV1) (uy :: hist)) := by
    simpa [qU, qUV1, applyLOArguments] using
      archiveQueue_lo_step_lift_suffix_one
        (LOStep.root u (app q u) v1) (by simp [spineArgs])
        (uy :: hist)
  simpa [x, a, y, e, r, qCall, g, zeroCell, z, w, v, eNext,
    p, u, v1, uy, qU, qUV1, hist, B, tower, applyLOArguments,
    List.append_assoc] using
      loSteps_trans hsix (LOSteps.next hstep (LOSteps.refl _))

#print axioms archiveQueue_control_post_handoff_seven_lo

/-- Three further steps reduce the left control wrapper, uniformly in `q`.
The resulting redex is now at the encoded `Y` branch, with the q-dependent
term `q (B A) Y` retained as an argument. -/
theorem archiveQueue_control_post_handoff_ten_lo
    (q : Tpl) (suffix : List Tpl) :
    let x := app B q
    let a := app B x
    let y := app (tower 1) x
    let e := app (app a (app B a)) y
    let r := app (app (tower 0) x) e
    let qCall := app (app q e) r
    let g := app (app a y) e
    let zeroCell := app (app (tower 0) a) y
    let z := app (app (tower 0) x) zeroCell
    let w := app (app q zeroCell) z
    let v := app (app x y) zeroCell
    let eNext := app (app (app s (app B a)) (app x (app B a))) y
    let p := app B a
    let u := app (app x p) y
    let v1 := app (app (tower 0) x) u
    let uy := app (app a y) u
    let qUV1 := app (app q u) v1
    let qp := app q p
    let qpy := app qp y
    let hist := [r, qCall, g, z, w, v] ++ suffix
    LOSteps
      (applyLOArguments eNext hist)
      (applyLOArguments (app (app s y) (app a y))
        (qpy :: v1 :: qUV1 :: uy :: hist)) := by
  dsimp only
  let x := app B q
  let a := app B x
  let y := app (tower 1) x
  let e := app (app a (app B a)) y
  let r := app (app (tower 0) x) e
  let qCall := app (app q e) r
  let g := app (app a y) e
  let zeroCell := app (app (tower 0) a) y
  let z := app (app (tower 0) x) zeroCell
  let w := app (app q zeroCell) z
  let v := app (app x y) zeroCell
  let eNext := app (app (app s (app B a)) (app x (app B a))) y
  let p := app B a
  let u := app (app x p) y
  let v1 := app (app (tower 0) x) u
  let uy := app (app a y) u
  let qUV1 := app (app q u) v1
  let qp := app q p
  let qpy := app qp y
  let hist := [r, qCall, g, z, w, v] ++ suffix
  have hseven := archiveQueue_control_post_handoff_seven_lo q suffix
  have h8 : LOStep
      (applyLOArguments (app (app u v1) qUV1) (uy :: hist))
      (applyLOArguments (app (app (app s p) qp) y)
        (v1 :: qUV1 :: uy :: hist)) := by
    simpa [x, B, u, qp, applyLOArguments] using
      archiveQueue_lo_step_lift_suffix_one
        (LOStep.root s q p) (by simp [spineArgs])
        (y :: v1 :: qUV1 :: uy :: hist)
  have h9 : LOStep
      (applyLOArguments (app (app (app s p) qp) y)
        (v1 :: qUV1 :: uy :: hist))
      (applyLOArguments (app (app p y) qpy)
        (v1 :: qUV1 :: uy :: hist)) := by
    simpa [qpy, applyLOArguments] using
      archiveQueue_lo_step_lift_suffix_one
        (LOStep.root p qp y) (by simp [spineArgs])
        (v1 :: qUV1 :: uy :: hist)
  have h10 : LOStep
      (applyLOArguments (app (app p y) qpy)
        (v1 :: qUV1 :: uy :: hist))
      (applyLOArguments (app (app s y) (app a y))
        (qpy :: v1 :: qUV1 :: uy :: hist)) := by
    simpa [p, B, applyLOArguments] using
      archiveQueue_lo_step_lift_suffix_one
        (LOStep.root s a y) (by simp [spineArgs])
        (qpy :: v1 :: qUV1 :: uy :: hist)
  have hchain := loSteps_trans hseven
    (loSteps_trans (LOSteps.next h8 (LOSteps.refl _))
    (loSteps_trans (LOSteps.next h9 (LOSteps.refl _))
      (LOSteps.next h10 (LOSteps.refl _))))
  simpa [x, a, y, e, r, qCall, g, zeroCell, z, w, v, eNext,
    p, u, v1, uy, qUV1, qp, qpy, hist, B, tower, applyLOArguments,
    List.append_assoc] using hchain

#print axioms archiveQueue_control_post_handoff_ten_lo

/-- Uniform arbitrary-control form of the 15-step trace. The residual is
headed by `q (B A) Y`; the next two generated arguments are explicit and all
earlier history plus the caller suffix remain present. -/
theorem archiveQueue_control_post_handoff_fifteen_lo
    (q : Tpl) (suffix : List Tpl) :
    let x := app B q
    let a := app B x
    let y := app (tower 1) x
    let e := app (app a (app B a)) y
    let r := app (app (tower 0) x) e
    let qCall := app (app q e) r
    let g := app (app a y) e
    let zeroCell := app (app (tower 0) a) y
    let z := app (app (tower 0) x) zeroCell
    let w := app (app q zeroCell) z
    let v := app (app x y) zeroCell
    let eNext := app (app (app s (app B a)) (app x (app B a))) y
    let p := app B a
    let u := app (app x p) y
    let v1 := app (app (tower 0) x) u
    let uy := app (app a y) u
    let qUV1 := app (app q u) v1
    let qpy := app (app q p) y
    let py := app (app a y) qpy
    let v2 := app (app (tower 0) x) qpy
    let qv2 := app (app q qpy) v2
    let hist := [r, qCall, g, z, w, v] ++ suffix
    LOSteps
      (applyLOArguments eNext hist)
      (applyLOArguments (app (app qpy v2) qv2)
        (py :: v1 :: qUV1 :: uy :: hist)) := by
  dsimp only
  let x := app B q
  let a := app B x
  let y := app (tower 1) x
  let e := app (app a (app B a)) y
  let r := app (app (tower 0) x) e
  let qCall := app (app q e) r
  let g := app (app a y) e
  let zeroCell := app (app (tower 0) a) y
  let z := app (app (tower 0) x) zeroCell
  let w := app (app q zeroCell) z
  let v := app (app x y) zeroCell
  let eNext := app (app (app s (app B a)) (app x (app B a))) y
  let p := app B a
  let u := app (app x p) y
  let v1 := app (app (tower 0) x) u
  let uy := app (app a y) u
  let qUV1 := app (app q u) v1
  let qpy := app (app q p) y
  let py := app (app a y) qpy
  let v2 := app (app (tower 0) x) qpy
  let qv2 := app (app q qpy) v2
  let hist := [r, qCall, g, z, w, v] ++ suffix
  have hten := archiveQueue_control_post_handoff_ten_lo q suffix
  have h11 : LOStep
      (applyLOArguments (app (app s y) (app a y))
        (qpy :: v1 :: qUV1 :: uy :: hist))
      (applyLOArguments (app (app y qpy) py)
        (v1 :: qUV1 :: uy :: hist)) := by
    simpa [py, applyLOArguments] using
      archiveQueue_lo_step_lift_suffix_one
        (LOStep.root y (app a y) qpy) (by simp [spineArgs])
        (v1 :: qUV1 :: uy :: hist)
  have h12 : LOStep
      (applyLOArguments (app (app y qpy) py)
        (v1 :: qUV1 :: uy :: hist))
      (applyLOArguments (app (app s x) (app (tower 0) x))
        (qpy :: py :: v1 :: qUV1 :: uy :: hist)) := by
    simpa [y, B, tower, applyLOArguments] using
      archiveQueue_lo_step_lift_suffix_one
        (LOStep.root s (tower 0) x) (by simp [spineArgs])
        (qpy :: py :: v1 :: qUV1 :: uy :: hist)
  have h13 : LOStep
      (applyLOArguments (app (app s x) (app (tower 0) x))
        (qpy :: py :: v1 :: qUV1 :: uy :: hist))
      (applyLOArguments (app (app x qpy) v2)
        (py :: v1 :: qUV1 :: uy :: hist)) := by
    simpa [v2, applyLOArguments] using
      archiveQueue_lo_step_lift_suffix_one
        (LOStep.root x (app (tower 0) x) qpy)
        (by simp [spineArgs]) (py :: v1 :: qUV1 :: uy :: hist)
  have h14 : LOStep
      (applyLOArguments (app (app x qpy) v2)
        (py :: v1 :: qUV1 :: uy :: hist))
      (applyLOArguments (app (app s qpy) (app q qpy))
        (v2 :: py :: v1 :: qUV1 :: uy :: hist)) := by
    simpa [x, B, applyLOArguments] using
      archiveQueue_lo_step_lift_suffix_one
        (LOStep.root s q qpy) (by simp [spineArgs])
        (v2 :: py :: v1 :: qUV1 :: uy :: hist)
  have h15 : LOStep
      (applyLOArguments (app (app s qpy) (app q qpy))
        (v2 :: py :: v1 :: qUV1 :: uy :: hist))
      (applyLOArguments (app (app qpy v2) qv2)
        (py :: v1 :: qUV1 :: uy :: hist)) := by
    simpa [qv2, applyLOArguments] using
      archiveQueue_lo_step_lift_suffix_one
        (LOStep.root qpy (app q qpy) v2)
        (by simp [spineArgs]) (py :: v1 :: qUV1 :: uy :: hist)
  have hchain := loSteps_trans hten
    (loSteps_trans (LOSteps.next h11 (LOSteps.refl _))
    (loSteps_trans (LOSteps.next h12 (LOSteps.refl _))
    (loSteps_trans (LOSteps.next h13 (LOSteps.refl _))
    (loSteps_trans (LOSteps.next h14 (LOSteps.refl _))
      (LOSteps.next h15 (LOSteps.refl _))))))
  simpa [x, a, y, e, r, qCall, g, zeroCell, z, w, v, eNext,
    p, u, v1, uy, qUV1, qpy, py, v2, qv2, hist, B, tower,
    applyLOArguments, List.append_assoc] using hchain

#print axioms archiveQueue_control_post_handoff_fifteen_lo


/-- A fixed-control refinement of the zero-cell trace: for `q=B`, fifteen
additional LO contractions after the already proved handoff step expose the
exact redex `B (B A) Y`. The explicit suffix retains every history term. This
is a finite selected path, not a general dispatcher or a readout theorem. -/
theorem archiveQueue_B_control_post_handoff_fifteen_lo
    (suffix : List Tpl) :
    let q := B
    let x := app B q
    let a := app B x
    let y := app (tower 1) x
    let e := app (app a (app B a)) y
    let r := app (app (tower 0) x) e
    let qCall := app (app q e) r
    let g := app (app a y) e
    let zeroCell := app (app (tower 0) a) y
    let z := app (app (tower 0) x) zeroCell
    let w := app (app q zeroCell) z
    let v := app (app x y) zeroCell
    let eNext := app (app (app s (app B a)) (app x (app B a))) y
    let p := app B a
    let u := app (app x p) y
    let v1 := app (app (tower 0) x) u
    let uy := app (app a y) u
    let up := app (app B p) y
    let py := app (app a y) up
    let v2 := app (app (tower 0) x) up
    let upTail := app (app B u) v1
    let v2Tail := app (app B up) v2
    LOSteps
      (applyLOArguments eNext (r :: qCall :: g :: z :: w :: v :: suffix))
      (applyLOArguments (app (app (app s s) p) y)
        (v2 :: v2Tail :: py :: v1 :: upTail :: uy ::
          r :: qCall :: g :: z :: w :: v :: suffix)) := by
  dsimp only
  let q := B
  let x := app B q
  let a := app B x
  let y := app (tower 1) x
  let e := app (app a (app B a)) y
  let r := app (app (tower 0) x) e
  let qCall := app (app q e) r
  let g := app (app a y) e
  let zeroCell := app (app (tower 0) a) y
  let z := app (app (tower 0) x) zeroCell
  let w := app (app q zeroCell) z
  let v := app (app x y) zeroCell
  let eNext := app (app (app s (app B a)) (app x (app B a))) y
  let p := app B a
  let u := app (app x p) y
  let v1 := app (app (tower 0) x) u
  let uy := app (app a y) u
  let up := app (app B p) y
  let py := app (app a y) up
  let v2 := app (app (tower 0) x) up
  let upTail := app (app B u) v1
  let v2Tail := app (app B up) v2
  let hist := [r, qCall, g, z, w, v] ++ suffix
  have h1 : LOStep (applyLOArguments eNext hist)
      (applyLOArguments (app (app p y) u) hist) := by
    simpa [eNext, u, p, B, applyLOArguments] using
      archiveQueue_lo_step_lift_suffix_one (LOStep.root p (app x p) y)
        (by simp [spineArgs]) hist
  have h2 : LOStep (applyLOArguments (app (app p y) u) hist)
      (applyLOArguments (app (app s y) (app a y)) (u :: hist)) := by
    simpa [p, B, applyLOArguments] using
      archiveQueue_lo_step_lift_suffix_one (LOStep.root s a y)
        (by simp [spineArgs]) (u :: hist)
  have h3 : LOStep
      (applyLOArguments (app (app s y) (app a y)) (u :: hist))
      (applyLOArguments (app (app y u) uy) hist) := by
    simpa [uy, applyLOArguments] using
      archiveQueue_lo_step_lift_suffix_one (LOStep.root y (app a y) u)
        (by simp [spineArgs]) hist
  have h4 : LOStep (applyLOArguments (app (app y u) uy) hist)
      (applyLOArguments (app (app s x) (app (tower 0) x))
        (u :: uy :: hist)) := by
    simpa [y, B, tower, applyLOArguments] using
      archiveQueue_lo_step_lift_suffix_one
        (LOStep.root s (tower 0) x) (by simp [spineArgs])
        (u :: uy :: hist)
  have h5 : LOStep
      (applyLOArguments (app (app s x) (app (tower 0) x))
        (u :: uy :: hist))
      (applyLOArguments (app (app x u) v1) (uy :: hist)) := by
    simpa [v1, applyLOArguments] using
      archiveQueue_lo_step_lift_suffix_one
        (LOStep.root x (app (tower 0) x) u) (by simp [spineArgs])
        (uy :: hist)
  have h6 : LOStep (applyLOArguments (app (app x u) v1) (uy :: hist))
      (applyLOArguments (app (app s u) (app B u)) (v1 :: uy :: hist)) := by
    simpa [x, q, B, applyLOArguments] using
      archiveQueue_lo_step_lift_suffix_one (LOStep.root s B u)
        (by simp [spineArgs]) (v1 :: uy :: hist)
  have h7 : LOStep
      (applyLOArguments (app (app s u) (app B u)) (v1 :: uy :: hist))
      (applyLOArguments (app (app u v1) upTail) (uy :: hist)) := by
    simpa [upTail, applyLOArguments] using
      archiveQueue_lo_step_lift_suffix_one
        (LOStep.root u (app B u) v1) (by simp [spineArgs])
        (uy :: hist)
  have h8 : LOStep
      (applyLOArguments (app (app u v1) upTail) (uy :: hist))
      (applyLOArguments (app (app s p) (app B p))
        (y :: v1 :: upTail :: uy :: hist)) := by
    simpa [u, x, q, B, applyLOArguments] using
      archiveQueue_lo_step_lift_suffix_one (LOStep.root s B p)
        (by simp [spineArgs]) (y :: v1 :: upTail :: uy :: hist)
  have h9 : LOStep
      (applyLOArguments (app (app s p) (app B p))
        (y :: v1 :: upTail :: uy :: hist))
      (applyLOArguments (app (app p y) up) (v1 :: upTail :: uy :: hist)) := by
    simpa [up, applyLOArguments] using
      archiveQueue_lo_step_lift_suffix_one
        (LOStep.root p (app B p) y) (by simp [spineArgs])
        (v1 :: upTail :: uy :: hist)
  have h10 : LOStep
      (applyLOArguments (app (app p y) up) (v1 :: upTail :: uy :: hist))
      (applyLOArguments (app (app s y) (app a y))
        (up :: v1 :: upTail :: uy :: hist)) := by
    simpa [p, B, applyLOArguments] using
      archiveQueue_lo_step_lift_suffix_one (LOStep.root s a y)
        (by simp [spineArgs]) (up :: v1 :: upTail :: uy :: hist)
  have h11 : LOStep
      (applyLOArguments (app (app s y) (app a y))
        (up :: v1 :: upTail :: uy :: hist))
      (applyLOArguments (app (app y up) py)
        (v1 :: upTail :: uy :: hist)) := by
    simpa [py, applyLOArguments] using
      archiveQueue_lo_step_lift_suffix_one
        (LOStep.root y (app a y) up) (by simp [spineArgs])
        (v1 :: upTail :: uy :: hist)
  have h12 : LOStep
      (applyLOArguments (app (app y up) py) (v1 :: upTail :: uy :: hist))
      (applyLOArguments (app (app s x) (app (tower 0) x))
        (up :: py :: v1 :: upTail :: uy :: hist)) := by
    simpa [y, B, tower, applyLOArguments] using
      archiveQueue_lo_step_lift_suffix_one
        (LOStep.root s (tower 0) x) (by simp [spineArgs])
        (up :: py :: v1 :: upTail :: uy :: hist)
  have h13 : LOStep
      (applyLOArguments (app (app s x) (app (tower 0) x))
        (up :: py :: v1 :: upTail :: uy :: hist))
      (applyLOArguments (app (app x up) v2)
        (py :: v1 :: upTail :: uy :: hist)) := by
    simpa [v2, applyLOArguments] using
      archiveQueue_lo_step_lift_suffix_one
        (LOStep.root x (app (tower 0) x) up) (by simp [spineArgs])
        (py :: v1 :: upTail :: uy :: hist)
  have h14 : LOStep
      (applyLOArguments (app (app x up) v2)
        (py :: v1 :: upTail :: uy :: hist))
      (applyLOArguments (app (app s up) (app B up))
        (v2 :: py :: v1 :: upTail :: uy :: hist)) := by
    simpa [x, q, B, applyLOArguments] using
      archiveQueue_lo_step_lift_suffix_one (LOStep.root s B up)
        (by simp [spineArgs]) (v2 :: py :: v1 :: upTail :: uy :: hist)
  have h15 : LOStep
      (applyLOArguments (app (app s up) (app B up))
        (v2 :: py :: v1 :: upTail :: uy :: hist))
      (applyLOArguments (app (app up v2) v2Tail)
        (py :: v1 :: upTail :: uy :: hist)) := by
    simpa [v2Tail, applyLOArguments] using
      archiveQueue_lo_step_lift_suffix_one
        (LOStep.root up (app B up) v2) (by simp [spineArgs])
        (py :: v1 :: upTail :: uy :: hist)
  have hchain := loSteps_trans (LOSteps.next h1 (LOSteps.refl _))
    (loSteps_trans (LOSteps.next h2 (LOSteps.refl _))
    (loSteps_trans (LOSteps.next h3 (LOSteps.refl _))
    (loSteps_trans (LOSteps.next h4 (LOSteps.refl _))
    (loSteps_trans (LOSteps.next h5 (LOSteps.refl _))
    (loSteps_trans (LOSteps.next h6 (LOSteps.refl _))
    (loSteps_trans (LOSteps.next h7 (LOSteps.refl _))
    (loSteps_trans (LOSteps.next h8 (LOSteps.refl _))
    (loSteps_trans (LOSteps.next h9 (LOSteps.refl _))
    (loSteps_trans (LOSteps.next h10 (LOSteps.refl _))
    (loSteps_trans (LOSteps.next h11 (LOSteps.refl _))
    (loSteps_trans (LOSteps.next h12 (LOSteps.refl _))
    (loSteps_trans (LOSteps.next h13 (LOSteps.refl _))
    (loSteps_trans (LOSteps.next h14 (LOSteps.refl _))
      (LOSteps.next h15 (LOSteps.refl _)))))))))))))))
  simpa [q, x, a, y, e, r, qCall, g, zeroCell, z, w, v, eNext,
    p, u, v1, uy, up, py, v2, upTail, v2Tail, hist, B, tower,
    applyLOArguments, List.append_assoc] using hchain

theorem archiveQueue_spineHead_applyLOArguments (term : Tpl)
    (suffix : List Tpl) :
    spineHead (applyLOArguments term suffix) = spineHead term := by
  induction suffix generalizing term with
  | nil => rfl
  | cons argument rest ih =>
      simpa [applyLOArguments, spineHead] using ih (app term argument)

theorem archiveQueue_spineArgs_applyLOArguments (term : Tpl)
    (suffix : List Tpl) :
    spineArgs (applyLOArguments term suffix) = spineArgs term ++ suffix := by
  induction suffix generalizing term with
  | nil => simp [applyLOArguments]
  | cons argument rest ih =>
      simpa [applyLOArguments, spineArgs, List.append_assoc] using
        ih (app term argument)

theorem archiveQueue_spine_reconstruct (term : Tpl) :
    applyLOArguments (spineHead term) (spineArgs term) = term := by
  induction term with
  | s => rfl
  | hole _ => rfl
  | app left right ih =>
      simp only [spineHead, spineArgs]
      rw [← applyLOArguments_append]
      simp [applyLOArguments, ih]

theorem archiveQueue_lo_step_lift_suffix {a b : Tpl}
    (hstep : LOStep a b) (hargs : 3 ≤ (spineArgs a).length)
    (suffix : List Tpl) :
    LOStep (applyLOArguments a suffix) (applyLOArguments b suffix) := by
  induction suffix generalizing a b with
  | nil => simpa [applyLOArguments] using hstep
  | cons argument rest ih =>
      have hstep' : LOStep (app a argument) (app b argument) := by
        apply LOStep.left argument
        · exact appended_term_not_root_redex hargs
        · exact hstep
      have hargs' : 3 ≤ (spineArgs (app a argument)).length := by
        simp [spineArgs]
        omega
      simpa [applyLOArguments] using ih hstep' hargs'

/-- Any term with an S-headed application spine of at least three arguments
has its leftmost-outermost contraction at the first three arguments of that
spine, with the remaining suffix carried along. This identifies the local
redex selected inside a saturated control call; it does not locate that call
inside a larger configuration. -/
theorem archiveQueue_s_spine_lo_step (term : Tpl)
    (hhead : spineHead term = s)
    (hargs : 3 ≤ (spineArgs term).length) :
    ∃ x y z suffix,
      term = applyLOArguments (app (app (app s x) y) z) suffix ∧
      LOStep term
        (applyLOArguments (app (app x z) (app y z)) suffix) := by
  have hreconstruct : term = applyLOArguments (spineHead term) (spineArgs term) :=
    archiveQueue_spine_reconstruct term |>.symm
  cases hspine : spineArgs term with
  | nil => simp [hspine] at hargs
  | cons x tail =>
      cases tail with
      | nil => simp [hspine] at hargs
      | cons y tail =>
          cases tail with
          | nil => simp [hspine] at hargs
          | cons z suffix =>
              have hterm :
                  term = applyLOArguments (app (app (app s x) y) z) suffix := by
                calc
                  term = applyLOArguments (spineHead term) (spineArgs term) := hreconstruct
                  _ = applyLOArguments s (x :: y :: z :: suffix) := by
                    rw [hhead, hspine]
                  _ = applyLOArguments (app (app (app s x) y) z) suffix := rfl
              refine ⟨x, y, z, suffix, hterm, ?_⟩
              have hprefix :
                  3 ≤ (spineArgs (app (app (app s x) y) z)).length := by
                simp [spineArgs]
              have hroot : LOStep
                  (applyLOArguments (app (app (app s x) y) z) suffix)
                  (applyLOArguments (app (app x z) (app y z)) suffix) :=
                archiveQueue_lo_step_lift_suffix (LOStep.root x y z) hprefix suffix
              simpa [hterm] using hroot

/-- The explicit form of the S-spine rule: when the incoming argument list
determines the first three spine arguments, the exact next residual is given
without choosing an existential decomposition. -/
theorem archiveQueue_s_spine_lo_step_explicit (term : Tpl)
    (x y z : Tpl) (rest : List Tpl)
    (hhead : spineHead term = s)
    (hargs : spineArgs term = x :: y :: z :: rest) :
    LOStep term
      (applyLOArguments (app (app x z) (app y z)) rest) := by
  have hreconstruct : term = applyLOArguments (spineHead term) (spineArgs term) :=
    archiveQueue_spine_reconstruct term |>.symm
  have hterm :
      term = applyLOArguments (app (app (app s x) y) z) rest := by
    calc
      term = applyLOArguments (spineHead term) (spineArgs term) := hreconstruct
      _ = applyLOArguments s (x :: y :: z :: rest) := by rw [hhead, hargs]
      _ = applyLOArguments (app (app (app s x) y) z) rest := rfl
  have hprefix :
      3 ≤ (spineArgs (app (app (app s x) y) z)).length := by
    simp [spineArgs]
  have hroot := archiveQueue_lo_step_lift_suffix
    (LOStep.root x y z) hprefix rest
  simpa [hterm] using hroot

/-- Exact next-contraction rule for an S-headed control applied to arguments.
The caller supplies the first three resulting spine arguments, so this theorem
exposes the control-dependent transition data directly and requires no choice
of a witness from the generic spine theorem. -/
theorem archiveQueue_s_control_application_exact_lo
    (q : Tpl) (args : List Tpl) (x y z : Tpl) (rest : List Tpl)
    (hhead : spineHead q = s)
    (hargs : spineArgs q ++ args = x :: y :: z :: rest) :
    LOStep (applyLOArguments q args)
      (applyLOArguments (app (app x z) (app y z)) rest) := by
  have hcallHead : spineHead (applyLOArguments q args) = s := by
    rw [archiveQueue_spineHead_applyLOArguments]
    exact hhead
  have hcallArgs :
      spineArgs (applyLOArguments q args) = x :: y :: z :: rest := by
    rw [archiveQueue_spineArgs_applyLOArguments]
    exact hargs
  exact archiveQueue_s_spine_lo_step_explicit
    (applyLOArguments q args) x y z rest hcallHead hcallArgs

/-- With no stored arguments, the first three incoming arguments form the
selected S redex. -/
theorem archiveQueue_s_control_arity_zero_lo
    (x y z : Tpl) (rest : List Tpl) :
    LOStep (applyLOArguments s (x :: y :: z :: rest))
      (applyLOArguments (app (app x z) (app y z)) rest) := by
  exact archiveQueue_s_control_application_exact_lo
    s (x :: y :: z :: rest) x y z rest rfl (by simp [spineArgs])

/-- With one stored argument, that argument and the first two incoming
arguments form the selected S redex. -/
theorem archiveQueue_s_control_arity_one_lo
    (a x y z : Tpl) (rest : List Tpl) :
    LOStep (applyLOArguments (app s a) (x :: y :: z :: rest))
      (applyLOArguments (app (app a y) (app x y)) (z :: rest)) := by
  exact archiveQueue_s_control_application_exact_lo
    (app s a) (x :: y :: z :: rest) a x y (z :: rest) rfl
    (by simp [spineArgs])

/-- With two stored arguments, the first incoming argument completes the
selected S redex. -/
theorem archiveQueue_s_control_arity_two_lo
    (a b x : Tpl) (rest : List Tpl) :
    LOStep (applyLOArguments (app (app s a) b) (x :: rest))
      (applyLOArguments (app (app a x) (app b x)) rest) := by
  exact archiveQueue_s_control_application_exact_lo
    (app (app s a) b) (x :: rest) a b x rest rfl
    (by simp [spineArgs])

#print axioms archiveQueue_s_spine_lo_step_explicit
#print axioms archiveQueue_s_control_application_exact_lo
#print axioms archiveQueue_s_control_arity_zero_lo
#print axioms archiveQueue_s_control_arity_one_lo
#print axioms archiveQueue_s_control_arity_two_lo

/-- If the arbitrary control is S-headed, the next strict-LO contraction
after the 15-step prefix is the first three arguments on the complete left
spine. This connects the quantified endpoint to the generic spine rule; the
chosen arguments still depend on `spineArgs q`. -/
theorem archiveQueue_control_post_handoff_fifteen_next_spine_lo
    (q : Tpl) (suffix : List Tpl) (hhead : spineHead q = s) :
    let x := app B q
    let a := app B x
    let y := app (tower 1) x
    let e := app (app a (app B a)) y
    let r := app (app (tower 0) x) e
    let qCall := app (app q e) r
    let g := app (app a y) e
    let zeroCell := app (app (tower 0) a) y
    let z := app (app (tower 0) x) zeroCell
    let w := app (app q zeroCell) z
    let v := app (app x y) zeroCell
    let eNext := app (app (app s (app B a)) (app x (app B a))) y
    let p := app B a
    let u := app (app x p) y
    let v1 := app (app (tower 0) x) u
    let uy := app (app a y) u
    let qUV1 := app (app q u) v1
    let qpy := app (app q p) y
    let py := app (app a y) qpy
    let v2 := app (app (tower 0) x) qpy
    let qv2 := app (app q qpy) v2
    let hist := [r, qCall, g, z, w, v] ++ suffix
    ∃ rx ry rz tail,
      applyLOArguments (app (app qpy v2) qv2)
        (py :: v1 :: qUV1 :: uy :: hist) =
        applyLOArguments (app (app (app s rx) ry) rz) tail ∧
      LOSteps (applyLOArguments eNext hist)
        (applyLOArguments (app (app rx rz) (app ry rz)) tail) := by
  dsimp only
  let x := app B q
  let a := app B x
  let y := app (tower 1) x
  let e := app (app a (app B a)) y
  let r := app (app (tower 0) x) e
  let qCall := app (app q e) r
  let g := app (app a y) e
  let zeroCell := app (app (tower 0) a) y
  let z := app (app (tower 0) x) zeroCell
  let w := app (app q zeroCell) z
  let v := app (app x y) zeroCell
  let eNext := app (app (app s (app B a)) (app x (app B a))) y
  let p := app B a
  let u := app (app x p) y
  let v1 := app (app (tower 0) x) u
  let uy := app (app a y) u
  let qUV1 := app (app q u) v1
  let qpy := app (app q p) y
  let py := app (app a y) qpy
  let v2 := app (app (tower 0) x) qpy
  let qv2 := app (app q qpy) v2
  let hist := [r, qCall, g, z, w, v] ++ suffix
  let tailArgs := [p, y, v2, qv2, py, v1, qUV1, uy] ++ hist
  have h15 := archiveQueue_control_post_handoff_fifteen_lo q suffix
  have hstate :
      applyLOArguments (app (app qpy v2) qv2)
        (py :: v1 :: qUV1 :: uy :: hist) = applyLOArguments q tailArgs := by
    rfl
  have hstateHead : spineHead (applyLOArguments q tailArgs) = s := by
    rw [archiveQueue_spineHead_applyLOArguments]
    exact hhead
  have hstateArgs : 3 ≤ (spineArgs (applyLOArguments q tailArgs)).length := by
    rw [archiveQueue_spineArgs_applyLOArguments]
    simp [tailArgs, List.length_append]
    omega
  obtain ⟨rx, ry, rz, tail, hdecomp, hstep⟩ :=
    archiveQueue_s_spine_lo_step (applyLOArguments q tailArgs)
      hstateHead hstateArgs
  refine ⟨rx, ry, rz, tail, ?_, ?_⟩
  · exact hstate.trans hdecomp
  · have hselected : LOStep
        (applyLOArguments (app (app qpy v2) qv2)
          (py :: v1 :: qUV1 :: uy :: hist))
        (applyLOArguments (app (app rx rz) (app ry rz)) tail) := by
      simpa [hstate] using hstep
    exact loSteps_trans h15 (LOSteps.next hselected (LOSteps.refl _))

#print axioms archiveQueue_control_post_handoff_fifteen_next_spine_lo

/-- Composes the arbitrary-control 15-step prefix with the exact next S-spine
contraction whenever the combined stored and incoming arguments are supplied
as an explicit three-argument split. This is the exact endpoint transition
schema; the arity lemmas above instantiate its local redex rule. -/
theorem archiveQueue_control_post_handoff_fifteen_exact_next_lo
    (q : Tpl) (suffix : List Tpl) (xArg yArg zArg : Tpl)
    (rest : List Tpl) (hhead : spineHead q = s) :
    let x := app B q
    let a := app B x
    let y := app (tower 1) x
    let e := app (app a (app B a)) y
    let r := app (app (tower 0) x) e
    let qCall := app (app q e) r
    let g := app (app a y) e
    let zeroCell := app (app (tower 0) a) y
    let z := app (app (tower 0) x) zeroCell
    let w := app (app q zeroCell) z
    let v := app (app x y) zeroCell
    let eNext := app (app (app s (app B a)) (app x (app B a))) y
    let p := app B a
    let u := app (app x p) y
    let v1 := app (app (tower 0) x) u
    let uy := app (app a y) u
    let qUV1 := app (app q u) v1
    let qpy := app (app q p) y
    let py := app (app a y) qpy
    let v2 := app (app (tower 0) x) qpy
    let qv2 := app (app q qpy) v2
    let hist := [r, qCall, g, z, w, v] ++ suffix
    let tailArgs := [p, y, v2, qv2, py, v1, qUV1, uy] ++ hist
    spineArgs q ++ tailArgs = xArg :: yArg :: zArg :: rest →
    LOSteps (applyLOArguments eNext hist)
      (applyLOArguments (app (app xArg zArg) (app yArg zArg)) rest) := by
  dsimp only
  intro hargs
  let x := app B q
  let a := app B x
  let y := app (tower 1) x
  let e := app (app a (app B a)) y
  let r := app (app (tower 0) x) e
  let qCall := app (app q e) r
  let g := app (app a y) e
  let zeroCell := app (app (tower 0) a) y
  let z := app (app (tower 0) x) zeroCell
  let w := app (app q zeroCell) z
  let v := app (app x y) zeroCell
  let eNext := app (app (app s (app B a)) (app x (app B a))) y
  let p := app B a
  let u := app (app x p) y
  let v1 := app (app (tower 0) x) u
  let uy := app (app a y) u
  let qUV1 := app (app q u) v1
  let qpy := app (app q p) y
  let py := app (app a y) qpy
  let v2 := app (app (tower 0) x) qpy
  let qv2 := app (app q qpy) v2
  let hist := [r, qCall, g, z, w, v] ++ suffix
  let tailArgs := [p, y, v2, qv2, py, v1, qUV1, uy] ++ hist
  have h15 := archiveQueue_control_post_handoff_fifteen_lo q suffix
  have hselected := archiveQueue_s_control_application_exact_lo
    q tailArgs xArg yArg zArg rest hhead hargs
  have hstate :
      applyLOArguments (app (app qpy v2) qv2)
        (py :: v1 :: qUV1 :: uy :: hist) = applyLOArguments q tailArgs := rfl
  have hselected' : LOStep
      (applyLOArguments (app (app qpy v2) qv2)
        (py :: v1 :: qUV1 :: uy :: hist))
      (applyLOArguments (app (app xArg zArg) (app yArg zArg)) rest) := by
    simpa [hstate] using hselected
  exact loSteps_trans h15 (LOSteps.next hselected' (LOSteps.refl _))

#print axioms archiveQueue_control_post_handoff_fifteen_exact_next_lo

/-- Exact specialization of the B06 endpoint for the bare control `S`. The
first three incoming arguments are `p`, `y`, and `v2`; the remaining
generated history and caller suffix stay applied to the contractum. -/
theorem archiveQueue_bare_S_control_post_handoff_sixteen_lo
    (suffix : List Tpl) :
    let x := app B s
    let a := app B x
    let y := app (tower 1) x
    let e := app (app a (app B a)) y
    let r := app (app (tower 0) x) e
    let qCall := app (app s e) r
    let g := app (app a y) e
    let zeroCell := app (app (tower 0) a) y
    let z := app (app (tower 0) x) zeroCell
    let w := app (app s zeroCell) z
    let v := app (app x y) zeroCell
    let eNext := app (app (app s (app B a)) (app x (app B a))) y
    let p := app B a
    let u := app (app x p) y
    let v1 := app (app (tower 0) x) u
    let uy := app (app a y) u
    let qUV1 := app (app s u) v1
    let qpy := app (app s p) y
    let py := app (app a y) qpy
    let v2 := app (app (tower 0) x) qpy
    let qv2 := app (app s qpy) v2
    let hist := [r, qCall, g, z, w, v] ++ suffix
    LOSteps (applyLOArguments eNext hist)
      (applyLOArguments (app (app p v2) (app y v2))
        (qv2 :: py :: v1 :: qUV1 :: uy :: hist)) := by
  dsimp only
  let x := app B s
  let a := app B x
  let y := app (tower 1) x
  let e := app (app a (app B a)) y
  let r := app (app (tower 0) x) e
  let qCall := app (app s e) r
  let g := app (app a y) e
  let zeroCell := app (app (tower 0) a) y
  let z := app (app (tower 0) x) zeroCell
  let w := app (app s zeroCell) z
  let v := app (app x y) zeroCell
  let eNext := app (app (app s (app B a)) (app x (app B a))) y
  let p := app B a
  let u := app (app x p) y
  let v1 := app (app (tower 0) x) u
  let uy := app (app a y) u
  let qUV1 := app (app s u) v1
  let qpy := app (app s p) y
  let py := app (app a y) qpy
  let v2 := app (app (tower 0) x) qpy
  let qv2 := app (app s qpy) v2
  let hist := [r, qCall, g, z, w, v] ++ suffix
  let tailArgs := [p, y, v2, qv2, py, v1, qUV1, uy] ++ hist
  have hargs : spineArgs s ++ tailArgs =
      p :: y :: v2 :: qv2 :: py :: v1 :: qUV1 :: uy :: hist := by
    simp [tailArgs, spineArgs]
  exact archiveQueue_control_post_handoff_fifteen_exact_next_lo
    s suffix p y v2 (qv2 :: py :: v1 :: qUV1 :: uy :: hist) rfl hargs

#print axioms archiveQueue_bare_S_control_post_handoff_sixteen_lo

/-- Exact endpoint specialization for a control `S c` with one stored
argument. The stored `c` and first two generated arguments form the redex. -/
theorem archiveQueue_one_argument_S_control_post_handoff_sixteen_lo
    (c : Tpl) (suffix : List Tpl) :
    let q := app s c
    let x := app B q
    let a := app B x
    let y := app (tower 1) x
    let e := app (app a (app B a)) y
    let r := app (app (tower 0) x) e
    let qCall := app (app q e) r
    let g := app (app a y) e
    let zeroCell := app (app (tower 0) a) y
    let z := app (app (tower 0) x) zeroCell
    let w := app (app q zeroCell) z
    let v := app (app x y) zeroCell
    let eNext := app (app (app s (app B a)) (app x (app B a))) y
    let p := app B a
    let u := app (app x p) y
    let v1 := app (app (tower 0) x) u
    let uy := app (app a y) u
    let qUV1 := app (app q u) v1
    let qpy := app (app q p) y
    let py := app (app a y) qpy
    let v2 := app (app (tower 0) x) qpy
    let qv2 := app (app q qpy) v2
    let hist := [r, qCall, g, z, w, v] ++ suffix
    LOSteps (applyLOArguments eNext hist)
      (applyLOArguments (app (app c y) (app p y))
        (v2 :: qv2 :: py :: v1 :: qUV1 :: uy :: hist)) := by
  dsimp only
  let q := app s c
  let x := app B q
  let a := app B x
  let y := app (tower 1) x
  let e := app (app a (app B a)) y
  let r := app (app (tower 0) x) e
  let qCall := app (app q e) r
  let g := app (app a y) e
  let zeroCell := app (app (tower 0) a) y
  let z := app (app (tower 0) x) zeroCell
  let w := app (app q zeroCell) z
  let v := app (app x y) zeroCell
  let eNext := app (app (app s (app B a)) (app x (app B a))) y
  let p := app B a
  let u := app (app x p) y
  let v1 := app (app (tower 0) x) u
  let uy := app (app a y) u
  let qUV1 := app (app q u) v1
  let qpy := app (app q p) y
  let py := app (app a y) qpy
  let v2 := app (app (tower 0) x) qpy
  let qv2 := app (app q qpy) v2
  let hist := [r, qCall, g, z, w, v] ++ suffix
  let tailArgs := [p, y, v2, qv2, py, v1, qUV1, uy] ++ hist
  have hargs : spineArgs q ++ tailArgs =
      c :: p :: y :: v2 :: qv2 :: py :: v1 :: qUV1 :: uy :: hist := by
    simp [q, tailArgs, spineArgs]
  exact archiveQueue_control_post_handoff_fifteen_exact_next_lo
    q suffix c p y
    (v2 :: qv2 :: py :: v1 :: qUV1 :: uy :: hist) (by simp [q, spineHead]) hargs

#print axioms archiveQueue_one_argument_S_control_post_handoff_sixteen_lo

/-- Exact endpoint specialization for a control `S c d` with two stored
arguments. Both stored values and the first generated argument form the
redex. -/
theorem archiveQueue_two_argument_S_control_post_handoff_sixteen_lo
    (c d : Tpl) (suffix : List Tpl) :
    let q := app (app s c) d
    let x := app B q
    let a := app B x
    let y := app (tower 1) x
    let e := app (app a (app B a)) y
    let r := app (app (tower 0) x) e
    let qCall := app (app q e) r
    let g := app (app a y) e
    let zeroCell := app (app (tower 0) a) y
    let z := app (app (tower 0) x) zeroCell
    let w := app (app q zeroCell) z
    let v := app (app x y) zeroCell
    let eNext := app (app (app s (app B a)) (app x (app B a))) y
    let p := app B a
    let u := app (app x p) y
    let v1 := app (app (tower 0) x) u
    let uy := app (app a y) u
    let qUV1 := app (app q u) v1
    let qpy := app (app q p) y
    let py := app (app a y) qpy
    let v2 := app (app (tower 0) x) qpy
    let qv2 := app (app q qpy) v2
    let hist := [r, qCall, g, z, w, v] ++ suffix
    LOSteps (applyLOArguments eNext hist)
      (applyLOArguments (app (app c p) (app d p))
        (y :: v2 :: qv2 :: py :: v1 :: qUV1 :: uy :: hist)) := by
  dsimp only
  let q := app (app s c) d
  let x := app B q
  let a := app B x
  let y := app (tower 1) x
  let e := app (app a (app B a)) y
  let r := app (app (tower 0) x) e
  let qCall := app (app q e) r
  let g := app (app a y) e
  let zeroCell := app (app (tower 0) a) y
  let z := app (app (tower 0) x) zeroCell
  let w := app (app q zeroCell) z
  let v := app (app x y) zeroCell
  let eNext := app (app (app s (app B a)) (app x (app B a))) y
  let p := app B a
  let u := app (app x p) y
  let v1 := app (app (tower 0) x) u
  let uy := app (app a y) u
  let qUV1 := app (app q u) v1
  let qpy := app (app q p) y
  let py := app (app a y) qpy
  let v2 := app (app (tower 0) x) qpy
  let qv2 := app (app q qpy) v2
  let hist := [r, qCall, g, z, w, v] ++ suffix
  let tailArgs := [p, y, v2, qv2, py, v1, qUV1, uy] ++ hist
  have hargs : spineArgs q ++ tailArgs =
      c :: d :: p :: y :: v2 :: qv2 :: py :: v1 :: qUV1 :: uy :: hist := by
    simp [q, tailArgs, spineArgs]
  exact archiveQueue_control_post_handoff_fifteen_exact_next_lo
    q suffix c d p
    (y :: v2 :: qv2 :: py :: v1 :: qUV1 :: uy :: hist) (by simp [q, spineHead]) hargs

#print axioms archiveQueue_two_argument_S_control_post_handoff_sixteen_lo

/-- The zero-cell dispatcher with control `S c d` reaches the exact
two-argument-control residual after 32 strict-LO contractions: fifteen to the
handoff, its explicit next step, then the sixteen-step arbitrary-queue prefix.
This theorem makes the empirical return-search start state explicit. -/
theorem archiveQueue_zero_cell_two_argument_control_endpoint_32_lo
    (c d : Tpl) (suffix : List Tpl) :
    let q := app (app s c) d
    let x := app B q
    let a := app B x
    let y := app (tower 1) x
    let e := app (app a (app B a)) y
    let r := app (app (tower 0) x) e
    let qCall := app (app q e) r
    let g := app (app a y) e
    let zeroCell := app (app (tower 0) a) y
    let z := app (app (tower 0) x) zeroCell
    let w := app (app q zeroCell) z
    let v := app (app x y) zeroCell
    let eNext := app (app (app s (app B a)) (app x (app B a))) y
    let p := app B a
    let u := app (app x p) y
    let v1 := app (app (tower 0) x) u
    let uy := app (app a y) u
    let qUV1 := app (app q u) v1
    let qpy := app (app q p) y
    let py := app (app a y) qpy
    let v2 := app (app (tower 0) x) qpy
    let qv2 := app (app q qpy) v2
    let hist := [r, qCall, g, z, w, v] ++ suffix
    LOSteps
      (applyLOArguments (app (app (app s s) x) y)
        (zeroCell :: suffix))
      (applyLOArguments (app (app c p) (app d p))
        (y :: v2 :: qv2 :: py :: v1 :: qUV1 :: uy :: hist)) := by
  dsimp only
  let q := app (app s c) d
  let x := app B q
  let a := app B x
  let y := app (tower 1) x
  let e := app (app a (app B a)) y
  let r := app (app (tower 0) x) e
  let qCall := app (app q e) r
  let g := app (app a y) e
  let zeroCell := app (app (tower 0) a) y
  let z := app (app (tower 0) x) zeroCell
  let w := app (app q zeroCell) z
  let v := app (app x y) zeroCell
  let eNext := app (app (app s (app B a)) (app x (app B a))) y
  let p := app B a
  let u := app (app x p) y
  let v1 := app (app (tower 0) x) u
  let uy := app (app a y) u
  let qUV1 := app (app q u) v1
  let qpy := app (app q p) y
  let py := app (app a y) qpy
  let v2 := app (app (tower 0) x) qpy
  let qv2 := app (app q qpy) v2
  let hist := [r, qCall, g, z, w, v] ++ suffix
  have hhandoff := archiveQueue_zero_cell_control_handoff_lo q suffix
  have hnext := archiveQueue_zero_cell_control_handoff_next_lo q suffix
  have hprefix := archiveQueue_two_argument_S_control_post_handoff_sixteen_lo
    c d suffix
  simpa [q, x, a, y, e, r, qCall, g, zeroCell, z, w, v, eNext,
    p, u, v1, uy, qUV1, qpy, py, v2, qv2, hist, B, tower,
    applyLOArguments, List.append_assoc] using
      loSteps_trans hhandoff (loSteps_trans hnext hprefix)

#print axioms archiveQueue_zero_cell_two_argument_control_endpoint_32_lo
/-- Applying two arguments to any S-headed control with at least one stored
spine argument exposes an S redex somewhere along that control's left spine.
The location is determined by the control's spine length; whether this local
redex is globally selected depends on the enclosing configuration. -/
theorem archiveQueue_control_call_s_spine_step (q e r : Tpl)
    (hhead : spineHead q = s)
    (hargs : 1 ≤ (spineArgs q).length) :
    ∃ x y z suffix,
      applyLOArguments q [e, r] =
        applyLOArguments (app (app (app s x) y) z) suffix ∧
      LOStep (applyLOArguments q [e, r])
        (applyLOArguments (app (app x z) (app y z)) suffix) := by
  have hcallHead : spineHead (applyLOArguments q [e, r]) = s := by
    rw [archiveQueue_spineHead_applyLOArguments]
    exact hhead
  have hcallArgs :
      (spineArgs (applyLOArguments q [e, r])).length =
        (spineArgs q).length + 2 := by
    rw [archiveQueue_spineArgs_applyLOArguments]
    simp
  have hcallEnough : 3 ≤ (spineArgs (applyLOArguments q [e, r])).length := by
    rw [hcallArgs]
    omega
  exact archiveQueue_s_spine_lo_step
    (applyLOArguments q [e, r]) hcallHead hcallEnough

/-- Once a control call is reached, the bounded address probe's first split
has a local arity explanation: `B = S S` supplies the third argument needed
for a root contraction, while bare `S` with two arguments does not. This is
only a local redex-capacity statement; it does not prove the preceding
post-handoff route selects this call. -/
theorem archiveQueue_B_control_call_root_lo (e r : Tpl) :
    LOStep (applyLOArguments B [e, r])
      (app (app s r) (app e r)) := by
  simpa [applyLOArguments, B] using LOStep.root s e r

theorem archiveQueue_S_control_call_spine_arity (e r : Tpl) :
    (spineArgs (applyLOArguments s [e, r])).length = 2 := by
  simp [applyLOArguments, spineArgs]

theorem archiveQueue_S_control_call_not_root_redex (e r : Tpl) :
    ¬ ∃ x y z,
      applyLOArguments s [e, r] = app (app (app s x) y) z := by
  rintro ⟨x, y, z, h⟩
  have hlen := congrArg (fun t => (spineArgs t).length) h
  simp [applyLOArguments, spineArgs] at hlen

/-- A relayed zero frame does not yet close the two-frame grammar. At a
positive active level, its next selected dispatch opens the archived frame,
then reaches the zero-iterator residual on a larger tower payload. The
decrement predecessor and arbitrary suffix remain available. -/
theorem archiveActive_positive_frame_second_dispatch_lo (level : Nat)
    (suffix : List Tpl) :
    let frame := archiveFrame 0
    let payload := app (tower (level + 2)) frame
    let predecessor := app (app (tower level) frame) payload
    let zeroSeed := app (tower 1) payload
    let zeroTail := towerZeroIteratorTail payload zeroSeed
    let event := app (app payload zeroSeed) zeroTail
    LOSteps
      (applyLOArguments (archiveActive (level + 1) frame) suffix)
      (applyLOArguments (app (app zeroSeed zeroTail) event)
        (predecessor :: suffix)) := by
  dsimp only
  let frame := archiveFrame 0
  let payload := app (tower (level + 2)) frame
  let predecessor := app (app (tower level) frame) payload
  let zeroSeed := app (tower 1) payload
  let zeroTail := towerZeroIteratorTail payload zeroSeed
  let event := app (app payload zeroSeed) zeroTail
  have houter := archiveActive_positive_iterator_suffix_lo level frame suffix
  have hactivate := archiveFrame_activate_suffix_lo 0 payload predecessor suffix
  have hzero := archiveActive_zero_iterator_suffix_lo payload
    (predecessor :: suffix)
  have hactivate' :
      LOSteps
        (applyLOArguments
          (app (app frame payload) predecessor) suffix)
        (applyLOArguments (archiveActive 0 payload) (predecessor :: suffix)) := by
    simpa [frame, payload, predecessor, archiveActive, applyLOArguments,
      List.cons_append, List.append_assoc] using hactivate
  have hzero' :
      LOSteps
        (applyLOArguments (archiveActive 0 payload) (predecessor :: suffix))
        (applyLOArguments (app (app zeroSeed zeroTail) event)
          (predecessor :: suffix)) := by
    simpa [payload, zeroSeed, zeroTail, event] using hzero
  simpa [frame, payload, predecessor, archiveActive, applyLOArguments,
    List.cons_append, List.append_assoc] using
    loSteps_trans houter (loSteps_trans hactivate' hzero')

/-- The second-dispatch endpoint has five arguments on its left spine, so it
cannot be decoded as any two-argument archived frame. This blocks immediate
re-entry of the same frame grammar, not arbitrary encodings. -/
theorem archiveActive_positive_frame_second_dispatch_not_frame
    (level frameLevel : Nat) :
    let frame := archiveFrame 0
    let payload := app (tower (level + 2)) frame
    let zeroSeed := app (tower 1) payload
    let zeroTail := towerZeroIteratorTail payload zeroSeed
    let event := app (app payload zeroSeed) zeroTail
    app (app zeroSeed zeroTail) event ≠ archiveFrame frameLevel := by
  dsimp only
  intro h
  have hlen := congrArg (fun term => (spineArgs term).length) h
  simp [spineArgs, archiveFrame, tower, B] at hlen

theorem archiveActive_positive_frame_second_dispatch_spine_arity
    (level : Nat) :
    let frame := archiveFrame 0
    let payload := app (tower (level + 2)) frame
    let zeroSeed := app (tower 1) payload
    let zeroTail := towerZeroIteratorTail payload zeroSeed
    let event := app (app payload zeroSeed) zeroTail
    (spineArgs (app (app zeroSeed zeroTail) event)).length = 5 := by
  simp [spineArgs, tower, B]

/-- The five-spine endpoint itself has a selected ten-step shift. Its
zero-iterator tail becomes the next endpoint payload; the two iterator
predecessors and the prior event accumulate in an explicit suffix. -/
theorem archiveActive_positive_frame_endpoint_shift_lo (level : Nat)
    (suffix : List Tpl) :
    let frame := archiveFrame 0
    let payload := app (tower (level + 2)) frame
    let seed := app (tower 1) payload
    let tail := towerZeroIteratorTail payload seed
    let event := app (app payload seed) tail
    let intermediate := app (app (tower 0) payload) tail
    let nextPredecessor := app (app (tower (level + 1)) frame) tail
    let nextSeed := app (tower 1) tail
    let nextTail := towerZeroIteratorTail tail nextSeed
    let nextEvent := app (app tail nextSeed) nextTail
    LOSteps
      (applyLOArguments (app (app seed tail) event) suffix)
      (applyLOArguments (app (app nextSeed nextTail) nextEvent)
        (nextPredecessor :: intermediate :: event :: suffix)) := by
  dsimp only
  let frame := archiveFrame 0
  let payload := app (tower (level + 2)) frame
  let seed := app (tower 1) payload
  let tail := towerZeroIteratorTail payload seed
  let event := app (app payload seed) tail
  let intermediate := app (app (tower 0) payload) tail
  let nextPredecessor := app (app (tower (level + 1)) frame) tail
  let nextSeed := app (tower 1) tail
  let nextTail := towerZeroIteratorTail tail nextSeed
  let nextEvent := app (app tail nextSeed) nextTail
  have houter := archiveTower_positive_iterator_suffix_lo 0 payload tail
    (event :: suffix)
  have hpayload := archiveTower_positive_iterator_suffix_lo (level + 1)
    frame tail (intermediate :: event :: suffix)
  have hactivate := archiveFrame_activate_suffix_lo 0 tail nextPredecessor
    (intermediate :: event :: suffix)
  have hzero := archiveActive_zero_iterator_suffix_lo tail
    (nextPredecessor :: intermediate :: event :: suffix)
  have houter' :
      LOSteps
        (applyLOArguments (app (app seed tail) event) suffix)
        (applyLOArguments (app (app payload tail) intermediate)
          (event :: suffix)) := by
    simpa [seed, intermediate, archiveActive, applyLOArguments,
      List.cons_append, List.append_assoc, tower, B] using houter
  have hpayload' :
      LOSteps
        (applyLOArguments (app (app payload tail) intermediate)
          (event :: suffix))
        (applyLOArguments
          (app (app frame tail) nextPredecessor)
          (intermediate :: event :: suffix)) := by
    simpa [payload, nextPredecessor, applyLOArguments, List.cons_append,
      List.append_assoc] using hpayload
  have hactivate' :
      LOSteps
        (applyLOArguments
          (app (app frame tail) nextPredecessor)
          (intermediate :: event :: suffix))
        (applyLOArguments (archiveActive 0 tail)
          (nextPredecessor :: intermediate :: event :: suffix)) := by
    simpa [frame, archiveActive, applyLOArguments, List.cons_append,
      List.append_assoc] using hactivate
  have hzero' :
      LOSteps
        (applyLOArguments (archiveActive 0 tail)
          (nextPredecessor :: intermediate :: event :: suffix))
        (applyLOArguments (app (app nextSeed nextTail) nextEvent)
          (nextPredecessor :: intermediate :: event :: suffix)) := by
    simpa [tail, nextSeed, nextTail, nextEvent, applyLOArguments] using hzero
  simpa [frame, payload, seed, tail, event, intermediate,
    nextPredecessor, nextSeed, nextTail, nextEvent, applyLOArguments,
    List.cons_append, List.append_assoc] using
    loSteps_trans houter' (loSteps_trans hpayload'
      (loSteps_trans hactivate' hzero'))

/-- If a zero-endpoint payload is a positive archived-frame tower with two
stored arguments, its next ten-step shift exposes the first stored argument
as the new endpoint payload. The second argument and generated history are
retained in order. -/
theorem archiveActive_positive_frame_nested_endpoint_shift_lo (level : Nat)
    (firstArg secondArg : Tpl) (suffix : List Tpl) :
    let frame := archiveFrame 0
    let payload := app (app (app (tower (level + 2)) frame) firstArg) secondArg
    let seed := app (tower 1) payload
    let tail := towerZeroIteratorTail payload seed
    let event := app (app payload seed) tail
    let intermediate := app (app (tower 0) payload) tail
    let predecessor := app (app (tower (level + 1)) frame) firstArg
    let nextSeed := app (tower 1) firstArg
    let nextTail := towerZeroIteratorTail firstArg nextSeed
    let nextEvent := app (app firstArg nextSeed) nextTail
    LOSteps
      (applyLOArguments (app (app seed tail) event) suffix)
      (applyLOArguments (app (app nextSeed nextTail) nextEvent)
        (predecessor :: secondArg :: tail :: intermediate :: event :: suffix)) := by
  dsimp only
  let frame := archiveFrame 0
  let payload := app (app (app (tower (level + 2)) frame) firstArg) secondArg
  let seed := app (tower 1) payload
  let tail := towerZeroIteratorTail payload seed
  let event := app (app payload seed) tail
  let intermediate := app (app (tower 0) payload) tail
  let predecessor := app (app (tower (level + 1)) frame) firstArg
  let nextSeed := app (tower 1) firstArg
  let nextTail := towerZeroIteratorTail firstArg nextSeed
  let nextEvent := app (app firstArg nextSeed) nextTail
  have houter := archiveTower_positive_iterator_suffix_lo 0 payload tail
    (event :: suffix)
  have hpayload := archiveTower_positive_iterator_suffix_lo (level + 1)
    frame firstArg (secondArg :: tail :: intermediate :: event :: suffix)
  have hactivate := archiveFrame_activate_suffix_lo 0 firstArg predecessor
    (secondArg :: tail :: intermediate :: event :: suffix)
  have hzero := archiveActive_zero_iterator_suffix_lo firstArg
    (predecessor :: secondArg :: tail :: intermediate :: event :: suffix)
  have houter' :
      LOSteps
        (applyLOArguments (app (app seed tail) event) suffix)
        (applyLOArguments (app (app payload tail) intermediate)
          (event :: suffix)) := by
    simpa [seed, intermediate, applyLOArguments, List.cons_append,
      List.append_assoc] using houter
  have hpayload' :
      LOSteps
        (applyLOArguments (app (app payload tail) intermediate)
          (event :: suffix))
        (applyLOArguments (app (app frame firstArg) predecessor)
          (secondArg :: tail :: intermediate :: event :: suffix)) := by
    simpa [payload, predecessor, applyLOArguments, List.cons_append,
      List.append_assoc] using hpayload
  have hactivate' :
      LOSteps
        (applyLOArguments (app (app frame firstArg) predecessor)
          (secondArg :: tail :: intermediate :: event :: suffix))
        (applyLOArguments (archiveActive 0 firstArg)
          (predecessor :: secondArg :: tail :: intermediate :: event :: suffix)) := by
    simpa [frame, archiveActive, applyLOArguments, List.cons_append,
      List.append_assoc] using hactivate
  have hzero' :
      LOSteps
        (applyLOArguments (archiveActive 0 firstArg)
          (predecessor :: secondArg :: tail :: intermediate :: event :: suffix))
        (applyLOArguments (app (app nextSeed nextTail) nextEvent)
          (predecessor :: secondArg :: tail :: intermediate :: event :: suffix)) := by
    simpa [nextSeed, nextTail, nextEvent, applyLOArguments] using hzero
  simpa [frame, payload, seed, tail, event, intermediate, predecessor,
    nextSeed, nextTail, nextEvent, archiveActive, applyLOArguments,
    List.cons_append, List.append_assoc] using
    loSteps_trans houter' (loSteps_trans hpayload'
      (loSteps_trans hactivate' hzero'))

/-- Two ten-step shifts expose the B-predecessor of the original payload.
All intermediate endpoint data are retained in order before the caller's
suffix. -/
theorem archiveActive_positive_frame_two_endpoint_shifts_lo (level : Nat)
    (suffix : List Tpl) :
    let frame := archiveFrame 0
    let payload := app (tower (level + 2)) frame
    let seed := app (tower 1) payload
    let tail := towerZeroIteratorTail payload seed
    let event := app (app payload seed) tail
    let intermediate := app (app (tower 0) payload) tail
    let predecessor := app (app (tower (level + 1)) frame) tail
    let firstArg := app B payload
    let nestedSeed := app (tower 1) tail
    let nestedTail := towerZeroIteratorTail tail nestedSeed
    let nestedEvent := app (app tail nestedSeed) nestedTail
    let nextSeed := app (tower 1) firstArg
    let nextTail := towerZeroIteratorTail firstArg nextSeed
    let nextEvent := app (app firstArg nextSeed) nextTail
    let nextPredecessor := app (app (tower (level + 1)) frame) firstArg
    LOSteps
      (applyLOArguments (app (app seed tail) event) suffix)
      (applyLOArguments (app (app nextSeed nextTail) nextEvent)
        (nextPredecessor :: seed :: nestedTail ::
          (app (app (tower 0) tail) nestedTail) :: nestedEvent ::
          predecessor :: intermediate :: event :: suffix)) := by
  dsimp only
  let frame := archiveFrame 0
  let payload := app (tower (level + 2)) frame
  let seed := app (tower 1) payload
  let tail := towerZeroIteratorTail payload seed
  let event := app (app payload seed) tail
  let intermediate := app (app (tower 0) payload) tail
  let predecessor := app (app (tower (level + 1)) frame) tail
  let firstArg := app B payload
  let nestedSeed := app (tower 1) tail
  let nestedTail := towerZeroIteratorTail tail nestedSeed
  let nestedEvent := app (app tail nestedSeed) nestedTail
  let nextSeed := app (tower 1) firstArg
  let nextTail := towerZeroIteratorTail firstArg nextSeed
  let nextEvent := app (app firstArg nextSeed) nextTail
  let nextPredecessor := app (app (tower (level + 1)) frame) firstArg
  have hfirst := archiveActive_positive_frame_endpoint_shift_lo level suffix
  have hsecond := archiveActive_positive_frame_nested_endpoint_shift_lo
    level firstArg seed (predecessor :: intermediate :: event :: suffix)
  simpa [frame, payload, seed, tail, event, intermediate, predecessor,
    firstArg, nestedSeed, nestedTail, nestedEvent, nextSeed, nextTail,
    nextEvent, nextPredecessor, archiveActive, towerZeroIteratorTail, B,
    applyLOArguments, List.cons_append, List.append_assoc] using
    loSteps_trans hfirst hsecond

/-- Once the endpoint payload is `B payload`, four strict-LO contractions
consume its two S layers. The original payload remains duplicated in the
third argument, with every retained suffix untouched. -/
theorem archiveActive_zero_endpoint_BP_four_lo (payload : Tpl)
    (suffix : List Tpl) :
    let q := app B payload
    let seed := app (tower 1) q
    let tail := towerZeroIteratorTail q seed
    let event := app (app q seed) tail
    let middle := app (app (tower 0) q) tail
    let copiedMiddle := app (app payload tail) middle
    LOSteps
      (applyLOArguments (app (app seed tail) event) suffix)
      (applyLOArguments
        (app (app (app tail middle) copiedMiddle) event) suffix) := by
  dsimp only
  let q := app B payload
  let seed := app (tower 1) q
  let tail := towerZeroIteratorTail q seed
  let event := app (app q seed) tail
  let middle := app (app (tower 0) q) tail
  let copiedMiddle := app (app payload tail) middle
  have hiterate := archiveTower_positive_iterator_suffix_lo 0 q tail
    (event :: suffix)
  have hfirst := s_continuation_push_suffix_lo s payload tail
    (middle :: event :: suffix)
  have hsecond := s_continuation_push_suffix_lo tail (app payload tail)
    middle (event :: suffix)
  have hiterate' :
      LOSteps
        (applyLOArguments (app (app seed tail) event) suffix)
        (applyLOArguments (app (app q tail) middle) (event :: suffix)) := by
    simpa [q, seed, event, middle, tower, B, applyLOArguments,
      List.cons_append, List.append_assoc] using hiterate
  have hfirst' :
      LOSteps
        (applyLOArguments (app (app q tail) middle) (event :: suffix))
        (applyLOArguments
          (app (app s tail) (app payload tail)) (middle :: event :: suffix)) := by
    simpa [q, B, applyLOArguments, List.cons_append, List.append_assoc] using hfirst
  have hsecond' :
      LOSteps
        (applyLOArguments
          (app (app s tail) (app payload tail))
          (middle :: event :: suffix))
        (applyLOArguments
          (app (app tail middle) (app (app payload tail) middle))
          (event :: suffix)) := by
    simpa [applyLOArguments, List.cons_append, List.append_assoc] using hsecond
  simpa [q, seed, tail, event, middle, copiedMiddle, applyLOArguments,
    List.cons_append, List.append_assoc] using
      loSteps_trans hiterate' (loSteps_trans hfirst' hsecond')

/-- The first strict-LO contraction after the four-step zero `B payload`
endpoint reduces the leftmost saturated prefix `S S payload (B q)` inside
the retained iterator tail. The seed, all history fields, event, and any
caller suffix remain to its right. -/
theorem archiveActive_zero_endpoint_BP_first_step_lo (payload : Tpl)
    (suffix : List Tpl) :
    let q := app B payload
    let seed := app (tower 1) q
    let tail := towerZeroIteratorTail q seed
    let middle := app (app (tower 0) q) tail
    let copiedMiddle := app (app payload tail) middle
    let event := app (app q seed) tail
    let firstTail :=
      app (app (app s (app B q)) (app payload (app B q))) seed
    LOStep
      (applyLOArguments (app (app (app tail middle) copiedMiddle) event)
        suffix)
      (applyLOArguments (app (app (app firstTail middle) copiedMiddle)
        event) suffix) := by
  dsimp only
  let q := app B payload
  let seed := app (tower 1) q
  let tail := towerZeroIteratorTail q seed
  let middle := app (app (tower 0) q) tail
  let copiedMiddle := app (app payload tail) middle
  let event := app (app q seed) tail
  let firstTail :=
    app (app (app s (app B q)) (app payload (app B q))) seed
  have hroot :
      LOStep (app q (app B q))
        (app (app s (app B q)) (app payload (app B q))) := by
    change LOStep (app (app (app s s) payload) (app B q)) _
    exact LOStep.root s payload (app B q)
  have hargs : 3 ≤ (spineArgs (app q (app B q))).length := by
    simp [q, B, spineArgs]
  have hlift := loStep_lift_over_argument_suffix hroot hargs
    (seed :: middle :: copiedMiddle :: event :: suffix)
  simpa [q, seed, tail, middle, copiedMiddle, event, firstTail,
    towerZeroIteratorTail, applyLOArguments, List.cons_append,
    List.append_assoc] using hlift

/-- The following strict-LO step contracts the newly exposed `S` redex in
`firstTail`; its result is `((B q) seed) ((payload (B q)) seed)`. -/
theorem archiveActive_zero_endpoint_BP_second_step_lo (payload : Tpl)
    (suffix : List Tpl) :
    let q := app B payload
    let seed := app (tower 1) q
    let tail := towerZeroIteratorTail q seed
    let middle := app (app (tower 0) q) tail
    let copiedMiddle := app (app payload tail) middle
    let event := app (app q seed) tail
    let firstTail :=
      app (app (app s (app B q)) (app payload (app B q))) seed
    let secondTail :=
      app (app (app B q) seed) (app (app payload (app B q)) seed)
    LOStep
      (applyLOArguments (app (app (app firstTail middle) copiedMiddle)
        event) suffix)
      (applyLOArguments (app (app (app secondTail middle) copiedMiddle)
        event) suffix) := by
  dsimp only
  let q := app B payload
  let seed := app (tower 1) q
  let tail := towerZeroIteratorTail q seed
  let middle := app (app (tower 0) q) tail
  let copiedMiddle := app (app payload tail) middle
  let event := app (app q seed) tail
  let firstTail :=
    app (app (app s (app B q)) (app payload (app B q))) seed
  let secondTail :=
    app (app (app B q) seed) (app (app payload (app B q)) seed)
  have hroot : LOStep firstTail secondTail := by
    dsimp [firstTail, secondTail]
    exact LOStep.root (app B q) (app payload (app B q)) seed
  have hargs : 3 ≤ (spineArgs firstTail).length := by
    simp [firstTail, spineArgs]
  have hlift := loStep_lift_over_argument_suffix hroot hargs
    (middle :: copiedMiddle :: event :: suffix)
  simpa [q, seed, tail, middle, copiedMiddle, event, firstTail, secondTail,
    applyLOArguments, List.cons_append, List.append_assoc] using hlift

/-- The third strict-LO step contracts the left component `(B q) seed` of
`secondTail`. The payload call and all older history remain to its right. -/
theorem archiveActive_zero_endpoint_BP_third_step_lo (payload : Tpl)
    (suffix : List Tpl) :
    let q := app B payload
    let seed := app (tower 1) q
    let tail := towerZeroIteratorTail q seed
    let middle := app (app (tower 0) q) tail
    let copiedMiddle := app (app payload tail) middle
    let event := app (app q seed) tail
    let secondTail :=
      app (app (app B q) seed) (app (app payload (app B q)) seed)
    let thirdTail :=
      app (app (app s seed) (app q seed))
        (app (app payload (app B q)) seed)
    LOStep
      (applyLOArguments (app (app (app secondTail middle) copiedMiddle)
        event) suffix)
      (applyLOArguments (app (app (app thirdTail middle) copiedMiddle)
        event) suffix) := by
  dsimp only
  let q := app B payload
  let seed := app (tower 1) q
  let tail := towerZeroIteratorTail q seed
  let middle := app (app (tower 0) q) tail
  let copiedMiddle := app (app payload tail) middle
  let event := app (app q seed) tail
  let secondTail :=
    app (app (app B q) seed) (app (app payload (app B q)) seed)
  let thirdTail :=
    app (app (app s seed) (app q seed))
      (app (app payload (app B q)) seed)
  have hroot :
      LOStep (app (app B q) seed) (app (app s seed) (app q seed)) := by
    change LOStep (app (app (app s s) q) seed) _
    exact LOStep.root s q seed
  have hargs : 3 ≤ (spineArgs (app (app B q) seed)).length := by
    simp [B, spineArgs]
  have hlift := loStep_lift_over_argument_suffix hroot hargs
    (app (app payload (app B q)) seed :: middle :: copiedMiddle ::
      event :: suffix)
  simpa [q, seed, tail, middle, copiedMiddle, event, secondTail,
    thirdTail, applyLOArguments, List.cons_append, List.append_assoc] using
    hlift

/-- The fourth strict-LO step contracts the saturated `thirdTail` S-redex.
Its output exposes the seed and the payload call under a common argument. -/
theorem archiveActive_zero_endpoint_BP_fourth_step_lo (payload : Tpl)
    (suffix : List Tpl) :
    let q := app B payload
    let seed := app (tower 1) q
    let tail := towerZeroIteratorTail q seed
    let middle := app (app (tower 0) q) tail
    let copiedMiddle := app (app payload tail) middle
    let event := app (app q seed) tail
    let payloadCall := app (app payload (app B q)) seed
    let thirdTail := app (app (app s seed) (app q seed)) payloadCall
    let fourthTail :=
      app (app seed payloadCall) (app (app q seed) payloadCall)
    LOStep
      (applyLOArguments (app (app (app thirdTail middle) copiedMiddle)
        event) suffix)
      (applyLOArguments (app (app (app fourthTail middle) copiedMiddle)
        event) suffix) := by
  dsimp only
  let q := app B payload
  let seed := app (tower 1) q
  let tail := towerZeroIteratorTail q seed
  let middle := app (app (tower 0) q) tail
  let copiedMiddle := app (app payload tail) middle
  let event := app (app q seed) tail
  let payloadCall := app (app payload (app B q)) seed
  let thirdTail := app (app (app s seed) (app q seed)) payloadCall
  let fourthTail :=
    app (app seed payloadCall) (app (app q seed) payloadCall)
  have hroot : LOStep thirdTail fourthTail := by
    dsimp [thirdTail, fourthTail, payloadCall]
    exact LOStep.root seed (app q seed)
      (app (app payload (app B q)) seed)
  have hargs : 3 ≤ (spineArgs thirdTail).length := by
    simp [thirdTail, payloadCall, spineArgs]
  have hlift := loStep_lift_over_argument_suffix hroot hargs
    (middle :: copiedMiddle :: event :: suffix)
  simpa [q, seed, tail, middle, copiedMiddle, event, payloadCall,
    thirdTail, fourthTail, applyLOArguments, List.cons_append,
    List.append_assoc] using hlift

/-- The fifth strict-LO step contracts the tower seed `T₁ q` inside the left
call of `fourthTail`, exposing `S q (T₀ q)` while retaining its caller. -/
theorem archiveActive_zero_endpoint_BP_fifth_step_lo (payload : Tpl)
    (suffix : List Tpl) :
    let q := app B payload
    let seed := app (tower 1) q
    let tail := towerZeroIteratorTail q seed
    let middle := app (app (tower 0) q) tail
    let copiedMiddle := app (app payload tail) middle
    let event := app (app q seed) tail
    let payloadCall := app (app payload (app B q)) seed
    let fourthTail :=
      app (app seed payloadCall) (app (app q seed) payloadCall)
    let fifthTail :=
      app
        (app (app (app s q) (app (tower 0) q)) payloadCall)
        (app (app q seed) payloadCall)
    LOStep
      (applyLOArguments (app (app (app fourthTail middle) copiedMiddle)
        event) suffix)
      (applyLOArguments (app (app (app fifthTail middle) copiedMiddle)
        event) suffix) := by
  dsimp only
  let q := app B payload
  let seed := app (tower 1) q
  let tail := towerZeroIteratorTail q seed
  let middle := app (app (tower 0) q) tail
  let copiedMiddle := app (app payload tail) middle
  let event := app (app q seed) tail
  let payloadCall := app (app payload (app B q)) seed
  let fourthTail :=
    app (app seed payloadCall) (app (app q seed) payloadCall)
  let fifthTail :=
    app
      (app (app (app s q) (app (tower 0) q)) payloadCall)
      (app (app q seed) payloadCall)
  have hroot :
      LOStep seed (app (app s q) (app (tower 0) q)) := by
    change LOStep (app (app (app s s) (tower 0)) q) _
    exact LOStep.root s (tower 0) q
  have hargs : 3 ≤ (spineArgs seed).length := by
    simp [seed, tower, B, spineArgs]
  have hlift := loStep_lift_over_argument_suffix hroot hargs
    (payloadCall :: app (app q seed) payloadCall :: middle ::
      copiedMiddle :: event :: suffix)
  simpa [q, seed, tail, middle, copiedMiddle, event, payloadCall,
    fourthTail, fifthTail, applyLOArguments, List.cons_append,
    List.append_assoc] using hlift

/-- The sixth strict-LO step contracts the exposed `S q (T₀ q) payloadCall`
redex, leaving the original `q seed payloadCall` record as its right-hand
argument. -/
theorem archiveActive_zero_endpoint_BP_sixth_step_lo (payload : Tpl)
    (suffix : List Tpl) :
    let q := app B payload
    let seed := app (tower 1) q
    let tail := towerZeroIteratorTail q seed
    let middle := app (app (tower 0) q) tail
    let copiedMiddle := app (app payload tail) middle
    let event := app (app q seed) tail
    let payloadCall := app (app payload (app B q)) seed
    let rightCall := app (app q seed) payloadCall
    let fifthTail :=
      app
        (app (app (app s q) (app (tower 0) q)) payloadCall)
        rightCall
    let sixthTail :=
      app
        (app (app q payloadCall)
          (app (app (tower 0) q) payloadCall))
        rightCall
    LOStep
      (applyLOArguments (app (app (app fifthTail middle) copiedMiddle)
        event) suffix)
      (applyLOArguments (app (app (app sixthTail middle) copiedMiddle)
        event) suffix) := by
  dsimp only
  let q := app B payload
  let seed := app (tower 1) q
  let tail := towerZeroIteratorTail q seed
  let middle := app (app (tower 0) q) tail
  let copiedMiddle := app (app payload tail) middle
  let event := app (app q seed) tail
  let payloadCall := app (app payload (app B q)) seed
  let rightCall := app (app q seed) payloadCall
  let fifthTail :=
    app
      (app (app (app s q) (app (tower 0) q)) payloadCall)
      rightCall
  let sixthTail :=
    app
      (app (app q payloadCall)
        (app (app (tower 0) q) payloadCall))
      rightCall
  have hroot :
      LOStep
        (app (app (app s q) (app (tower 0) q)) payloadCall)
        (app (app q payloadCall)
          (app (app (tower 0) q) payloadCall)) := by
    exact LOStep.root q (app (tower 0) q) payloadCall
  have hargs :
      3 ≤ (spineArgs
        (app (app (app s q) (app (tower 0) q)) payloadCall)).length := by
    simp [spineArgs]
  have hlift := loStep_lift_over_argument_suffix hroot hargs
    (rightCall :: middle :: copiedMiddle :: event :: suffix)
  simpa [q, seed, tail, middle, copiedMiddle, event, payloadCall,
    rightCall, fifthTail, sixthTail, applyLOArguments, List.cons_append,
    List.append_assoc] using hlift

/-- The next two LO contractions execute the original arbitrary payload on
`payloadCall` and `payloadArg`. This is the generic positive `B`-iterator
equation, with the retained right call and all older history carried as a
passive suffix. -/
theorem archiveActive_zero_endpoint_BP_payload_call_exact (payload : Tpl)
    (suffix : List Tpl) :
    let q := app B payload
    let seed := app (tower 1) q
    let tail := towerZeroIteratorTail q seed
    let middle := app (app (tower 0) q) tail
    let copiedMiddle := app (app payload tail) middle
    let event := app (app q seed) tail
    let payloadCall := app (app payload (app B q)) seed
    let payloadArg := app (app (tower 0) q) payloadCall
    let rightCall := app (app q seed) payloadCall
    LOStepsExact 2
      (applyLOArguments (app (app q payloadCall) payloadArg)
        (rightCall :: middle :: copiedMiddle :: event :: suffix))
      (applyLOArguments
        (app (app payloadCall payloadArg)
          (app (app payload payloadCall) payloadArg))
        (rightCall :: middle :: copiedMiddle :: event :: suffix)) := by
  dsimp only
  let q := app B payload
  let seed := app (tower 1) q
  let tail := towerZeroIteratorTail q seed
  let middle := app (app (tower 0) q) tail
  let copiedMiddle := app (app payload tail) middle
  let event := app (app q seed) tail
  let payloadCall := app (app payload (app B q)) seed
  let payloadArg := app (app (tower 0) q) payloadCall
  let rightCall := app (app q seed) payloadCall
  have hbody := bIter_positive_iterator_suffix_lo_exact 0 payload
    payloadCall payloadArg
    (rightCall :: middle :: copiedMiddle :: event :: suffix)
  simpa [q, bIter, applyLOArguments, List.cons_append,
    List.append_assoc] using hbody

/-! ### A spine grammar for B06 call states

The call tag is the exact `B = S S` prefix. The three fields and the passive
history are read from fixed positions on the S-spine, so arbitrary field
terms and arbitrary suffixes are allowed without a delimiter convention.
This grammar is intentionally narrower than all reachable terms.
-/

/-- A B06 call state with payload, continuation, argument, and retained
history. -/
def b06CallInput (payload continuation argument : Tpl)
    (history : List Tpl) : Tpl :=
  applyLOArguments B (payload :: continuation :: argument :: history)

/-- Decode only the exact S-spine prefix `S S payload continuation argument`.
The remaining spine arguments are returned as passive history. -/
def decodeB06CallInput (term : Tpl) :
    Option (Tpl × Tpl × Tpl × List Tpl) :=
  match spineHead term, spineArgs term with
  | .s, .s :: payload :: continuation :: argument :: history =>
      some (payload, continuation, argument, history)
  | _, _ => none

/-- A widened call grammar with one arbitrary first-slot tag. The remaining
three spine fields and retained suffix are decoded at fixed positions. -/
def b06TaggedCallInput (tag payload continuation argument : Tpl)
    (history : List Tpl) : Tpl :=
  applyLOArguments s (tag :: payload :: continuation :: argument :: history)

def decodeB06TaggedCallInput (term : Tpl) :
    Option (Tpl × Tpl × Tpl × List Tpl) :=
  match spineHead term, spineArgs term with
  | .s, _tag :: payload :: continuation :: argument :: history =>
      some (payload, continuation, argument, history)
  | _, _ => none

theorem decodeB06TaggedCallInput_roundtrip (tag payload continuation argument : Tpl)
    (history : List Tpl) :
    decodeB06TaggedCallInput
      (b06TaggedCallInput tag payload continuation argument history) =
      some (payload, continuation, argument, history) := by
  unfold decodeB06TaggedCallInput b06TaggedCallInput
  rw [archiveQueue_spineHead_applyLOArguments,
    archiveQueue_spineArgs_applyLOArguments]
  simp [spineHead, spineArgs]

/-- The first LO contraction of an arbitrary-tag frame always acts on its
outer S spine. The incoming argument and entire passive history remain after
the generated application. This theorem does not characterize the next LO
contraction when `tag` is not the constant S. -/
theorem b06TaggedCallInput_first_step_lo
    (tag payload continuation argument : Tpl) (history : List Tpl) :
    LOStepsExact 1
      (b06TaggedCallInput tag payload continuation argument history)
      (applyLOArguments
        (app (app tag continuation) (app payload continuation))
        (argument :: history)) := by
  have h := s_continuation_push_suffix_lo_exact tag payload continuation
    (argument :: history)
  simpa [b06TaggedCallInput, applyLOArguments, B, List.cons_append,
    List.append_assoc] using h

/-- If the decoded tag has an S-headed application spine, the next LO step
after the generic first contraction is again the first saturated S redex on
that extended spine. The redex's three arguments are the first three entries
of `spineArgs tag ++ [continuation, payload continuation, argument]`; the
remaining stored tag arguments and caller history stay as the returned
suffix. This does not cover variable-headed tags. -/
theorem b06TaggedCallInput_second_step_s_head
    (tag payload continuation argument : Tpl) (history : List Tpl)
    (hhead : spineHead tag = s) :
    ∃ x y z rest,
      LOStep
        (applyLOArguments
          (app (app tag continuation) (app payload continuation))
          (argument :: history))
        (applyLOArguments (app (app x z) (app y z)) rest) := by
  let args := continuation :: app payload continuation :: argument :: history
  have hcallHead : spineHead (applyLOArguments tag args) = s := by
    rw [archiveQueue_spineHead_applyLOArguments]
    exact hhead
  have hcallArgs : 3 ≤ (spineArgs (applyLOArguments tag args)).length := by
    rw [archiveQueue_spineArgs_applyLOArguments]
    simp [args, List.length_append]
    omega
  obtain ⟨x, y, z, rest, _hdecomp, hstep⟩ :=
    archiveQueue_s_spine_lo_step (applyLOArguments tag args) hcallHead hcallArgs
  have hsame :
      applyLOArguments tag args =
        applyLOArguments
          (app (app tag continuation) (app payload continuation))
          (argument :: history) := by
    simp [args, applyLOArguments]
  exact ⟨x, y, z, rest, hsame ▸ hstep⟩

/-- Exact two-step form of an arbitrary-tag call whenever the tag's spine
plus the three incoming call arguments supplies the next saturated S redex.
The caller chooses the first three spine operands explicitly; all remaining
tag arguments and the frame history are preserved in the output suffix. -/
theorem b06TaggedCallInput_two_step_explicit
    (tag payload continuation argument x y z : Tpl)
    (history rest : List Tpl)
    (hhead : spineHead tag = s)
    (hsplit : spineArgs tag ++
      [continuation, app payload continuation, argument] = x :: y :: z :: rest) :
    LOStepsExact 2
      (b06TaggedCallInput tag payload continuation argument history)
      (applyLOArguments (app (app x z) (app y z)) (rest ++ history)) := by
  let mid := applyLOArguments
    (app (app tag continuation) (app payload continuation))
    (argument :: history)
  have hfirst : LOStepsExact 1
      (b06TaggedCallInput tag payload continuation argument history) mid := by
    exact b06TaggedCallInput_first_step_lo
      tag payload continuation argument history
  have hmid : mid = applyLOArguments tag
      (continuation :: app payload continuation :: argument :: history) := by
    simp [mid, applyLOArguments]
  have hargs : spineArgs tag ++
      (continuation :: app payload continuation :: argument :: history) =
        x :: y :: z :: (rest ++ history) := by
    calc
      spineArgs tag ++
          (continuation :: app payload continuation :: argument :: history)
          = (spineArgs tag ++
              [continuation, app payload continuation, argument]) ++ history := by
                simp [List.append_assoc]
      _ = (x :: y :: z :: rest) ++ history := by rw [hsplit]
      _ = x :: y :: z :: (rest ++ history) := by simp [List.append_assoc]
  have hsecond : LOStep mid
      (applyLOArguments (app (app x z) (app y z)) (rest ++ history)) := by
    rw [hmid]
    exact archiveQueue_s_control_application_exact_lo tag
      (continuation :: app payload continuation :: argument :: history)
      x y z (rest ++ history) hhead hargs
  have h := loStepsExact_trans hfirst
    (LOStepsExact.next hsecond
      (LOStepsExact.refl
        (applyLOArguments (app (app x z) (app y z)) (rest ++ history))))
  simpa using h

/-- The two-step macro induces an exact update of the full S-spine argument
list. If `x,y,z` are the first redex operands, the new spine consists of the
old spine of `x`, then `z` and `y z`, followed by the untouched redex suffix
and caller history. The output head is the head of `x`. -/
theorem b06TaggedCallInput_two_step_spine_transition
    (tag payload continuation argument x y z : Tpl)
    (history rest : List Tpl)
    (hhead : spineHead tag = s)
    (hsplit : spineArgs tag ++
      [continuation, app payload continuation, argument] = x :: y :: z :: rest) :
    LOStepsExact 2
      (b06TaggedCallInput tag payload continuation argument history)
      (applyLOArguments (app (app x z) (app y z)) (rest ++ history)) ∧
    spineHead (applyLOArguments (app (app x z) (app y z)) (rest ++ history)) =
      spineHead x ∧
    spineArgs (applyLOArguments (app (app x z) (app y z)) (rest ++ history)) =
      spineArgs x ++ [z, app y z] ++ rest ++ history := by
  have hsteps := b06TaggedCallInput_two_step_explicit tag payload continuation
    argument x y z history rest hhead hsplit
  constructor
  · exact hsteps
  constructor
  · rw [archiveQueue_spineHead_applyLOArguments]
    rfl
  · rw [archiveQueue_spineArgs_applyLOArguments]
    simp [spineArgs, List.append_assoc]

/-- Package the exact two-step call formula with its next decoder readback.
The input S-redex split determines the rewritten core; an explicit S-headed
output spine split then determines the next decoded fields and history. This
separates the universal local rewrite calculation from the orbit-specific
obligation of proving that the output has the required split. -/
theorem b06TaggedCallInput_two_step_explicit_readback
    (tag payload continuation argument x y z : Tpl)
    (history rest : List Tpl)
    (nextTag nextPayload nextContinuation nextArgument : Tpl)
    (nextHistory : List Tpl)
    (hhead : spineHead tag = s)
    (hsplit : spineArgs tag ++
      [continuation, app payload continuation, argument] = x :: y :: z :: rest)
    (hnextHead : spineHead x = s)
    (hnextSplit : spineArgs x ++ [z, app y z] ++ rest ++ history =
      nextTag :: nextPayload :: nextContinuation :: nextArgument :: nextHistory) :
    LOStepsExact 2
      (b06TaggedCallInput tag payload continuation argument history)
      (applyLOArguments (app (app x z) (app y z)) (rest ++ history)) ∧
    decodeB06TaggedCallInput
      (applyLOArguments (app (app x z) (app y z)) (rest ++ history)) =
      some (nextPayload, nextContinuation, nextArgument, nextHistory) := by
  have hspine := b06TaggedCallInput_two_step_spine_transition tag payload
    continuation argument x y z history rest hhead hsplit
  constructor
  · exact hspine.1
  · unfold decodeB06TaggedCallInput
    rw [hspine.2.1, hspine.2.2]
    rw [hnextSplit]
    simp [hnextHead]

/-- Even a closed S-headed tag can leave the widened parser in two LO steps.
For tag `B = S S` and closed fields all equal to `S`, the result has only
three spine arguments, while the decoder requires four. This refutes uniform
closure of the arbitrary-tag grammar on closed pure-S terms; it says nothing
about the three specific wrapped-payload orbits. -/
theorem b06TaggedCallInput_s_head_grammar_counterexample :
    let tag := app s s
    let result := applyLOArguments
      (app (app s (app s s)) (app s (app s s))) [s]
    LOStepsExact 2 (b06TaggedCallInput tag s s s []) result ∧
      decodeB06TaggedCallInput result = none := by
  dsimp only
  let tag := app s s
  let mid := applyLOArguments
    (app (app tag s) (app s s)) [s]
  let result := applyLOArguments
    (app (app s (app s s)) (app s (app s s))) [s]
  have hfirst : LOStepsExact 1
      (b06TaggedCallInput tag s s s []) mid := by
    exact b06TaggedCallInput_first_step_lo tag s s s []
  have hsecond : LOStep mid result := by
    have hmid : mid = applyLOArguments tag [s, app s s, s] := by
      simp [mid, tag, applyLOArguments]
    rw [hmid]
    apply archiveQueue_s_control_application_exact_lo tag [s, app s s, s]
      s s (app s s) [s]
    · simp [tag, spineHead]
    · simp [tag, spineArgs]
  have hpath : LOStepsExact 2
      (b06TaggedCallInput tag s s s []) result := by
    have h := loStepsExact_trans hfirst
      (LOStepsExact.next hsecond (LOStepsExact.refl result))
    simpa using h
  constructor
  · exact hpath
  · simp [decodeB06TaggedCallInput, result, archiveQueue_spineHead_applyLOArguments,
      spineHead, spineArgs, applyLOArguments]

theorem b06CallInput_spineArgs (payload continuation argument : Tpl)
    (history : List Tpl) :
    spineArgs (b06CallInput payload continuation argument history) =
      s :: payload :: continuation :: argument :: history := by
  change spineArgs
    (applyLOArguments B (payload :: continuation :: argument :: history)) = _
  rw [archiveQueue_spineArgs_applyLOArguments]
  simp [B, spineArgs]

/-- The parser recovers all three fields and the complete suffix exactly. -/
theorem decodeB06CallInput_roundtrip (payload continuation argument : Tpl)
    (history : List Tpl) :
    decodeB06CallInput
      (b06CallInput payload continuation argument history) =
        some (payload, continuation, argument, history) := by
  change decodeB06CallInput
    (applyLOArguments B (payload :: continuation :: argument :: history)) = _
  unfold decodeB06CallInput
  rw [archiveQueue_spineHead_applyLOArguments,
    archiveQueue_spineArgs_applyLOArguments]
  simp [B, spineArgs, spineHead]

/-- A call headed by `S` is rejected by this parser when its first spine
argument is an application rather than the required constant `S`. -/
theorem decodeB06CallInput_rejects_application_prefix (term left right : Tpl)
    (tail : List Tpl) (hhead : spineHead term = .s)
    (hargs : spineArgs term = app left right :: tail) :
    decodeB06CallInput term = none := by
  unfold decodeB06CallInput
  rw [hhead, hargs]

/-- The two-contraction call macro is defined for an arbitrary continuation.
It rotates the old continuation and argument into the first two call fields;
the third field is the old payload applied to those same two terms. The
history remains a passive suffix. This formula makes the grammar's closure
condition explicit: a subsequent state is decoded exactly when the new
continuation has the required `B = S S` spine prefix. -/
theorem b06CallInput_two_step (payload continuation argument : Tpl)
    (history : List Tpl) :
    LOStepsExact 2
      (b06CallInput payload continuation argument history)
      (applyLOArguments
        (app (app continuation argument)
          (app (app payload continuation) argument)) history) := by
  have h := bIter_positive_iterator_suffix_lo_exact 0 payload
    continuation argument history
  simpa [b06CallInput, bIter, B, applyLOArguments, List.cons_append,
    List.append_assoc] using h

/-- If the continuation is S-headed and stores at least two spine arguments,
the general call macro returns a term accepted by the widened arbitrary-tag
grammar. This is only syntactic closure; it does not establish closure of the
decoded data fields on the following transition. -/
theorem b06CallInput_two_step_tagged_closure
    (payload continuation argument : Tpl) (history : List Tpl)
    (tag field : Tpl) (rest : List Tpl)
    (hhead : spineHead continuation = .s)
    (hargs : spineArgs continuation = tag :: field :: rest) :
    (decodeB06TaggedCallInput
      (applyLOArguments
        (app (app continuation argument)
          (app (app payload continuation) argument)) history)).isSome = true := by
  unfold decodeB06TaggedCallInput
  rw [archiveQueue_spineHead_applyLOArguments,
    archiveQueue_spineArgs_applyLOArguments]
  simp [spineHead, spineArgs, hhead, hargs, List.append_assoc]
  cases rest with
  | nil => simp
  | cons next rest =>
      cases rest with
      | nil => simp
      | cons nextNext rest => simp

/-- The nested control `x (B q) seed` is S-headed whenever `x` is. Its
spine contains the two arguments `B q` and `seed`, so the general two-step
macro is accepted by the widened tagged decoder after dispatch. -/
theorem b06CallInput_nested_control_two_step_tagged_closure
    (payload x q seed argument : Tpl) (history : List Tpl)
    (hx : spineHead x = .s) :
    (decodeB06TaggedCallInput
      (applyLOArguments
        (app (app (app (app x (app B q)) seed) argument)
          (app (app payload (app (app x (app B q)) seed)) argument))
        history)).isSome = true := by
  let continuation := app (app x (app B q)) seed
  have hhead : spineHead continuation = .s := by
    simp [continuation, spineHead, hx]
  have hargs : spineArgs continuation = spineArgs x ++ [app B q, seed] := by
    simp [continuation, spineArgs, List.append_assoc]
  have hlen : 2 ≤ (spineArgs continuation).length := by
    rw [hargs]
    simp
  have hsplit : ∃ tag field rest,
      spineArgs continuation = tag :: field :: rest := by
    cases hshape : spineArgs continuation with
    | nil => simp [hshape] at hlen
    | cons tag tail =>
      cases htail : tail with
      | nil => simp [hshape, htail] at hlen
      | cons field rest => exact ⟨tag, field, rest, by simp [hshape, htail]⟩
  rcases hsplit with ⟨tag, field, rest, hsplit⟩
  simpa [continuation] using
    b06CallInput_two_step_tagged_closure payload continuation argument
      history tag field rest hhead hsplit

/-- Exact parser readback for a two-step B06 macro: whenever the continuation
spine followed by the new argument, computed payload, and old history has an
explicit four-field split, the widened decoder returns precisely those three
fields and the residual suffix. -/
theorem b06CallInput_two_step_tagged_decode_exact
    (payload continuation argument : Tpl) (history : List Tpl)
    (tag decodedPayload decodedContinuation decodedArgument : Tpl)
    (rest : List Tpl)
    (hhead : spineHead continuation = .s)
    (hargs : spineArgs continuation ++
      [argument, app (app payload continuation) argument] ++ history =
        tag :: decodedPayload :: decodedContinuation :: decodedArgument :: rest) :
    decodeB06TaggedCallInput
      (applyLOArguments
        (app (app continuation argument)
          (app (app payload continuation) argument)) history) =
      some (decodedPayload, decodedContinuation, decodedArgument, rest) := by
  unfold decodeB06TaggedCallInput
  rw [archiveQueue_spineHead_applyLOArguments,
    archiveQueue_spineArgs_applyLOArguments]
  simp [spineHead, spineArgs, hhead, hargs, List.append_assoc]

/-- Exact fifth-state readback for any S-headed payload seed, indexed by its
existing spine. The seed contributes `spineArgs x` before the newly appended
four fields; whenever that full list has the displayed split, the widened
decoder returns exactly the corresponding fields and remaining history. -/
theorem b06NestedTaggedReadback_spine_split
    (x q seed argument : Tpl) (history : List Tpl)
    (tag decodedPayload decodedContinuation decodedArgument : Tpl)
    (rest : List Tpl) (hx : spineHead x = .s)
    (hsplit : spineArgs x ++
      [app B q, seed, argument,
        app (app (app B x) (app (app x (app B q)) seed)) argument] ++ history =
      tag :: decodedPayload :: decodedContinuation :: decodedArgument :: rest) :
    decodeB06TaggedCallInput
      (applyLOArguments
        (app
          (app (app (app x (app B q)) seed) argument)
          (app (app (app B x) (app (app x (app B q)) seed)) argument))
        history) =
      some (decodedPayload, decodedContinuation, decodedArgument, rest) := by
  let payload := app B x
  let continuation := app (app x (app B q)) seed
  have hhead : spineHead continuation = .s := by
    simp [continuation, spineHead, hx]
  have hargs : spineArgs continuation ++
      [argument, app (app payload continuation) argument] ++ history =
      tag :: decodedPayload :: decodedContinuation :: decodedArgument :: rest := by
    calc
      spineArgs continuation ++
          [argument, app (app payload continuation) argument] ++ history =
          spineArgs x ++
            [app B q, seed, argument,
              app (app (app B x) (app (app x (app B q)) seed)) argument] ++ history := by
                simp [continuation, payload, spineArgs, List.append_assoc]
      _ = tag :: decodedPayload :: decodedContinuation :: decodedArgument :: rest := hsplit
  simpa [payload, continuation] using
    b06CallInput_two_step_tagged_decode_exact payload continuation argument
      history tag decodedPayload decodedContinuation decodedArgument rest hhead hargs

/-- Exact widened-decoder fields for the fifth-state macro when `x = S`.
The new B-layer and seed occupy the first three decoded slots after the tag. -/
theorem b06NestedTaggedReadback_seed_S
    (payload q seed argument : Tpl) (history : List Tpl) :
    decodeB06TaggedCallInput
      (applyLOArguments
        (app
          (app (app (app s (app B q)) seed) argument)
          (app (app payload (app (app s (app B q)) seed)) argument))
        history) =
      some (seed, argument,
        app (app payload (app (app s (app B q)) seed)) argument, history) := by
  apply b06CallInput_two_step_tagged_decode_exact payload
    (app (app s (app B q)) seed) argument history
    (app B q) seed argument
    (app (app payload (app (app s (app B q)) seed)) argument)
    history
  · rfl
  · simp [spineArgs, spineHead, B, List.append_assoc]

/-- Exact widened-decoder fields for the fifth-state macro when `x = B`. -/
theorem b06NestedTaggedReadback_seed_B
    (payload q seed argument : Tpl) (history : List Tpl) :
    decodeB06TaggedCallInput
      (applyLOArguments
        (app
          (app (app (app B (app B q)) seed) argument)
          (app (app payload (app (app B (app B q)) seed)) argument))
        history) =
      some (app B q, seed, argument,
        app (app payload (app (app B (app B q)) seed)) argument :: history) := by
  apply b06CallInput_two_step_tagged_decode_exact payload
    (app (app B (app B q)) seed) argument history
    s (app B q) seed argument
    (app (app payload (app (app B (app B q)) seed)) argument :: history)
  · simp [spineHead, B]
  · simp [spineArgs, spineHead, B, List.append_assoc]

/-- Exact widened-decoder fields for the fifth-state macro when `x = T₀`. -/
theorem b06NestedTaggedReadback_seed_T0
    (payload q seed argument : Tpl) (history : List Tpl) :
    decodeB06TaggedCallInput
      (applyLOArguments
        (app
          (app (app (app (tower 0) (app B q)) seed) argument)
          (app (app payload (app (app (tower 0) (app B q)) seed)) argument))
        history) =
      some (B, app B q, seed,
        argument ::
          app (app payload (app (app (tower 0) (app B q)) seed)) argument :: history) := by
  apply b06CallInput_two_step_tagged_decode_exact payload
    (app (app (tower 0) (app B q)) seed) argument history
    B B (app B q) seed
    (argument ::
      app (app payload (app (app (tower 0) (app B q)) seed)) argument :: history)
  · simp [spineHead, tower, A, B]
  · simp [spineArgs, spineHead, tower, A, B, List.append_assoc]

/-- The arbitrary-tag macro dispatches the S-seed readback into another
tagged state. The decoded output fields are exact and retain the history. -/
theorem b06NestedTaggedDispatch_seed_S
    (q seed c w : Tpl) (history : List Tpl) :
    LOStepsExact 2
      (b06TaggedCallInput (app B q) seed c w history)
      (b06TaggedCallInput c (app q c) (app seed c) w history) ∧
    decodeB06TaggedCallInput
      (b06TaggedCallInput c (app q c) (app seed c) w history) =
      some (app q c, app seed c, w, history) := by
  have h := b06TaggedCallInput_two_step_explicit_readback
    (app B q) seed c w s q c history [app seed c, w]
    c (app q c) (app seed c) w history
    (by simp [spineHead, B])
    (by simp [spineArgs, B, List.append_assoc])
    (by rfl)
    (by simp [spineArgs, List.append_assoc])
  simpa [b06TaggedCallInput, applyLOArguments, List.cons_append,
    List.append_assoc] using h

/-- The B-seed readback advances to the exact next tagged state. The iterator
seed exposes its stored S/A/q spine and prepends the computed value to history.
-/
theorem b06NestedTaggedDispatch_seed_B
    (q argument w : Tpl) (history : List Tpl) :
    let seed := app (tower 1) q
    let computed := app (app (app B q) seed) argument
    LOStepsExact 2
      (b06TaggedCallInput s (app B q) seed argument (w :: history))
      (b06TaggedCallInput s A q argument (computed :: w :: history)) ∧
    decodeB06TaggedCallInput
      (b06TaggedCallInput s A q argument (computed :: w :: history)) =
      some (A, q, argument, computed :: w :: history) := by
  dsimp only
  let seed := app (tower 1) q
  let computed := app (app (app B q) seed) argument
  have h := b06TaggedCallInput_two_step_explicit_readback
    s (app B q) seed argument seed (app (app B q) seed) argument
    (w :: history) [] s A q argument (computed :: w :: history)
    (by simp [spineHead])
    (by simp [spineArgs, List.append_assoc])
    (by simp [seed, tower, spineHead, A, B])
    (by
      have hsargs : spineArgs seed = [s, A, q] := by
        simp [seed, tower, spineArgs, B]
      change spineArgs seed ++ [argument, computed] ++ [] ++ (w :: history) =
        s :: A :: q :: argument :: computed :: w :: history
      rw [hsargs]
      simp [List.append_assoc])
  simpa [b06TaggedCallInput, computed, seed, tower, A, B,
    applyLOArguments, List.cons_append, List.append_assoc] using h

/-- The T₀-seed readback also dispatches exactly; the active payload is
`B (B q)` and the first old history item is carried as the next argument. -/
theorem b06NestedTaggedDispatch_seed_T0
    (q seed c w : Tpl) (history : List Tpl) :
    LOStepsExact 2
      (b06TaggedCallInput B B (app B q) seed (c :: w :: history))
      (b06TaggedCallInput (app B (app B q))
        (app (app B q) (app B (app B q))) seed c (w :: history)) ∧
    decodeB06TaggedCallInput
      (b06TaggedCallInput (app B (app B q))
        (app (app B q) (app B (app B q))) seed c (w :: history)) =
      some (app (app B q) (app B (app B q)), seed, c, w :: history) := by
  have h := b06TaggedCallInput_two_step_explicit_readback
    B B (app B q) seed s (app B q) (app B (app B q))
    (c :: w :: history) [seed]
    (app B (app B q)) (app (app B q) (app B (app B q))) seed c
    (w :: history)
    (by simp [spineHead, B])
    (by simp [spineArgs, B, List.append_assoc])
    (by rfl)
    (by simp [spineArgs, B, List.append_assoc])
  simpa [b06TaggedCallInput, applyLOArguments, List.cons_append,
    List.append_assoc] using h

/-- From the sixth S-seed state with its exact `T₀ q u` tag, another two-step
dispatch is accepted and exposes the next S-spine block. -/
theorem b06NestedTaggedDispatch_seventh_seed_S
    (q u seed w : Tpl) (history : List Tpl) :
    let c := app (app (tower 0) q) u
    let payload := app q c
    let continuation := app seed c
    let event := app payload continuation
    LOStepsExact 2
      (b06TaggedCallInput c payload continuation w history)
      (b06TaggedCallInput s q (app B q) u
        (continuation :: event :: w :: history)) ∧
    decodeB06TaggedCallInput
      (b06TaggedCallInput s q (app B q) u
        (continuation :: event :: w :: history)) =
      some (q, app B q, u, continuation :: event :: w :: history) := by
  dsimp only
  let c := app (app (tower 0) q) u
  let payload := app q c
  let continuation := app seed c
  let event := app payload continuation
  have h := b06TaggedCallInput_two_step_explicit_readback
    c payload continuation w B B q
    history [u, continuation, event, w]
    s q (app B q) u (continuation :: event :: w :: history)
    (by simp [c, spineHead, tower, A, B])
    (by simp [c, spineArgs, tower, A, B, event, List.append_assoc])
    (by rfl)
    (by simp [spineArgs, B, event, List.append_assoc])
  simpa [b06TaggedCallInput, applyLOArguments, B, List.cons_append,
    List.append_assoc] using h

/-- A B-depth tag `q = B r` exposes `r` after one more decoded dispatch. -/
theorem b06NestedTaggedDispatch_seventh_seed_B
    (r argument d w : Tpl) (history : List Tpl) :
    let q := app B r
    let computed := app (app A q) argument
    LOStepsExact 2
      (b06TaggedCallInput s A q argument (d :: w :: history))
      (b06TaggedCallInput s r argument computed (d :: w :: history)) ∧
    decodeB06TaggedCallInput
      (b06TaggedCallInput s r argument computed (d :: w :: history)) =
      some (r, argument, computed, d :: w :: history) := by
  dsimp only
  let q := app B r
  let computed := app (app A q) argument
  have h := b06TaggedCallInput_two_step_explicit_readback
    s A q argument q (app A q) argument (d :: w :: history) []
    s r argument computed (d :: w :: history)
    (by simp [spineHead])
    (by simp [spineArgs, List.append_assoc])
    (by simp [q, spineHead, B])
    (by simp [computed, q, spineArgs, B, List.append_assoc])
  simpa [b06TaggedCallInput, computed, q, applyLOArguments,
    B, List.cons_append, List.append_assoc] using h

/-- The T₀-seed sixth state dispatches once more; the generated seed becomes
the new tag while the prior suffix remains passive history. -/
theorem b06NestedTaggedDispatch_seventh_seed_T0
    (q seed c w : Tpl) (history : List Tpl) :
    let tag := app B (app B q)
    let payload := app (app B q) tag
    let continuation := app payload seed
    LOStepsExact 2
      (b06TaggedCallInput tag payload seed c (w :: history))
      (b06TaggedCallInput seed (app (app B q) seed) continuation c
        (w :: history)) ∧
    decodeB06TaggedCallInput
      (b06TaggedCallInput seed (app (app B q) seed) continuation c
        (w :: history)) =
      some (app (app B q) seed, continuation, c, w :: history) := by
  dsimp only
  let tag := app B (app B q)
  let payload := app (app B q) tag
  let continuation := app payload seed
  have h := b06TaggedCallInput_two_step_explicit_readback
    tag payload seed c s (app B q) seed (w :: history) [continuation, c]
    seed (app (app B q) seed) continuation c (w :: history)
    (by simp [tag, spineHead, B])
    (by simp [tag, spineArgs, continuation, B, List.append_assoc])
    (by rfl)
    (by simp [spineArgs, continuation, List.append_assoc])
  simpa [b06TaggedCallInput, tag, payload, continuation,
    applyLOArguments, List.cons_append, List.append_assoc] using h

/-- The S-tagged state with payload `q` and continuation `B q` has a
seed-independent next-spine recurrence: two LO contractions retain `q`, move
the old argument into the continuation slot, and append `q (B q) argument`.
-/
theorem b06NestedTaggedDispatch_Bq_spine_recurrence
    (q argument : Tpl) (history : List Tpl) :
    LOStepsExact 2
      (b06TaggedCallInput s q (app B q) argument history)
      (b06TaggedCallInput s q argument
        (app (app q (app B q)) argument) history) ∧
    decodeB06TaggedCallInput
      (b06TaggedCallInput s q argument
        (app (app q (app B q)) argument) history) =
      some (q, argument, app (app q (app B q)) argument, history) := by
  have h := b06TaggedCallInput_two_step_explicit_readback
    s q (app B q) argument (app B q) (app q (app B q)) argument
    history [] s q argument (app (app q (app B q)) argument) history
    (by simp [spineHead])
    (by simp [spineArgs, List.append_assoc])
    (by simp [spineHead, B])
    (by simp [spineArgs, B, List.append_assoc])
  simpa [b06TaggedCallInput, applyLOArguments, B, List.cons_append,
    List.append_assoc] using h

/-- Generalize the preceding spine recurrence to an arbitrary payload: a
`B q` continuation exposes `q` and applies the old payload to `B q`. -/
theorem b06NestedTaggedDispatch_Bq_payload_recurrence
    (q payload argument : Tpl) (history : List Tpl) :
    LOStepsExact 2
      (b06TaggedCallInput s payload (app B q) argument history)
      (b06TaggedCallInput s q argument
        (app (app payload (app B q)) argument) history) ∧
    decodeB06TaggedCallInput
      (b06TaggedCallInput s q argument
        (app (app payload (app B q)) argument) history) =
      some (q, argument, app (app payload (app B q)) argument, history) := by
  have h := b06TaggedCallInput_two_step_explicit_readback
    s payload (app B q) argument (app B q) (app payload (app B q)) argument
    history [] s q argument
    (app (app payload (app B q)) argument) history
    (by simp [spineHead])
    (by simp [spineArgs, List.append_assoc])
    (by simp [spineHead, B])
    (by simp [spineArgs, B, List.append_assoc])
  simpa [b06TaggedCallInput, applyLOArguments, B, List.cons_append,
    List.append_assoc] using h

/-- If the continuation itself has spine `S (B q) seed`, the next two
contractions expose that stored pair as the new tag and payload. -/
theorem b06NestedTaggedDispatch_S_Bq_seed_recurrence
    (q seed argument : Tpl) (history : List Tpl) :
    LOStepsExact 2
      (b06TaggedCallInput s q (app (app s (app B q)) seed)
        argument history)
      (b06TaggedCallInput (app B q) seed argument
        (app (app q (app (app s (app B q)) seed)) argument) history) ∧
    decodeB06TaggedCallInput
      (b06TaggedCallInput (app B q) seed argument
        (app (app q (app (app s (app B q)) seed)) argument) history) =
      some (seed, argument,
        app (app q (app (app s (app B q)) seed)) argument, history) := by
  have h := b06TaggedCallInput_two_step_explicit_readback
    s q (app (app s (app B q)) seed) argument
    (app (app s (app B q)) seed)
    (app q (app (app s (app B q)) seed)) argument history []
    (app B q) seed argument
    (app (app q (app (app s (app B q)) seed)) argument) history
    (by simp [spineHead])
    (by simp [spineArgs, List.append_assoc])
    (by simp [spineHead, B])
    (by simp [spineArgs, B, List.append_assoc])
  simpa [b06TaggedCallInput, applyLOArguments, B, List.cons_append,
    List.append_assoc] using h

/-- The stored continuation pattern may use an independent control from the
decoded payload. This separates the outer payload update from the inner
`S (B control) seed` spine. -/
theorem b06NestedTaggedDispatch_S_control_seed_recurrence
    (payload control seed argument : Tpl) (history : List Tpl) :
    LOStepsExact 2
      (b06TaggedCallInput s payload
        (app (app s (app B control)) seed) argument history)
      (b06TaggedCallInput (app B control) seed argument
        (app (app payload (app (app s (app B control)) seed)) argument)
        history) ∧
    decodeB06TaggedCallInput
      (b06TaggedCallInput (app B control) seed argument
        (app (app payload (app (app s (app B control)) seed)) argument)
        history) =
      some (seed, argument,
        app (app payload (app (app s (app B control)) seed)) argument,
        history) := by
  have h := b06TaggedCallInput_two_step_explicit_readback
    s payload (app (app s (app B control)) seed) argument
    (app (app s (app B control)) seed)
    (app payload (app (app s (app B control)) seed)) argument history []
    (app B control) seed argument
    (app (app payload (app (app s (app B control)) seed)) argument) history
    (by simp [spineHead])
    (by simp [spineArgs, List.append_assoc])
    (by simp [spineHead, B])
    (by simp [spineArgs, B, List.append_assoc])
  simpa [b06TaggedCallInput, applyLOArguments, B, List.cons_append,
    List.append_assoc] using h

/-- A tag with two stored S-spine arguments has an exact two-step decoder
recurrence. For tag `B q = S S q`, the continuation becomes the next tag. -/
theorem b06NestedTaggedDispatch_Bq_tag_recurrence
    (q payload continuation argument : Tpl) (history : List Tpl) :
    LOStepsExact 2
      (b06TaggedCallInput (app B q) payload continuation argument history)
      (b06TaggedCallInput continuation (app q continuation)
        (app payload continuation) argument history) ∧
    decodeB06TaggedCallInput
      (b06TaggedCallInput continuation (app q continuation)
        (app payload continuation) argument history) =
      some (app q continuation, app payload continuation, argument, history) := by
  have h := b06TaggedCallInput_two_step_explicit_readback
    (app B q) payload continuation argument s q continuation history
    [app payload continuation, argument]
    continuation (app q continuation) (app payload continuation) argument history
    (by simp [spineHead, B])
    (by simp [spineArgs, B, List.append_assoc])
    (by rfl)
    (by simp [spineArgs, B, List.append_assoc])
  simpa [b06TaggedCallInput, applyLOArguments, B, List.cons_append,
    List.append_assoc] using h

/-- A state whose tag is the two-argument S-spine `S (B q) seed` advances
by exposing its stored pair; the generated suffix is retained in order. -/
theorem b06NestedTaggedDispatch_S_Bq_seed_tag_recurrence
    (q seed payload continuation argument : Tpl) (history : List Tpl) :
    LOStepsExact 2
      (b06TaggedCallInput (app (app s (app B q)) seed)
        payload continuation argument history)
      (b06TaggedCallInput s q continuation (app seed continuation)
        (app payload continuation :: argument :: history)) ∧
    decodeB06TaggedCallInput
      (b06TaggedCallInput s q continuation (app seed continuation)
        (app payload continuation :: argument :: history)) =
      some (q, continuation, app seed continuation,
        app payload continuation :: argument :: history) := by
  have h := b06TaggedCallInput_two_step_explicit_readback
    (app (app s (app B q)) seed) payload continuation argument
    (app B q) seed continuation
    history [app payload continuation, argument]
    s q continuation (app seed continuation)
    (app payload continuation :: argument :: history)
    (by simp [spineHead])
    (by simp [spineArgs, List.append_assoc])
    (by rfl)
    (by simp [spineArgs, B, List.append_assoc])
  simpa [b06TaggedCallInput, applyLOArguments, B, List.cons_append,
    List.append_assoc] using h

/-- Compose the three exact spine recurrences along the S-seed corridor.
This gives a six-contraction transition for arbitrary `q`, `seed`, and
history; further closure still depends on the new tag's spine. -/
theorem b06NestedTaggedDispatch_S_Bq_seed_three_recurrences
    (q seed : Tpl) (history : List Tpl) :
    let u := app (app s (app B q)) seed
    let v := app (app q (app B q)) u
    let w := app (app q u) v
    LOStepsExact 6
      (b06TaggedCallInput s q (app B q) u history)
      (b06TaggedCallInput v (app q v) (app seed v) w history) ∧
    decodeB06TaggedCallInput
      (b06TaggedCallInput v (app q v) (app seed v) w history) =
      some (app q v, app seed v, w, history) := by
  dsimp only
  let u := app (app s (app B q)) seed
  let v := app (app q (app B q)) u
  let w := app (app q u) v
  have h₁ := b06NestedTaggedDispatch_Bq_spine_recurrence q u history
  have h₂ := b06NestedTaggedDispatch_S_Bq_seed_recurrence q seed v history
  have h₃ := b06NestedTaggedDispatch_Bq_tag_recurrence q seed v w history
  constructor
  · exact loStepsExact_trans (loStepsExact_trans h₁.1 h₂.1) h₃.1
  · simpa [u, v, w, b06TaggedCallInput] using h₃.2

/-- The composed S-seed corridor has an exact fourth transition when its
initial payload index is `q = B (B x)`. The new tag's four stored spine
arguments determine the next decoder tuple without enumerating `x`. -/
theorem b06NestedTaggedDispatch_S_Bq_seed_fourth_recurrence
    (x seed w : Tpl) (history : List Tpl) :
    let q := app B (app B x)
    let u := app (app s (app B q)) seed
    let v := app (app q (app B q)) u
    let p := app (app B x) (app B q)
    LOStepsExact 2
      (b06TaggedCallInput v (app q v) (app seed v) w history)
      (b06TaggedCallInput (app B q) p u (app seed v)
        (app (app q v) (app seed v) :: w :: history)) ∧
    decodeB06TaggedCallInput
      (b06TaggedCallInput (app B q) p u (app seed v)
        (app (app q v) (app seed v) :: w :: history)) =
      some (p, u, app seed v,
        app (app q v) (app seed v) :: w :: history) := by
  dsimp only
  let q := app B (app B x)
  let u := app (app s (app B q)) seed
  let v := app (app q (app B q)) u
  let p := app (app B x) (app B q)
  have hhead : spineHead v = s := by
    simp [v, q, u, spineHead, B]
  have hargs : spineArgs v = [s, app B x, app B q, u] := by
    simp [v, q, u, spineArgs, B, List.append_assoc]
  have h := b06TaggedCallInput_two_step_explicit_readback
    v (app q v) (app seed v) w
    s (app B x) (app B q) history
    [u, app seed v, app (app q v) (app seed v), w]
    (app B q) p u (app seed v)
    (app (app q v) (app seed v) :: w :: history)
    hhead
    (by rw [hargs]; simp [List.append_assoc])
    (by simp [spineHead])
    (by simp [spineArgs, B, p, List.append_assoc])
  simpa [b06TaggedCallInput, q, u, v, p, applyLOArguments, B,
    List.cons_append, List.append_assoc] using h

/-- From the seventh S-seed state with the actual tower-free index shape
`q=B(B x)`, the three generic recurrences plus the derived fourth transition
give an exact eight-contraction path. -/
theorem b06NestedTaggedDispatch_S_Bq_seed_eight_contractions
    (x seed : Tpl) (history : List Tpl) :
    let q := app B (app B x)
    let u := app (app s (app B q)) seed
    let v := app (app q (app B q)) u
    let w := app (app q u) v
    let p := app (app B x) (app B q)
    LOStepsExact 8
      (b06TaggedCallInput s q (app B q) u history)
      (b06TaggedCallInput (app B q) p u (app seed v)
        (app (app q v) (app seed v) :: w :: history)) ∧
    decodeB06TaggedCallInput
      (b06TaggedCallInput (app B q) p u (app seed v)
        (app (app q v) (app seed v) :: w :: history)) =
      some (p, u, app seed v,
        app (app q v) (app seed v) :: w :: history) := by
  dsimp only
  let q := app B (app B x)
  let u := app (app s (app B q)) seed
  let v := app (app q (app B q)) u
  let w := app (app q u) v
  let p := app (app B x) (app B q)
  have h₁ := b06NestedTaggedDispatch_S_Bq_seed_three_recurrences q seed history
  have h₂ := b06NestedTaggedDispatch_S_Bq_seed_fourth_recurrence x seed w history
  constructor
  · exact loStepsExact_trans h₁.1 h₂.1
  · simpa [q, u, v, w, p, b06TaggedCallInput] using h₂.2

/-- The eight-step S-seed recurrence continues through the `B q` tag and
the stored `S (B q) seed` tag, returning to an S-tagged call after twelve
contractions while retaining the exact generated history prefix. -/
theorem b06NestedTaggedDispatch_S_Bq_seed_twelve_contractions
    (x seed : Tpl) (history : List Tpl) :
    let q := app B (app B x)
    let u := app (app s (app B q)) seed
    let v := app (app q (app B q)) u
    let w := app (app q u) v
    let p := app (app B x) (app B q)
    LOStepsExact 12
      (b06TaggedCallInput s q (app B q) u history)
      (b06TaggedCallInput s q (app p u) (app seed (app p u))
        (app (app q u) (app p u) :: app seed v ::
          app (app q v) (app seed v) :: w :: history)) ∧
    decodeB06TaggedCallInput
      (b06TaggedCallInput s q (app p u) (app seed (app p u))
        (app (app q u) (app p u) :: app seed v ::
          app (app q v) (app seed v) :: w :: history)) =
      some (q, app p u, app seed (app p u),
        app (app q u) (app p u) :: app seed v ::
          app (app q v) (app seed v) :: w :: history) := by
  dsimp only
  let q := app B (app B x)
  let u := app (app s (app B q)) seed
  let v := app (app q (app B q)) u
  let w := app (app q u) v
  let p := app (app B x) (app B q)
  let history₈ := app (app q v) (app seed v) :: w :: history
  have h₈ := b06NestedTaggedDispatch_S_Bq_seed_eight_contractions x seed history
  have h₉ := b06NestedTaggedDispatch_Bq_tag_recurrence q p u
    (app seed v) history₈
  have h₁₀ := b06NestedTaggedDispatch_S_Bq_seed_tag_recurrence q seed
    (app q u) (app p u) (app seed v) history₈
  constructor
  · exact loStepsExact_trans (loStepsExact_trans h₈.1 h₉.1) h₁₀.1
  · simpa [q, u, v, w, p, history₈, b06TaggedCallInput] using h₁₀.2

/-- At the twelve-step return, the continuation `(B x)(B q)u` has stored
spine `[S,x,B q,u]`. Two contractions read that spine back into the call
state, adding exactly the former argument and its computed application to
history. -/
theorem b06NestedTaggedDispatch_S_Bq_composed_continuation_recurrence
    (x seed argument : Tpl) (history : List Tpl) :
    let q := app B (app B x)
    let u := app (app s (app B q)) seed
    let p := app (app B x) (app B q)
    let c := app p u
    LOStepsExact 2
      (b06TaggedCallInput s q c argument history)
      (b06TaggedCallInput s x (app B q) u
        (argument :: app (app q c) argument :: history)) ∧
    decodeB06TaggedCallInput
      (b06TaggedCallInput s x (app B q) u
        (argument :: app (app q c) argument :: history)) =
      some (x, app B q, u,
        argument :: app (app q c) argument :: history) := by
  dsimp only
  let q := app B (app B x)
  let u := app (app s (app B q)) seed
  let p := app (app B x) (app B q)
  let c := app p u
  have hhead : spineHead c = s := by
    simp [c, p, q, u, spineHead, B]
  have hargs : spineArgs c = [s, x, app B q, u] := by
    simp [c, p, q, u, spineArgs, B, List.append_assoc]
  have h := b06TaggedCallInput_two_step_explicit_readback
    s q c argument c (app q c) argument history []
    s x (app B q) u (argument :: app (app q c) argument :: history)
    (by simp [spineHead])
    (by simp [spineArgs, List.append_assoc])
    hhead
    (by rw [hargs]; simp [List.append_assoc])
  simpa [b06TaggedCallInput, q, u, p, c, applyLOArguments, B,
    List.cons_append, List.append_assoc] using h

/-- Compose the continuation-spine update with the general `B q` payload
recurrence. From the twelve-step return this adds four contractions and
returns to payload `q` with the same continuation `S (B q) seed`. -/
theorem b06NestedTaggedDispatch_S_Bq_seed_sixteen_contractions
    (x seed : Tpl) (history : List Tpl) :
    let q := app B (app B x)
    let u := app (app s (app B q)) seed
    let v := app (app q (app B q)) u
    let w := app (app q u) v
    let p := app (app B x) (app B q)
    let c := app p u
    let a := app seed c
    LOStepsExact 16
      (b06TaggedCallInput s q (app B q) u history)
      (b06TaggedCallInput s q u (app (app x (app B q)) u)
        (a :: app (app q c) a ::
          app (app q u) (app p u) :: app seed v ::
            app (app q v) (app seed v) :: w :: history)) ∧
    decodeB06TaggedCallInput
      (b06TaggedCallInput s q u (app (app x (app B q)) u)
        (a :: app (app q c) a ::
          app (app q u) (app p u) :: app seed v ::
            app (app q v) (app seed v) :: w :: history)) =
      some (q, u, app (app x (app B q)) u,
        a :: app (app q c) a ::
          app (app q u) (app p u) :: app seed v ::
            app (app q v) (app seed v) :: w :: history) := by
  dsimp only
  let q := app B (app B x)
  let u := app (app s (app B q)) seed
  let v := app (app q (app B q)) u
  let w := app (app q u) v
  let p := app (app B x) (app B q)
  let c := app p u
  let a := app seed c
  let history₁₂ :=
    app (app q u) (app p u) :: app seed v ::
      app (app q v) (app seed v) :: w :: history
  have h₁₂ := b06NestedTaggedDispatch_S_Bq_seed_twelve_contractions x seed history
  have h₁₄ := b06NestedTaggedDispatch_S_Bq_composed_continuation_recurrence
    x seed a history₁₂
  have h₁₆ := b06NestedTaggedDispatch_Bq_payload_recurrence q x u
    (a :: app (app q c) a :: history₁₂)
  constructor
  · exact loStepsExact_trans (loStepsExact_trans h₁₂.1 h₁₄.1) h₁₆.1
  · simpa [q, u, v, w, p, c, a, history₁₂, b06TaggedCallInput] using h₁₆.2

/-- When the argument is the next `S (B q)` application of the stored seed
continuation, six contractions return to the same payload and advance that
argument to `seed argument`, retaining both generated applications. -/
theorem b06NestedTaggedDispatch_S_Bq_seed_argument_update
    (q seed : Tpl) (history : List Tpl) :
    let u := app (app s (app B q)) seed
    let argument := app (app s (app B q)) u
    LOStepsExact 6
      (b06TaggedCallInput s q u argument history)
      (b06TaggedCallInput s q (app seed argument)
        (app u (app seed argument))
        (app (app q argument) (app seed argument) ::
          app (app q u) argument :: history)) ∧
    decodeB06TaggedCallInput
      (b06TaggedCallInput s q (app seed argument)
        (app u (app seed argument))
        (app (app q argument) (app seed argument) ::
          app (app q u) argument :: history)) =
      some (q, app seed argument, app u (app seed argument),
        app (app q argument) (app seed argument) ::
          app (app q u) argument :: history) := by
  dsimp only
  let u := app (app s (app B q)) seed
  let argument := app (app s (app B q)) u
  have h₁ := b06NestedTaggedDispatch_S_Bq_seed_recurrence q seed argument history
  have h₂ := b06NestedTaggedDispatch_Bq_tag_recurrence q seed argument
    (app (app q u) argument) history
  have h₃ := b06NestedTaggedDispatch_S_Bq_seed_tag_recurrence q u
    (app q argument) (app seed argument) (app (app q u) argument) history
  constructor
  · exact loStepsExact_trans (loStepsExact_trans h₁.1 h₂.1) h₃.1
  · simpa [u, argument, b06TaggedCallInput] using h₃.2

/-- If the stored seed is the first tower applied to `q`, its application to
an argument has the exact spine `S, A, q, argument`. The next two LO steps
therefore decode the `A, q` prefix and retain the generated suffix. -/
theorem b06NestedTaggedDispatch_tower_seed_next_spine
    (q argument nextArgument : Tpl) (history : List Tpl) :
    let seed := app (tower 1) q
    let continuation := app seed argument
    LOStepsExact 2
      (b06TaggedCallInput s q continuation nextArgument history)
      (b06TaggedCallInput s A q argument
        (nextArgument :: app (app q continuation) nextArgument :: history)) ∧
    decodeB06TaggedCallInput
      (b06TaggedCallInput s A q argument
        (nextArgument :: app (app q continuation) nextArgument :: history)) =
      some (A, q, argument,
        nextArgument :: app (app q continuation) nextArgument :: history) := by
  dsimp only
  let seed := app (tower 1) q
  let continuation := app seed argument
  have h := b06TaggedCallInput_two_step_explicit_readback
    s q continuation nextArgument continuation
    (app q continuation) nextArgument history []
    s A q argument
    (nextArgument :: app (app q continuation) nextArgument :: history)
    (by simp [spineHead])
    (by simp [spineArgs, List.append_assoc])
    (by simp [spineHead, continuation, seed, tower, A, B])
    (by simp [continuation, seed, tower, A, B, spineArgs,
      List.append_assoc])
  simpa [continuation, seed, b06TaggedCallInput, applyLOArguments,
    A, B, tower, List.cons_append, List.append_assoc] using h

/-- A continuation with exact spine `[S, B control, seed, cell]` exposes the
stored control/seed/cell fields after two strict-LO contractions. -/
theorem b06NestedTaggedDispatch_S_control_seed_cell_spine
    (payload control seed cell nextArgument : Tpl) (history : List Tpl) :
    let continuation :=
      app (app (app s (app B control)) seed) cell
    LOStepsExact 2
      (b06TaggedCallInput s payload continuation nextArgument history)
      (b06TaggedCallInput (app B control) seed cell nextArgument
        (app (app payload continuation) nextArgument :: history)) ∧
    decodeB06TaggedCallInput
      (b06TaggedCallInput (app B control) seed cell nextArgument
        (app (app payload continuation) nextArgument :: history)) =
      some (seed, cell, nextArgument,
        app (app payload continuation) nextArgument :: history) := by
  dsimp only
  let continuation := app (app (app s (app B control)) seed) cell
  have h := b06TaggedCallInput_two_step_explicit_readback
    s payload continuation nextArgument continuation
    (app payload continuation) nextArgument history []
    (app B control) seed cell nextArgument
    (app (app payload continuation) nextArgument :: history)
    (by simp [spineHead])
    (by simp [spineArgs, List.append_assoc])
    (by simp [spineHead, continuation, B])
    (by simpa [spineArgs, continuation, B, List.append_assoc])
  simpa [continuation, b06TaggedCallInput, applyLOArguments,
    B, List.cons_append, List.append_assoc] using h

/-- A `B q` tag dispatches in two strict-LO contractions. The resulting
decoder reads the old continuation as its tag field and preserves the
remaining payload-derived suffix. -/
theorem b06NestedTaggedDispatch_Bq_tag_two_contractions
    (q payload continuation argument : Tpl) (history : List Tpl) :
    LOStepsExact 2
      (b06TaggedCallInput (app B q) payload continuation argument history)
      (b06TaggedCallInput continuation (app q continuation)
        (app payload continuation) argument history) ∧
    decodeB06TaggedCallInput
      (b06TaggedCallInput continuation (app q continuation)
        (app payload continuation) argument history) =
      some (app q continuation, app payload continuation, argument, history) := by
  have h := b06TaggedCallInput_two_step_explicit_readback
    (app B q) payload continuation argument s q continuation
    history
    [app payload continuation, argument]
    continuation (app q continuation) (app payload continuation) argument history
    (by simp [spineHead, B])
    (by simp [spineArgs, B, List.append_assoc])
    (by simp [spineHead])
    (by simp [spineArgs, List.append_assoc])
  simpa [b06TaggedCallInput, applyLOArguments, B, List.cons_append,
    List.append_assoc] using h

/-- A stored `S (B q) cell` tag exposes the `B q` spine and dispatches its
payload after two strict-LO contractions, retaining both old fields. -/
theorem b06NestedTaggedDispatch_S_Bq_tag_two_contractions
    (q cell payload continuation argument : Tpl) (history : List Tpl) :
    let tag := app (app s (app B q)) cell
    LOStepsExact 2
      (b06TaggedCallInput tag payload continuation argument history)
      (b06TaggedCallInput s q continuation (app cell continuation)
        (app payload continuation :: argument :: history)) ∧
    decodeB06TaggedCallInput
      (b06TaggedCallInput s q continuation (app cell continuation)
        (app payload continuation :: argument :: history)) =
      some (q, continuation, app cell continuation,
        app payload continuation :: argument :: history) := by
  dsimp only
  let tag := app (app s (app B q)) cell
  have h := b06TaggedCallInput_two_step_explicit_readback
    tag payload continuation argument (app B q) cell continuation
    history [app payload continuation, argument]
    s q continuation (app cell continuation)
    (app payload continuation :: argument :: history)
    (by simp [spineHead, tag, B])
    (by simp [spineArgs, tag, B, List.append_assoc])
    (by simp [spineHead, B])
    (by simp [spineArgs, B, List.append_assoc])
  simpa [tag, b06TaggedCallInput, applyLOArguments, B,
    List.cons_append, List.append_assoc] using h

/-- Four exact two-step recurrences carry the decoded state
`C(S,A,q,a;H)` back to the same outer calling convention with argument `a`.
The history is explicit, but the theorem is only a local eight-step corridor;
it does not assert that its hypotheses recur indefinitely. -/
theorem b06NestedTaggedDispatch_A_q_eight_contractions
    (seed : Tpl) (history : List Tpl) :
    let q := app B (app B s)
    let r := app B s
    let argument := app (app s (app B q)) seed
    let f := app (app A q) argument
    let g := app (app r argument) f
    LOStepsExact 8
      (b06TaggedCallInput s A q argument history)
      (b06TaggedCallInput s q (app B q) argument
        (app seed f :: app (app q f) (app seed f) ::
          g :: history)) ∧
    decodeB06TaggedCallInput
      (b06TaggedCallInput s q (app B q) argument
        (app seed f :: app (app q f) (app seed f) :: g :: history)) =
      some (q, app B q, argument,
        app seed f :: app (app q f) (app seed f) :: g :: history) := by
  dsimp only
  let q := app B (app B s)
  let r := app B s
  let argument := app (app s (app B q)) seed
  let f := app (app A q) argument
  let g := app (app r argument) f
  -- The first recurrence's actual argument is `argument`; its output
  -- continuation is that same argument and its new argument is `(A q) arg`.
  have h₁ := b06NestedTaggedDispatch_Bq_payload_recurrence r A argument history
  have h₂ := b06NestedTaggedDispatch_S_control_seed_recurrence
    r q seed f history
  have h₃ := b06NestedTaggedDispatch_Bq_tag_recurrence q seed f g history
  have h₄ := b06TaggedCallInput_two_step_explicit_readback
    f (app q f) (app seed f) g B B q
    history [argument, app seed f, app (app q f) (app seed f), g]
    s q (app B q) argument
    (app seed f :: app (app q f) (app seed f) :: g :: history)
    (by simp [f, A, spineHead])
    (by simp [f, r, A, B, spineArgs, List.append_assoc])
    (by simp [spineHead, B])
    (by simp [spineArgs, B, List.append_assoc])
  constructor
  · exact loStepsExact_trans (loStepsExact_trans h₁.1 h₂.1)
      (loStepsExact_trans h₃.1 h₄.1)
  · exact h₄.2

/-- Continue the concrete S-indexed B06 branch through the argument update.
For the original outer index `x=S`, the sixteen-step endpoint has argument
`S (B q) u`; this theorem reaches the exact next decoded state after 22 LO
contractions, uniformly in `seed` and retained history. -/
theorem b06NestedTaggedDispatch_S_Bq_seed_twenty_two_contractions
    (seed : Tpl) (history : List Tpl) :
    let q := app B (app B s)
    let u := app (app s (app B q)) seed
    let v := app (app q (app B q)) u
    let w := app (app q u) v
    let p := app (app B s) (app B q)
    let c := app p u
    let a₀ := app seed c
    let history₁₂ := app (app q u) (app p u) :: app seed v ::
      app (app q v) (app seed v) :: w :: history
    let history₁₆ := a₀ :: app (app q c) a₀ :: history₁₂
    let argument := app (app s (app B q)) u
    LOStepsExact 22
      (b06TaggedCallInput s q (app B q) u history)
      (b06TaggedCallInput s q (app seed argument)
        (app u (app seed argument))
        (app (app q argument) (app seed argument) ::
          app (app q u) argument :: history₁₆)) ∧
    decodeB06TaggedCallInput
      (b06TaggedCallInput s q (app seed argument)
        (app u (app seed argument))
        (app (app q argument) (app seed argument) ::
          app (app q u) argument :: history₁₆)) =
      some (q, app seed argument, app u (app seed argument),
        app (app q argument) (app seed argument) ::
          app (app q u) argument :: history₁₆) := by
  dsimp only
  let q := app B (app B s)
  let u := app (app s (app B q)) seed
  let v := app (app q (app B q)) u
  let w := app (app q u) v
  let p := app (app B s) (app B q)
  let c := app p u
  let a₀ := app seed c
  let history₁₂ := app (app q u) (app p u) :: app seed v ::
    app (app q v) (app seed v) :: w :: history
  let history₁₆ := a₀ :: app (app q c) a₀ :: history₁₂
  let argument := app (app s (app B q)) u
  have h₁₆ := b06NestedTaggedDispatch_S_Bq_seed_sixteen_contractions s seed history
  have h₂₂ := b06NestedTaggedDispatch_S_Bq_seed_argument_update q seed history₁₆
  constructor
  · exact loStepsExact_trans h₁₆.1 h₂₂.1
  · simpa [q, u, v, w, p, c, a₀, history₁₂, history₁₆, argument,
      b06TaggedCallInput] using h₂₂.2

/-- On the concrete seed `B A q`, the 22-step state continues for two more
contractions to the exact `A, q` spine. -/
theorem b06NestedTaggedDispatch_S_Bq_seed_twenty_four_contractions
    (history : List Tpl) :
    let q := app B (app B s)
    let seed := app (tower 1) q
    let u := app (app s (app B q)) seed
    let v := app (app q (app B q)) u
    let w := app (app q u) v
    let p := app (app B s) (app B q)
    let c₀ := app p u
    let a₀ := app seed c₀
    let history₁₂ := app (app q u) (app p u) :: app seed v ::
      app (app q v) (app seed v) :: w :: history
    let history₁₆ := a₀ :: app (app q c₀) a₀ :: history₁₂
    let argument := app (app s (app B q)) u
    let c := app seed argument
    let d := app u c
    let history₂₂ := app (app q argument) c ::
      app (app q u) argument :: history₁₆
    let history₂₄ := d :: app (app q c) d :: history₂₂
    LOStepsExact 24
      (b06TaggedCallInput s q (app B q) u history)
      (b06TaggedCallInput s A q argument history₂₄) ∧
    decodeB06TaggedCallInput
      (b06TaggedCallInput s A q argument history₂₄) =
      some (A, q, argument, history₂₄) := by
  dsimp only
  let q := app B (app B s)
  let seed := app (tower 1) q
  let u := app (app s (app B q)) seed
  let v := app (app q (app B q)) u
  let w := app (app q u) v
  let p := app (app B s) (app B q)
  let c₀ := app p u
  let a₀ := app seed c₀
  let history₁₂ := app (app q u) (app p u) :: app seed v ::
    app (app q v) (app seed v) :: w :: history
  let history₁₆ := a₀ :: app (app q c₀) a₀ :: history₁₂
  let argument := app (app s (app B q)) u
  let c := app seed argument
  let d := app u c
  let history₂₂ := app (app q argument) c ::
    app (app q u) argument :: history₁₆
  let history₂₄ := d :: app (app q c) d :: history₂₂
  have h₂₂ := b06NestedTaggedDispatch_S_Bq_seed_twenty_two_contractions
    seed history
  have h₂₄ := b06NestedTaggedDispatch_tower_seed_next_spine q argument d
    history₂₂
  constructor
  · exact loStepsExact_trans h₂₂.1 h₂₄.1
  · simpa [q, seed, u, v, w, p, c₀, a₀, history₁₂, history₁₆,
      argument, c, d, history₂₂, history₂₄, tower, B,
      b06TaggedCallInput] using h₂₄.2

/-- The first `B A q` seed segment returns after 32 strict-LO contractions
to the same `S, q, B q` control spine with seed advanced from `u` to
`S (B q) u`. This is one exact finite return map; no induction over its
future iterates is asserted. -/
theorem b06NestedTaggedDispatch_S_Bq_seed_thirty_two_contractions
    (history : List Tpl) :
    let q := app B (app B s)
    let seed := app (tower 1) q
    let u := app (app s (app B q)) seed
    let nextSeed := app (app s (app B q)) u
    let v := app (app q (app B q)) u
    let w := app (app q u) v
    let p := app (app B s) (app B q)
    let c₀ := app p u
    let a₀ := app seed c₀
    let history₁₂ := app (app q u) (app p u) :: app seed v ::
      app (app q v) (app seed v) :: w :: history
    let history₁₆ := a₀ :: app (app q c₀) a₀ :: history₁₂
    let argument := app (app s (app B q)) u
    let c := app seed argument
    let d := app u c
    let history₂₂ := app (app q argument) c ::
      app (app q u) argument :: history₁₆
    let history₂₄ := d :: app (app q c) d :: history₂₂
    let f := app (app A q) argument
    let g := app (app (app B s) argument) f
    let history₃₂ := app u f :: app (app q f) (app u f) ::
      g :: history₂₄
    LOStepsExact 32
      (b06TaggedCallInput s q (app B q) u history)
      (b06TaggedCallInput s q (app B q) nextSeed history₃₂) ∧
    decodeB06TaggedCallInput
      (b06TaggedCallInput s q (app B q) nextSeed history₃₂) =
      some (q, app B q, nextSeed, history₃₂) := by
  dsimp only
  let q := app B (app B s)
  let seed := app (tower 1) q
  let u := app (app s (app B q)) seed
  let nextSeed := app (app s (app B q)) u
  let v := app (app q (app B q)) u
  let w := app (app q u) v
  let p := app (app B s) (app B q)
  let c₀ := app p u
  let a₀ := app seed c₀
  let history₁₂ := app (app q u) (app p u) :: app seed v ::
    app (app q v) (app seed v) :: w :: history
  let history₁₆ := a₀ :: app (app q c₀) a₀ :: history₁₂
  let argument := app (app s (app B q)) u
  let c := app seed argument
  let d := app u c
  let history₂₂ := app (app q argument) c ::
    app (app q u) argument :: history₁₆
  let history₂₄ := d :: app (app q c) d :: history₂₂
  let f := app (app A q) argument
  let g := app (app (app B s) argument) f
  let history₃₂ := app u f :: app (app q f) (app u f) ::
    g :: history₂₄
  have h₂₄ := b06NestedTaggedDispatch_S_Bq_seed_twenty_four_contractions
    history
  have h₃₂ := b06NestedTaggedDispatch_A_q_eight_contractions
    u history₂₄
  constructor
  · exact loStepsExact_trans h₂₄.1 h₃₂.1
  · simpa [q, seed, u, nextSeed, v, w, p, c₀, a₀, history₁₂,
      history₁₆, argument, c, d, history₂₂, history₂₄, f, g,
      history₃₂, tower, B, A, b06TaggedCallInput] using h₃₂.2

/-- The twelve-step S-seed return leaves continuation
`((B S)(B q)) seed`, whose exact spine exposes `S, S, B q, seed` on the
next two contractions. -/
theorem b06NestedTaggedDispatch_archive_spine_two_contractions
    (q seed nextArgument : Tpl) (history : List Tpl) :
    let p := app (app B s) (app B q)
    let continuation := app p seed
    LOStepsExact 2
      (b06TaggedCallInput s q continuation nextArgument history)
      (b06TaggedCallInput s s (app B q) seed
        (nextArgument :: app (app q continuation) nextArgument :: history)) ∧
    decodeB06TaggedCallInput
      (b06TaggedCallInput s s (app B q) seed
        (nextArgument :: app (app q continuation) nextArgument :: history)) =
      some (s, app B q, seed,
        nextArgument :: app (app q continuation) nextArgument :: history) := by
  dsimp only
  let p := app (app B s) (app B q)
  let continuation := app p seed
  have h := b06TaggedCallInput_two_step_explicit_readback
    s q continuation nextArgument continuation (app q continuation)
    nextArgument history []
    s s (app B q) seed
    (nextArgument :: app (app q continuation) nextArgument :: history)
    (by simp [spineHead])
    (by simp [spineArgs, p, B, List.append_assoc])
    (by simp [spineHead, continuation, p, B])
    (by simp [spineArgs, continuation, p, B, List.append_assoc])
  simpa [p, continuation, b06TaggedCallInput, applyLOArguments,
    B, List.cons_append, List.append_assoc] using h

/-- Continue the updated seed produced by the first 32-step return. The
generic twelve-step S-seed corridor advances it again, then the archived
continuation spine gives a two-step decoded state at contraction 46. -/
theorem b06NestedTaggedDispatch_S_Bq_seed_forty_six_contractions
    (history : List Tpl) :
    let q := app B (app B s)
    let seed := app (tower 1) q
    let u := app (app s (app B q)) seed
    let firstNextSeed := app (app s (app B q)) u
    let p := app (app B s) (app B q)
    let c₀ := app p u
    let a₀ := app seed c₀
    let v₀ := app (app q (app B q)) u
    let w₀ := app (app q u) v₀
    let history₁₂ := app (app q u) c₀ :: app seed v₀ ::
      app (app q v₀) (app seed v₀) :: w₀ :: history
    let history₁₆ := a₀ :: app (app q c₀) a₀ :: history₁₂
    let c₁ := app seed firstNextSeed
    let d₁ := app u c₁
    let history₂₂ := app (app q firstNextSeed) c₁ ::
      app (app q u) firstNextSeed :: history₁₆
    let history₂₄ := d₁ :: app (app q c₁) d₁ :: history₂₂
    let f₀ := app (app A q) firstNextSeed
    let g₀ := app (app (app B s) firstNextSeed) f₀
    let history₃₂ := app u f₀ :: app (app q f₀) (app u f₀) ::
      g₀ :: history₂₄
    let v₁ := app (app q (app B q)) firstNextSeed
    let w₁ := app (app q firstNextSeed) v₁
    let c := app p firstNextSeed
    let d := app u c
    let history₄₄ := app (app q firstNextSeed) c :: app u v₁ ::
      app (app q v₁) (app u v₁) :: w₁ :: history₃₂
    let history₄₆ := d :: app (app q c) d :: history₄₄
    LOStepsExact 46
      (b06TaggedCallInput s q (app B q) u history)
      (b06TaggedCallInput s s (app B q) firstNextSeed history₄₆) ∧
    decodeB06TaggedCallInput
      (b06TaggedCallInput s s (app B q) firstNextSeed history₄₆) =
      some (s, app B q, firstNextSeed, history₄₆) := by
  dsimp only
  let q := app B (app B s)
  let seed := app (tower 1) q
  let u := app (app s (app B q)) seed
  let firstNextSeed := app (app s (app B q)) u
  let v₀ := app (app q (app B q)) u
  let w₀ := app (app q u) v₀
  let p := app (app B s) (app B q)
  let c₀ := app p u
  let a₀ := app seed c₀
  let history₁₂ := app (app q u) c₀ :: app seed v₀ ::
    app (app q v₀) (app seed v₀) :: w₀ :: history
  let history₁₆ := a₀ :: app (app q c₀) a₀ :: history₁₂
  let c₁ := app seed firstNextSeed
  let d₁ := app u c₁
  let history₂₂ := app (app q firstNextSeed) c₁ ::
    app (app q u) firstNextSeed :: history₁₆
  let history₂₄ := d₁ :: app (app q c₁) d₁ :: history₂₂
  let f₀ := app (app A q) firstNextSeed
  let g₀ := app (app (app B s) firstNextSeed) f₀
  let history₃₂ := app u f₀ :: app (app q f₀) (app u f₀) ::
    g₀ :: history₂₄
  let v₁ := app (app q (app B q)) firstNextSeed
  let w₁ := app (app q firstNextSeed) v₁
  let c := app p firstNextSeed
  let d := app u c
  let history₄₄ := app (app q firstNextSeed) c :: app u v₁ ::
    app (app q v₁) (app u v₁) :: w₁ :: history₃₂
  let history₄₆ := d :: app (app q c) d :: history₄₄
  have h₃₂ := b06NestedTaggedDispatch_S_Bq_seed_thirty_two_contractions
    history
  have h₄₄ := b06NestedTaggedDispatch_S_Bq_seed_twelve_contractions
    s u history₃₂
  have h₄₆ := b06NestedTaggedDispatch_archive_spine_two_contractions
    q firstNextSeed (app u c) history₄₄
  constructor
  · exact loStepsExact_trans h₃₂.1
      (loStepsExact_trans h₄₄.1 h₄₆.1)
  · simpa [q, seed, u, firstNextSeed, v₁, w₁, p, c, d, history₄₄,
      history₃₂, f₀, g₀, c₀, a₀, history₁₂, v₀, w₀, history₁₆,
      c₁, d₁, history₂₂, history₂₄, history₄₆, tower, B, A,
      b06TaggedCallInput] using h₄₆.2

/-- The 46-step state's `S, B q` continuation advances through four more
two-step rules. The updated seed is retained as data in the new continuation
and argument; this is an exact eight-step rule for arbitrary q, seed, and
passive history. -/
theorem b06NestedTaggedDispatch_archived_seed_eight_contractions
    (q seed : Tpl) (history : List Tpl) :
    let nextSeed := app (app s (app B q)) seed
    let nextNextSeed := app (app s (app B q)) nextSeed
    let e := app (app q nextSeed) nextNextSeed
    let continuation := app seed nextNextSeed
    let argument := app nextSeed continuation
    let nextHistory :=
      app (app q nextNextSeed) continuation :: e :: history
    LOStepsExact 8
      (b06TaggedCallInput s s (app B q) nextSeed history)
      (b06TaggedCallInput s q continuation argument nextHistory) ∧
    decodeB06TaggedCallInput
      (b06TaggedCallInput s q continuation argument nextHistory) =
      some (q, continuation, argument, nextHistory) := by
  dsimp only
  let nextSeed := app (app s (app B q)) seed
  let nextNextSeed := app (app s (app B q)) nextSeed
  let e := app (app q nextSeed) nextNextSeed
  let continuation := app seed nextNextSeed
  let argument := app nextSeed continuation
  let nextHistory := app (app q nextNextSeed) continuation :: e :: history
  have h₁ := b06NestedTaggedDispatch_Bq_payload_recurrence q s nextSeed history
  have h₂ := b06NestedTaggedDispatch_S_control_seed_recurrence
    q q seed nextNextSeed history
  have h₃ := b06NestedTaggedDispatch_Bq_tag_recurrence q seed
    nextNextSeed e history
  have h₄ := b06NestedTaggedDispatch_S_Bq_seed_tag_recurrence q nextSeed
    (app q nextNextSeed) (app seed nextNextSeed) e history
  constructor
  · exact loStepsExact_trans (loStepsExact_trans h₁.1 h₂.1)
      (loStepsExact_trans h₃.1 h₄.1)
  · simpa [nextSeed, nextNextSeed, e, continuation, argument,
      nextHistory, b06TaggedCallInput] using h₄.2

/-- Extend the preceding eight-step corridor by decoding the resulting
`S (B q) seed nextNextSeed` continuation. The theorem is uniform in the
displayed q, seed, and passive history. -/
theorem b06NestedTaggedDispatch_archived_seed_ten_contractions
    (q seed : Tpl) (history : List Tpl) :
    let u := app (app s (app B q)) seed
    let nextSeed := app (app s (app B q)) u
    let nextNextSeed := app (app s (app B q)) nextSeed
    let e := app (app q nextSeed) nextNextSeed
    let continuation := app u nextNextSeed
    let argument := app nextSeed continuation
    let history54 := app (app q nextNextSeed) continuation :: e :: history
    let history56 := app (app q continuation) argument :: history54
    LOStepsExact 10
      (b06TaggedCallInput s s (app B q) nextSeed history)
      (b06TaggedCallInput (app B q) seed nextNextSeed argument history56) ∧
    decodeB06TaggedCallInput
      (b06TaggedCallInput (app B q) seed nextNextSeed argument history56) =
      some (seed, nextNextSeed, argument, history56) := by
  dsimp only
  let u := app (app s (app B q)) seed
  let nextSeed := app (app s (app B q)) u
  let nextNextSeed := app (app s (app B q)) nextSeed
  let e := app (app q nextSeed) nextNextSeed
  let continuation := app u nextNextSeed
  let argument := app nextSeed continuation
  let history54 := app (app q nextNextSeed) continuation :: e :: history
  let history56 := app (app q continuation) argument :: history54
  have h₈ := b06NestedTaggedDispatch_archived_seed_eight_contractions
    q u history
  have h₁₀ := b06NestedTaggedDispatch_S_control_seed_cell_spine
    q q seed nextNextSeed argument history54
  constructor
  · exact loStepsExact_trans h₈.1 h₁₀.1
  · simpa [u, nextSeed, nextNextSeed, e, continuation, argument,
      history54, history56, b06TaggedCallInput] using h₁₀.2

/-- The Bq-tag dispatch after the ten-step corridor yields the concrete
step-58 decoder tuple without changing the retained suffix. -/
theorem b06NestedTaggedDispatch_archived_seed_twelve_contractions
    (q seed : Tpl) (history : List Tpl) :
    let u := app (app s (app B q)) seed
    let nextSeed := app (app s (app B q)) u
    let nextNextSeed := app (app s (app B q)) nextSeed
    let e := app (app q nextSeed) nextNextSeed
    let continuation := app u nextNextSeed
    let argument := app nextSeed continuation
    let history54 := app (app q nextNextSeed) continuation :: e :: history
    let history56 := app (app q continuation) argument :: history54
    LOStepsExact 12
      (b06TaggedCallInput s s (app B q) nextSeed history)
      (b06TaggedCallInput nextNextSeed (app q nextNextSeed)
        (app seed nextNextSeed) argument history56) ∧
    decodeB06TaggedCallInput
      (b06TaggedCallInput nextNextSeed (app q nextNextSeed)
        (app seed nextNextSeed) argument history56) =
      some (app q nextNextSeed, app seed nextNextSeed, argument, history56) := by
  dsimp only
  let u := app (app s (app B q)) seed
  let nextSeed := app (app s (app B q)) u
  let nextNextSeed := app (app s (app B q)) nextSeed
  let e := app (app q nextSeed) nextNextSeed
  let continuation := app u nextNextSeed
  let argument := app nextSeed continuation
  let history54 := app (app q nextNextSeed) continuation :: e :: history
  let history56 := app (app q continuation) argument :: history54
  have h₁₀ := b06NestedTaggedDispatch_archived_seed_ten_contractions
    q seed history
  have h₁₂ := b06NestedTaggedDispatch_Bq_tag_two_contractions
    q seed nextNextSeed argument history56
  constructor
  · exact loStepsExact_trans h₁₀.1 h₁₂.1
  · simpa [u, nextSeed, nextNextSeed, e, continuation, argument,
      history54, history56, b06TaggedCallInput] using h₁₂.2

/-- A final two-step readback handles the `S (B q) a` tag produced at step
58. Together with the twelve-step corridor this reaches contraction 60 with
an exact suffix and decoder tuple. -/
theorem b06NestedTaggedDispatch_archived_seed_fourteen_contractions
    (q seed : Tpl) (history : List Tpl) :
    let u := app (app s (app B q)) seed
    let nextSeed := app (app s (app B q)) u
    let nextNextSeed := app (app s (app B q)) nextSeed
    let e := app (app q nextSeed) nextNextSeed
    let continuation := app u nextNextSeed
    let argument := app nextSeed continuation
    let history54 := app (app q nextNextSeed) continuation :: e :: history
    let history56 := app (app q continuation) argument :: history54
    let argument60 := app nextSeed (app seed nextNextSeed)
    let history60 := app (app q nextNextSeed) (app seed nextNextSeed) ::
      argument :: history56
    LOStepsExact 14
      (b06TaggedCallInput s s (app B q) nextSeed history)
      (b06TaggedCallInput s q (app seed nextNextSeed) argument60 history60) ∧
    decodeB06TaggedCallInput
      (b06TaggedCallInput s q (app seed nextNextSeed) argument60 history60) =
      some (q, app seed nextNextSeed, argument60, history60) := by
  dsimp only
  let u := app (app s (app B q)) seed
  let nextSeed := app (app s (app B q)) u
  let nextNextSeed := app (app s (app B q)) nextSeed
  let e := app (app q nextSeed) nextNextSeed
  let continuation := app u nextNextSeed
  let argument := app nextSeed continuation
  let history54 := app (app q nextNextSeed) continuation :: e :: history
  let history56 := app (app q continuation) argument :: history54
  let argument60 := app nextSeed (app seed nextNextSeed)
  let history60 := app (app q nextNextSeed) (app seed nextNextSeed) ::
    argument :: history56
  have h₁₂ := b06NestedTaggedDispatch_archived_seed_twelve_contractions
    q seed history
  have h₁₄ := b06NestedTaggedDispatch_S_Bq_tag_two_contractions
    q nextSeed (app q nextNextSeed) (app seed nextNextSeed) argument history56
  constructor
  · exact loStepsExact_trans h₁₂.1 h₁₄.1
  · simpa [u, nextSeed, nextNextSeed, e, continuation, argument,
      history54, history56, argument60, history60, b06TaggedCallInput] using h₁₄.2

/-- The step-60 continuation is the first tower over `q`, so its next
two-step spine dispatch reaches the `A` tag at contraction 62. -/
theorem b06NestedTaggedDispatch_archived_seed_sixteen_contractions
    (q : Tpl) (history : List Tpl) :
    let seed := app (tower 1) q
    let u := app (app s (app B q)) seed
    let nextSeed := app (app s (app B q)) u
    let nextNextSeed := app (app s (app B q)) nextSeed
    let e := app (app q nextSeed) nextNextSeed
    let continuation := app u nextNextSeed
    let argument := app nextSeed continuation
    let history54 := app (app q nextNextSeed) continuation :: e :: history
    let history56 := app (app q continuation) argument :: history54
    let argument60 := app nextSeed (app seed nextNextSeed)
    let history60 := app (app q nextNextSeed) (app seed nextNextSeed) ::
      argument :: history56
    let continuation60 := app seed nextNextSeed
    let history62 := argument60 ::
      app (app q continuation60) argument60 :: history60
    LOStepsExact 16
      (b06TaggedCallInput s s (app B q) nextSeed history)
      (b06TaggedCallInput s A q nextNextSeed history62) ∧
    decodeB06TaggedCallInput
      (b06TaggedCallInput s A q nextNextSeed history62) =
      some (A, q, nextNextSeed, history62) := by
  dsimp only
  let seed := app (tower 1) q
  let u := app (app s (app B q)) seed
  let nextSeed := app (app s (app B q)) u
  let nextNextSeed := app (app s (app B q)) nextSeed
  let e := app (app q nextSeed) nextNextSeed
  let continuation := app u nextNextSeed
  let argument := app nextSeed continuation
  let history54 := app (app q nextNextSeed) continuation :: e :: history
  let history56 := app (app q continuation) argument :: history54
  let argument60 := app nextSeed (app seed nextNextSeed)
  let history60 := app (app q nextNextSeed) (app seed nextNextSeed) ::
    argument :: history56
  let continuation60 := app seed nextNextSeed
  let history62 := argument60 ::
    app (app q continuation60) argument60 :: history60
  have h₁₄ := b06NestedTaggedDispatch_archived_seed_fourteen_contractions
    q seed history
  have h₁₆ := b06NestedTaggedDispatch_tower_seed_next_spine
    q nextNextSeed argument60 history60
  constructor
  · exact loStepsExact_trans h₁₄.1 h₁₆.1
  · simpa [seed, u, nextSeed, nextNextSeed, e, continuation, argument,
      history54, history56, argument60, history60, continuation60, history62,
      b06TaggedCallInput] using h₁₆.2

/-- The step-62 `A` state enters the existing eight-step `A,q` corridor.
For the concrete tower seed, this extends the route through step 70. -/
theorem b06NestedTaggedDispatch_archived_seed_twenty_four_contractions
    (history : List Tpl) :
    let q := app B (app B s)
    let seed := app (tower 1) q
    let u := app (app s (app B q)) seed
    let a := app (app s (app B q)) u
    let b := app (app s (app B q)) a
    let e := app (app q a) b
    let continuation := app u b
    let argument54 := app a continuation
    let history54 := app (app q b) continuation :: e :: history
    let history56 := app (app q continuation) argument54 :: history54
    let argument60 := app a (app seed b)
    let history60 := app (app q b) (app seed b) :: argument54 :: history56
    let history62 := argument60 :: app (app q (app seed b)) argument60 :: history60
    let f := app (app A q) b
    let r := app B s
    let g := app (app r b) f
    let history70 := app a f :: app (app q f) (app a f) :: g :: history62
    LOStepsExact 24
      (b06TaggedCallInput s s (app B q) a history)
      (b06TaggedCallInput s q (app B q) b history70) ∧
    decodeB06TaggedCallInput
      (b06TaggedCallInput s q (app B q) b history70) =
      some (q, app B q, b, history70) := by
  dsimp only
  let q := app B (app B s)
  let seed := app (tower 1) q
  let u := app (app s (app B q)) seed
  let a := app (app s (app B q)) u
  let b := app (app s (app B q)) a
  let e := app (app q a) b
  let continuation := app u b
  let argument54 := app a continuation
  let history54 := app (app q b) continuation :: e :: history
  let history56 := app (app q continuation) argument54 :: history54
  let argument60 := app a (app seed b)
  let history60 := app (app q b) (app seed b) :: argument54 :: history56
  let history62 := argument60 :: app (app q (app seed b)) argument60 :: history60
  let f := app (app A q) b
  let r := app B s
  let g := app (app r b) f
  let history70 := app a f :: app (app q f) (app a f) :: g :: history62
  have h₁₆ := b06NestedTaggedDispatch_archived_seed_sixteen_contractions
    q history
  have h₂₄ := b06NestedTaggedDispatch_A_q_eight_contractions a history62
  constructor
  · exact loStepsExact_trans h₁₆.1 h₂₄.1
  · simpa [q, seed, u, a, b, e, continuation, argument54, history54,
      history56, argument60, history60, history62, f, r, g, history70,
      b06TaggedCallInput] using h₂₄.2

/-- After the eight-step `A,q` corridor, the `B q` continuation exposes its
payload in two more contractions without changing the accumulated history. -/
theorem b06NestedTaggedDispatch_archived_seed_twenty_six_contractions
    (history : List Tpl) :
    let q := app B (app B s)
    let seed := app (tower 1) q
    let u := app (app s (app B q)) seed
    let a := app (app s (app B q)) u
    let b := app (app s (app B q)) a
    let e := app (app q a) b
    let continuation := app u b
    let argument54 := app a continuation
    let history54 := app (app q b) continuation :: e :: history
    let history56 := app (app q continuation) argument54 :: history54
    let argument60 := app a (app seed b)
    let history60 := app (app q b) (app seed b) :: argument54 :: history56
    let history62 := argument60 :: app (app q (app seed b)) argument60 :: history60
    let f := app (app A q) b
    let r := app B s
    let g := app (app r b) f
    let history70 := app a f :: app (app q f) (app a f) :: g :: history62
    LOStepsExact 26
      (b06TaggedCallInput s s (app B q) a history)
      (b06TaggedCallInput s q b (app (app q (app B q)) b) history70) ∧
    decodeB06TaggedCallInput
      (b06TaggedCallInput s q b (app (app q (app B q)) b) history70) =
      some (q, b, app (app q (app B q)) b, history70) := by
  dsimp only
  let q := app B (app B s)
  let seed := app (tower 1) q
  let u := app (app s (app B q)) seed
  let a := app (app s (app B q)) u
  let b := app (app s (app B q)) a
  let e := app (app q a) b
  let continuation := app u b
  let argument54 := app a continuation
  let history54 := app (app q b) continuation :: e :: history
  let history56 := app (app q continuation) argument54 :: history54
  let argument60 := app a (app seed b)
  let history60 := app (app q b) (app seed b) :: argument54 :: history56
  let history62 := argument60 :: app (app q (app seed b)) argument60 :: history60
  let f := app (app A q) b
  let r := app B s
  let g := app (app r b) f
  let history70 := app a f :: app (app q f) (app a f) :: g :: history62
  have h₂₄ := b06NestedTaggedDispatch_archived_seed_twenty_four_contractions history
  have h₂₆ := b06NestedTaggedDispatch_Bq_payload_recurrence q q b history70
  constructor
  · exact loStepsExact_trans h₂₄.1 h₂₆.1
  · simpa [q, seed, u, a, b, e, continuation, argument54, history54,
      history56, argument60, history60, history62, f, r, g, history70,
      b06TaggedCallInput] using h₂₆.2

/-- If a decoded argument is `S (B q) cell`, its two-step use exposes the
stored `B q, cell` prefix while retaining the history. -/
theorem b06NestedTaggedDispatch_S_control_continuation_spine_two_contractions
    (q cell argument : Tpl) (history : List Tpl) :
    let continuation := app (app s (app B q)) cell
    LOStepsExact 2
      (b06TaggedCallInput s q continuation argument history)
      (b06TaggedCallInput (app B q) cell argument
        (app (app q continuation) argument) history) ∧
    decodeB06TaggedCallInput
      (b06TaggedCallInput (app B q) cell argument
        (app (app q continuation) argument) history) =
      some (cell, argument, app (app q continuation) argument, history) := by
  dsimp only
  let continuation := app (app s (app B q)) cell
  have h := b06TaggedCallInput_two_step_explicit_readback
    s q continuation argument continuation (app q continuation) argument
    history [] (app B q) cell argument
    (app (app q continuation) argument) history
    (by simp [spineHead])
    (by simp [spineArgs, List.append_assoc])
    (by simp [spineHead, continuation, B])
    (by simp [spineArgs, continuation, B, List.append_assoc])
  simpa [continuation, b06TaggedCallInput, applyLOArguments, B,
    List.cons_append, List.append_assoc] using h

/-- If the active tag has the stored spine `S (B q) cell`, two contractions
return to the tagged-call grammar with the exact generated history items. -/
theorem b06NestedTaggedDispatch_S_Bq_cell_tag_two_contractions
    (q cell payload continuation argument : Tpl) (history : List Tpl) :
    let tag := app (app s (app B q)) cell
    LOStepsExact 2
      (b06TaggedCallInput tag payload continuation argument history)
      (b06TaggedCallInput s q continuation (app cell continuation)
        (app payload continuation :: argument :: history)) ∧
    decodeB06TaggedCallInput
      (b06TaggedCallInput s q continuation (app cell continuation)
        (app payload continuation :: argument :: history)) =
      some (q, continuation, app cell continuation,
        app payload continuation :: argument :: history) := by
  dsimp only
  let tag := app (app s (app B q)) cell
  have h := b06TaggedCallInput_two_step_explicit_readback
    tag payload continuation argument (app B q) cell continuation
    history [app payload continuation, argument]
    s q continuation (app cell continuation)
    (app payload continuation :: argument :: history)
    (by simp [tag, spineHead])
    (by simp [tag, spineArgs, B, List.append_assoc])
    (by rfl)
    (by simp [spineArgs, B, app, List.append_assoc])
  simpa [tag, b06TaggedCallInput, applyLOArguments, B,
    List.cons_append, List.append_assoc] using h

/-- If a call's continuation has spine `S S (B q) b`, the next two LO steps
expose that spine as a new decoder state and prepend the two generated terms
to history. -/
theorem b06NestedTaggedDispatch_continuation_four_arg_spine_two_contractions
    (q b continuation argument : Tpl) (history : List Tpl)
    (hhead : spineHead continuation = s)
    (hspine : spineArgs continuation = [s, s, app B q, b]) :
    LOStepsExact 2
      (b06TaggedCallInput s q continuation argument history)
      (b06TaggedCallInput s s (app B q) b
        (argument :: app (app q continuation) argument :: history)) ∧
    decodeB06TaggedCallInput
      (b06TaggedCallInput s s (app B q) b
        (argument :: app (app q continuation) argument :: history)) =
      some (s, app B q, b,
        argument :: app (app q continuation) argument :: history) := by
  have h := b06TaggedCallInput_two_step_explicit_readback
    s q continuation argument continuation (app q continuation) argument
    history [] s s (app B q) b
    (argument :: app (app q continuation) argument :: history)
    (by simp [spineHead])
    (by simp [spineArgs])
    hhead
    (by simp [hspine, B, List.append_assoc])
  have hcontinuation : continuation =
      applyLOArguments s [s, s, app B q, b] := by
    rw [← archiveQueue_spine_reconstruct continuation]
    simp [hhead, hspine]
  simpa [b06TaggedCallInput, applyLOArguments, B, hcontinuation,
    List.cons_append, List.append_assoc] using h

/-- A three-argument continuation spine gives an exact two-step readback for
an S-tagged call. The fourth argument is retained as the first new history
item. -/
theorem b06NestedTaggedDispatch_continuation_three_arg_spine_two_contractions
    (q tag payload continuationArg continuation argument : Tpl)
    (history : List Tpl)
    (hhead : spineHead continuation = s)
    (hspine : spineArgs continuation = [tag, payload, continuationArg]) :
    LOStepsExact 2
      (b06TaggedCallInput s q continuation argument history)
      (b06TaggedCallInput tag payload continuationArg argument
        (app (app q continuation) argument :: history)) ∧
    decodeB06TaggedCallInput
      (b06TaggedCallInput tag payload continuationArg argument
        (app (app q continuation) argument :: history)) =
      some (payload, continuationArg, argument,
        app (app q continuation) argument :: history) := by
  have h := b06TaggedCallInput_two_step_explicit_readback
    s q continuation argument continuation (app q continuation) argument
    history [] tag payload continuationArg argument
    (app (app q continuation) argument :: history)
    (by simp [spineHead])
    (by simp [spineArgs])
    hhead
    (by simp [hspine, List.append_assoc])
  have hcontinuation : continuation =
      applyLOArguments s [tag, payload, continuationArg] := by
    rw [← archiveQueue_spine_reconstruct continuation]
    simp [hhead, hspine]
  simpa [b06TaggedCallInput, applyLOArguments, B, hcontinuation,
    List.cons_append, List.append_assoc] using h

/-- Four exact tagged-call rules make an eight-contraction macro from the
step-84 decoder shape. Its first three transitions preserve history; the
last stored-spine exposure appends the exact next pair. -/
theorem b06NestedTaggedDispatch_S_Bq_stored_spine_eight_contractions
    (q a : Tpl) (history : List Tpl) :
    let b := app (app s (app B q)) a
    let c := app (app s (app B q)) b
    let e := app (app q b) c
    let historyNext := app (app q c) (app a c) :: e :: history
    LOStepsExact 8
      (b06TaggedCallInput s s (app B q) b history)
      (b06TaggedCallInput s q (app a c) (app b (app a c)) historyNext) ∧
    decodeB06TaggedCallInput
      (b06TaggedCallInput s q (app a c) (app b (app a c)) historyNext) =
      some (q, app a c, app b (app a c), historyNext) := by
  dsimp only
  let b := app (app s (app B q)) a
  let c := app (app s (app B q)) b
  let e := app (app q b) c
  let historyNext := app (app q c) (app a c) :: e :: history
  have h₁ := b06NestedTaggedDispatch_Bq_payload_recurrence
    q s b history
  have h₂ := b06NestedTaggedDispatch_S_control_continuation_spine_two_contractions
    q a c history
  have h₃ := b06NestedTaggedDispatch_Bq_tag_recurrence
    q a c e history
  have h₄ := b06NestedTaggedDispatch_S_Bq_cell_tag_two_contractions
    q b (app q c) (app a c) e history
  constructor
  · exact loStepsExact_trans h₁.1
      (loStepsExact_trans h₂.1 (loStepsExact_trans h₃.1 h₄.1))
  · simpa [c, e, historyNext, b06TaggedCallInput] using h₄.2

/-- A Bq-tag followed by an `S(Bq)b` tag gives a four-contraction macro
whose final S-tagged state records the two generated history items. -/
theorem b06NestedTaggedDispatch_Bq_S_Bq_cell_four_contractions
    (q b payload argument : Tpl) (history : List Tpl) :
    let c := app (app s (app B q)) b
    let historyNext := app (app q c) (app payload c) :: argument :: history
    LOStepsExact 4
      (b06TaggedCallInput (app B q) payload c argument history)
      (b06TaggedCallInput s q (app payload c) (app b (app payload c)) historyNext) ∧
    decodeB06TaggedCallInput
      (b06TaggedCallInput s q (app payload c) (app b (app payload c)) historyNext) =
      some (q, app payload c, app b (app payload c), historyNext) := by
  dsimp only
  let c := app (app s (app B q)) b
  let historyNext := app (app q c) (app payload c) :: argument :: history
  have h₁ := b06NestedTaggedDispatch_Bq_tag_recurrence
    q payload c argument history
  have h₂ := b06NestedTaggedDispatch_S_Bq_cell_tag_two_contractions
    q b (app q c) (app payload c) argument history
  constructor
  · exact loStepsExact_trans h₁.1 h₂.1
  · simpa [c, historyNext, b06TaggedCallInput] using h₂.2

/-- Six contractions peel the stored `S(Bq)` layer from a continuation
`(S(Bq) seed)(S(Bq)b)`, then transfer control through the Bq tag. -/
theorem b06NestedTaggedDispatch_S_Bq_seeded_cell_six_contractions
    (q seed b : Tpl) (history : List Tpl) :
    let u := app (app s (app B q)) seed
    let c := app (app s (app B q)) b
    let argument := app b (app u c)
    let historyNext := app (app q c) (app seed c) ::
      argument :: app (app q (app u c)) argument :: history
    LOStepsExact 6
      (b06TaggedCallInput s q (app u c) argument history)
      (b06TaggedCallInput s q (app seed c) (app b (app seed c)) historyNext) ∧
    decodeB06TaggedCallInput
      (b06TaggedCallInput s q (app seed c) (app b (app seed c)) historyNext) =
      some (q, app seed c, app b (app seed c), historyNext) := by
  dsimp only
  let u := app (app s (app B q)) seed
  let c := app (app s (app B q)) b
  let argument := app b (app u c)
  let historyMiddle := app (app q (app u c)) argument :: history
  let historyNext := app (app q c) (app seed c) :: argument :: historyMiddle
  have h₁ := b06NestedTaggedDispatch_continuation_three_arg_spine_two_contractions
    q (app B q) seed c (app u c) argument history
    (by simp [spineHead, u, B])
    (by simp [spineArgs, u, B, List.append_assoc])
  have h₂ := b06NestedTaggedDispatch_Bq_tag_recurrence
    q seed c argument historyMiddle
  have h₃ := b06NestedTaggedDispatch_S_Bq_cell_tag_two_contractions
    q b (app q c) (app seed c) argument historyMiddle
  constructor
  · exact loStepsExact_trans h₁.1 (loStepsExact_trans h₂.1 h₃.1)
  · simpa [u, c, argument, historyMiddle, historyNext,
      b06TaggedCallInput] using h₃.2

/-- The step-72 state feeds the stored-spine continuation rule, yielding the
exact Bq-tagged parser state at step 74 without changing its history. -/
theorem b06NestedTaggedDispatch_archived_seed_twenty_eight_contractions
    (history : List Tpl) :
    let q := app B (app B s)
    let seed := app (tower 1) q
    let u := app (app s (app B q)) seed
    let a := app (app s (app B q)) u
    let b := app (app s (app B q)) a
    let e := app (app q a) b
    let continuation := app u b
    let argument54 := app a continuation
    let history54 := app (app q b) continuation :: e :: history
    let history56 := app (app q continuation) argument54 :: history54
    let argument60 := app a (app seed b)
    let history60 := app (app q b) (app seed b) :: argument54 :: history56
    let history62 := argument60 :: app (app q (app seed b)) argument60 :: history60
    let f := app (app A q) b
    let r := app B s
    let g := app (app r b) f
    let history70 := app a f :: app (app q f) (app a f) :: g :: history62
    let argument72 := app (app q (app B q)) b
    LOStepsExact 28
      (b06TaggedCallInput s s (app B q) a history)
      (b06TaggedCallInput (app B q) a argument72
        (app (app q b) argument72) history70) ∧
    decodeB06TaggedCallInput
      (b06TaggedCallInput (app B q) a argument72
        (app (app q b) argument72) history70) =
      some (a, argument72, app (app q b) argument72, history70) := by
  dsimp only
  let q := app B (app B s)
  let seed := app (tower 1) q
  let u := app (app s (app B q)) seed
  let a := app (app s (app B q)) u
  let b := app (app s (app B q)) a
  let e := app (app q a) b
  let continuation := app u b
  let argument54 := app a continuation
  let history54 := app (app q b) continuation :: e :: history
  let history56 := app (app q continuation) argument54 :: history54
  let argument60 := app a (app seed b)
  let history60 := app (app q b) (app seed b) :: argument54 :: history56
  let history62 := argument60 :: app (app q (app seed b)) argument60 :: history60
  let f := app (app A q) b
  let r := app B s
  let g := app (app r b) f
  let history70 := app a f :: app (app q f) (app a f) :: g :: history62
  let argument72 := app (app q (app B q)) b
  have h₂₆ := b06NestedTaggedDispatch_archived_seed_twenty_six_contractions
    history
  have h₂₈ :=
    b06NestedTaggedDispatch_S_control_continuation_spine_two_contractions
      q a argument72 history70
  constructor
  · exact loStepsExact_trans h₂₆.1 h₂₈.1
  · simpa [q, seed, u, a, b, e, continuation, argument54, history54,
      history56, argument60, history60, history62, f, r, g, history70,
      argument72, b06TaggedCallInput] using h₂₈.2

/-- The step-74 Bq tag dispatches once more, advancing the concrete route to
step 76 while preserving the accumulated history. -/
theorem b06NestedTaggedDispatch_archived_seed_thirty_contractions
    (history : List Tpl) :
    let q := app B (app B s)
    let seed := app (tower 1) q
    let u := app (app s (app B q)) seed
    let a := app (app s (app B q)) u
    let b := app (app s (app B q)) a
    let e := app (app q a) b
    let continuation := app u b
    let argument54 := app a continuation
    let history54 := app (app q b) continuation :: e :: history
    let history56 := app (app q continuation) argument54 :: history54
    let argument60 := app a (app seed b)
    let history60 := app (app q b) (app seed b) :: argument54 :: history56
    let history62 := argument60 :: app (app q (app seed b)) argument60 :: history60
    let f := app (app A q) b
    let r := app B s
    let g := app (app r b) f
    let history70 := app a f :: app (app q f) (app a f) :: g :: history62
    let argument72 := app (app q (app B q)) b
    let argument74 := app (app q b) argument72
    LOStepsExact 30
      (b06TaggedCallInput s s (app B q) a history)
      (b06TaggedCallInput argument72 (app q argument72) (app a argument72)
        argument74 history70) ∧
    decodeB06TaggedCallInput
      (b06TaggedCallInput argument72 (app q argument72) (app a argument72)
        argument74 history70) =
      some (app q argument72, app a argument72, argument74, history70) := by
  dsimp only
  let q := app B (app B s)
  let seed := app (tower 1) q
  let u := app (app s (app B q)) seed
  let a := app (app s (app B q)) u
  let b := app (app s (app B q)) a
  let e := app (app q a) b
  let continuation := app u b
  let argument54 := app a continuation
  let history54 := app (app q b) continuation :: e :: history
  let history56 := app (app q continuation) argument54 :: history54
  let argument60 := app a (app seed b)
  let history60 := app (app q b) (app seed b) :: argument54 :: history56
  let history62 := argument60 :: app (app q (app seed b)) argument60 :: history60
  let f := app (app A q) b
  let r := app B s
  let g := app (app r b) f
  let history70 := app a f :: app (app q f) (app a f) :: g :: history62
  let argument72 := app (app q (app B q)) b
  let argument74 := app (app q b) argument72
  have h₂₈ := b06NestedTaggedDispatch_archived_seed_twenty_eight_contractions
    history
  have h₃₀ := b06NestedTaggedDispatch_Bq_tag_recurrence
    q a argument72 argument74 history70
  constructor
  · exact loStepsExact_trans h₂₈.1 h₃₀.1
  · simpa [q, seed, u, a, b, e, continuation, argument54, history54,
      history56, argument60, history60, history62, f, r, g, history70,
      argument72, argument74, b06TaggedCallInput] using h₃₀.2

/-- A tag with spine `S (B S) (B q) b` exposes the next Bq block. The two
generated applications are prepended to the retained history. -/
theorem b06NestedTaggedDispatch_qBq_seeded_tag_two_contractions
    (a b e : Tpl) (history : List Tpl) :
    let q := app B (app B s)
    let d := app (app q (app B q)) b
    LOStepsExact 2
      (b06TaggedCallInput d (app q d) (app a d) e history)
      (b06TaggedCallInput (app B q) (app (app B s) (app B q))
        b (app a d) (app (app q d) (app a d) :: e :: history)) ∧
    decodeB06TaggedCallInput
      (b06TaggedCallInput (app B q) (app (app B s) (app B q))
        b (app a d) (app (app q d) (app a d) :: e :: history)) =
      some (app (app B s) (app B q), b, app a d,
        app (app q d) (app a d) :: e :: history) := by
  dsimp only
  let q := app B (app B s)
  let d := app (app q (app B q)) b
  have h := b06TaggedCallInput_two_step_explicit_readback
    d (app q d) (app a d) e s (app B s) (app B q)
    history [b, app a d, app (app q d) (app a d), e]
    (app B q) (app (app B s) (app B q)) b (app a d)
    (app (app q d) (app a d) :: e :: history)
    (by simp [d, q, spineHead, B])
    (by simp [d, q, spineArgs, B, List.append_assoc])
    (by rfl)
    (by simp [spineArgs, B, List.append_assoc])
  simpa [b06TaggedCallInput, applyLOArguments, d, q, B,
    List.cons_append, List.append_assoc] using h

/-- Continue the concrete S-seed route for two more contractions. This is a
32-step exact endpoint; it remains a finite route-specific result. -/
theorem b06NestedTaggedDispatch_archived_seed_thirty_two_contractions
    (history : List Tpl) :
    let q := app B (app B s)
    let seed := app (tower 1) q
    let u := app (app s (app B q)) seed
    let a := app (app s (app B q)) u
    let b := app (app s (app B q)) a
    let e := app (app q a) b
    let continuation := app u b
    let argument54 := app a continuation
    let history54 := app (app q b) continuation :: e :: history
    let history56 := app (app q continuation) argument54 :: history54
    let argument60 := app a (app seed b)
    let history60 := app (app q b) (app seed b) :: argument54 :: history56
    let history62 := argument60 :: app (app q (app seed b)) argument60 :: history60
    let f := app (app A q) b
    let r := app B s
    let g := app (app r b) f
    let history70 := app a f :: app (app q f) (app a f) :: g :: history62
    let argument72 := app (app q (app B q)) b
    let argument74 := app (app q b) argument72
    let argument76 := app a argument72
    let history78 := app (app q argument72) argument76 :: argument74 :: history70
    LOStepsExact 32
      (b06TaggedCallInput s s (app B q) a history)
      (b06TaggedCallInput (app B q) (app (app B s) (app B q))
        b argument76 history78) ∧
    decodeB06TaggedCallInput
      (b06TaggedCallInput (app B q) (app (app B s) (app B q))
        b argument76 history78) =
      some (app (app B s) (app B q), b, argument76, history78) := by
  dsimp only
  let q := app B (app B s)
  let seed := app (tower 1) q
  let u := app (app s (app B q)) seed
  let a := app (app s (app B q)) u
  let b := app (app s (app B q)) a
  let e := app (app q a) b
  let continuation := app u b
  let argument54 := app a continuation
  let history54 := app (app q b) continuation :: e :: history
  let history56 := app (app q continuation) argument54 :: history54
  let argument60 := app a (app seed b)
  let history60 := app (app q b) (app seed b) :: argument54 :: history56
  let history62 := argument60 :: app (app q (app seed b)) argument60 :: history60
  let f := app (app A q) b
  let r := app B s
  let g := app (app r b) f
  let history70 := app a f :: app (app q f) (app a f) :: g :: history62
  let argument72 := app (app q (app B q)) b
  let argument74 := app (app q b) argument72
  let argument76 := app a argument72
  let history78 := app (app q argument72) argument76 :: argument74 :: history70
  have h₃₀ := b06NestedTaggedDispatch_archived_seed_thirty_contractions history
  have h₂ := b06NestedTaggedDispatch_qBq_seeded_tag_two_contractions
    a b argument74 history70
  constructor
  · exact loStepsExact_trans h₃₀.1 h₂.1
  · simpa [q, seed, u, a, b, e, continuation, argument54, history54,
      history56, argument60, history60, history62, f, r, g, history70,
      argument72, argument74, argument76, history78,
      b06TaggedCallInput] using h₂.2

/-- Compose the step-78 Bq transition with the stored-spine tag rule. This
reaches the exact step-82 decoded state with two further history entries. -/
theorem b06NestedTaggedDispatch_archived_seed_thirty_six_contractions
    (history : List Tpl) :
    let q := app B (app B s)
    let seed := app (tower 1) q
    let u := app (app s (app B q)) seed
    let a := app (app s (app B q)) u
    let b := app (app s (app B q)) a
    let e := app (app q a) b
    let continuation := app u b
    let argument54 := app a continuation
    let history54 := app (app q b) continuation :: e :: history
    let history56 := app (app q continuation) argument54 :: history54
    let argument60 := app a (app seed b)
    let history60 := app (app q b) (app seed b) :: argument54 :: history56
    let history62 := argument60 :: app (app q (app seed b)) argument60 :: history60
    let f := app (app A q) b
    let r := app B s
    let g := app (app r b) f
    let history70 := app a f :: app (app q f) (app a f) :: g :: history62
    let argument72 := app (app q (app B q)) b
    let argument74 := app (app q b) argument72
    let argument76 := app a argument72
    let history78 := app (app q argument72) argument76 :: argument74 :: history70
    let p := app (app B s) (app B q)
    let continuation80 := app p b
    let history82 := app (app q b) continuation80 :: argument76 :: history78
    LOStepsExact 36
      (b06TaggedCallInput s s (app B q) a history)
      (b06TaggedCallInput s q continuation80 (app a continuation80) history82) ∧
    decodeB06TaggedCallInput
      (b06TaggedCallInput s q continuation80 (app a continuation80) history82) =
      some (q, continuation80, app a continuation80, history82) := by
  dsimp only
  let q := app B (app B s)
  let seed := app (tower 1) q
  let u := app (app s (app B q)) seed
  let a := app (app s (app B q)) u
  let b := app (app s (app B q)) a
  let e := app (app q a) b
  let continuation := app u b
  let argument54 := app a continuation
  let history54 := app (app q b) continuation :: e :: history
  let history56 := app (app q continuation) argument54 :: history54
  let argument60 := app a (app seed b)
  let history60 := app (app q b) (app seed b) :: argument54 :: history56
  let history62 := argument60 :: app (app q (app seed b)) argument60 :: history60
  let f := app (app A q) b
  let r := app B s
  let g := app (app r b) f
  let history70 := app a f :: app (app q f) (app a f) :: g :: history62
  let argument72 := app (app q (app B q)) b
  let argument74 := app (app q b) argument72
  let argument76 := app a argument72
  let history78 := app (app q argument72) argument76 :: argument74 :: history70
  let p := app (app B s) (app B q)
  let continuation80 := app p b
  let history82 := app (app q b) continuation80 :: argument76 :: history78
  have h₃₂ := b06NestedTaggedDispatch_archived_seed_thirty_two_contractions history
  have h₈₀ := b06NestedTaggedDispatch_Bq_tag_recurrence
    q p b argument76 history78
  have h₈₂ := b06NestedTaggedDispatch_S_Bq_cell_tag_two_contractions
    q a (app q b) continuation80 argument76 history78
  constructor
  · exact loStepsExact_trans h₃₂.1 (loStepsExact_trans h₈₀.1 h₈₂.1)
  · simpa [q, seed, u, a, b, e, continuation, argument54, history54,
      history56, argument60, history60, history62, f, r, g, history70,
      argument72, argument74, argument76, history78, p, continuation80,
      history82, b06TaggedCallInput] using h₈₂.2

/-- Continue the concrete route through the stored-spine cycle at steps
84--92. The history update is explicit and the full segment is 46 LO steps
from its step-46 input. -/
theorem b06NestedTaggedDispatch_archived_seed_forty_six_contractions
    (history : List Tpl) :
    let q := app B (app B s)
    let seed := app (tower 1) q
    let u := app (app s (app B q)) seed
    let a := app (app s (app B q)) u
    let b := app (app s (app B q)) a
    let e := app (app q a) b
    let continuation := app u b
    let argument54 := app a continuation
    let history54 := app (app q b) continuation :: e :: history
    let history56 := app (app q continuation) argument54 :: history54
    let argument60 := app a (app seed b)
    let history60 := app (app q b) (app seed b) :: argument54 :: history56
    let history62 := argument60 :: app (app q (app seed b)) argument60 :: history60
    let f := app (app A q) b
    let r := app B s
    let g := app (app r b) f
    let history70 := app a f :: app (app q f) (app a f) :: g :: history62
    let argument72 := app (app q (app B q)) b
    let argument74 := app (app q b) argument72
    let argument76 := app a argument72
    let history78 := app (app q argument72) argument76 :: argument74 :: history70
    let p := app (app B s) (app B q)
    let continuation80 := app p b
    let argument82 := app a continuation80
    let history82 := app (app q b) continuation80 :: argument76 :: history78
    let history84 := argument82 :: app (app q continuation80) argument82 :: history82
    let c := app (app s (app B q)) b
    let e84 := app (app q b) c
    let history92 := app (app q c) (app a c) :: e84 :: history84
    LOStepsExact 46
      (b06TaggedCallInput s s (app B q) a history)
      (b06TaggedCallInput s q (app a c) (app b (app a c)) history92) ∧
    decodeB06TaggedCallInput
      (b06TaggedCallInput s q (app a c) (app b (app a c)) history92) =
      some (q, app a c, app b (app a c), history92) := by
  dsimp only
  let q := app B (app B s)
  let seed := app (tower 1) q
  let u := app (app s (app B q)) seed
  let a := app (app s (app B q)) u
  let b := app (app s (app B q)) a
  let e := app (app q a) b
  let continuation := app u b
  let argument54 := app a continuation
  let history54 := app (app q b) continuation :: e :: history
  let history56 := app (app q continuation) argument54 :: history54
  let argument60 := app a (app seed b)
  let history60 := app (app q b) (app seed b) :: argument54 :: history56
  let history62 := argument60 :: app (app q (app seed b)) argument60 :: history60
  let f := app (app A q) b
  let r := app B s
  let g := app (app r b) f
  let history70 := app a f :: app (app q f) (app a f) :: g :: history62
  let argument72 := app (app q (app B q)) b
  let argument74 := app (app q b) argument72
  let argument76 := app a argument72
  let history78 := app (app q argument72) argument76 :: argument74 :: history70
  let p := app (app B s) (app B q)
  let continuation80 := app p b
  let argument82 := app a continuation80
  let history82 := app (app q b) continuation80 :: argument76 :: history78
  let history84 := argument82 :: app (app q continuation80) argument82 :: history82
  let c := app (app s (app B q)) b
  let e84 := app (app q b) c
  let history92 := app (app q c) (app a c) :: e84 :: history84
  have h₃₆ := b06NestedTaggedDispatch_archived_seed_thirty_six_contractions history
  have h₈₄ := b06NestedTaggedDispatch_continuation_four_arg_spine_two_contractions
    q b continuation80 argument82 history82
    (by simp [continuation80, p, b, q, spineHead, B])
    (by simp [continuation80, p, b, q, spineArgs, B, List.append_assoc])
  have h₉₂ := b06NestedTaggedDispatch_S_Bq_stored_spine_eight_contractions
    q a history84
  constructor
  · exact loStepsExact_trans h₃₆.1 (loStepsExact_trans h₈₄.1 h₉₂.1)
  · simpa [q, seed, u, a, b, e, continuation, argument54, history54,
      history56, argument60, history60, history62, f, r, g, history70,
      argument72, argument74, argument76, history78, p, continuation80,
      argument82, history82, history84, c, e84, history92,
      b06TaggedCallInput] using h₉₂.2

/-- The exact continuation spine at step 92 gives a 48-contraction route
endpoint at step 94. -/
theorem b06NestedTaggedDispatch_archived_seed_forty_eight_contractions
    (history : List Tpl) :
    let q := app B (app B s)
    let seed := app (tower 1) q
    let u := app (app s (app B q)) seed
    let a := app (app s (app B q)) u
    let b := app (app s (app B q)) a
    let e := app (app q a) b
    let continuation := app u b
    let argument54 := app a continuation
    let history54 := app (app q b) continuation :: e :: history
    let history56 := app (app q continuation) argument54 :: history54
    let argument60 := app a (app seed b)
    let history60 := app (app q b) (app seed b) :: argument54 :: history56
    let history62 := argument60 :: app (app q (app seed b)) argument60 :: history60
    let f := app (app A q) b
    let r := app B s
    let g := app (app r b) f
    let history70 := app a f :: app (app q f) (app a f) :: g :: history62
    let argument72 := app (app q (app B q)) b
    let argument74 := app (app q b) argument72
    let argument76 := app a argument72
    let history78 := app (app q argument72) argument76 :: argument74 :: history70
    let p := app (app B s) (app B q)
    let continuation80 := app p b
    let argument82 := app a continuation80
    let history82 := app (app q b) continuation80 :: argument76 :: history78
    let history84 := argument82 :: app (app q continuation80) argument82 :: history82
    let c := app (app s (app B q)) b
    let e84 := app (app q b) c
    let history92 := app (app q c) (app a c) :: e84 :: history84
    let argument94 := app b (app a c)
    let history94 := app (app q (app a c)) argument94 :: history92
    LOStepsExact 48
      (b06TaggedCallInput s s (app B q) a history)
      (b06TaggedCallInput (app B q) u c argument94 history94) ∧
    decodeB06TaggedCallInput
      (b06TaggedCallInput (app B q) u c argument94 history94) =
      some (u, c, argument94, history94) := by
  dsimp only
  let q := app B (app B s)
  let seed := app (tower 1) q
  let u := app (app s (app B q)) seed
  let a := app (app s (app B q)) u
  let b := app (app s (app B q)) a
  let e := app (app q a) b
  let continuation := app u b
  let argument54 := app a continuation
  let history54 := app (app q b) continuation :: e :: history
  let history56 := app (app q continuation) argument54 :: history54
  let argument60 := app a (app seed b)
  let history60 := app (app q b) (app seed b) :: argument54 :: history56
  let history62 := argument60 :: app (app q (app seed b)) argument60 :: history60
  let f := app (app A q) b
  let r := app B s
  let g := app (app r b) f
  let history70 := app a f :: app (app q f) (app a f) :: g :: history62
  let argument72 := app (app q (app B q)) b
  let argument74 := app (app q b) argument72
  let argument76 := app a argument72
  let history78 := app (app q argument72) argument76 :: argument74 :: history70
  let p := app (app B s) (app B q)
  let continuation80 := app p b
  let argument82 := app a continuation80
  let history82 := app (app q b) continuation80 :: argument76 :: history78
  let history84 := argument82 :: app (app q continuation80) argument82 :: history82
  let c := app (app s (app B q)) b
  let e84 := app (app q b) c
  let history92 := app (app q c) (app a c) :: e84 :: history84
  let argument94 := app b (app a c)
  let history94 := app (app q (app a c)) argument94 :: history92
  have h₄₆ := b06NestedTaggedDispatch_archived_seed_forty_six_contractions history
  have h₉₄ := b06NestedTaggedDispatch_continuation_three_arg_spine_two_contractions
    q (app B q) u c (app a c) argument94 history92
    (by simp [spineHead, a, u, B])
    (by simp [spineArgs, a, u, B, List.append_assoc])
  constructor
  · exact loStepsExact_trans h₄₆.1 h₉₄.1
  · simpa [q, seed, u, a, b, e, continuation, argument54, history54,
      history56, argument60, history60, history62, f, r, g, history70,
      argument72, argument74, argument76, history78, p, continuation80,
      argument82, history82, history84, c, e84, history92, argument94,
      history94, b06TaggedCallInput] using h₉₄.2

/-- Compose the four-step Bq/S(Bq)b macro after step 94, giving the exact
52-contraction route endpoint at step 98. -/
theorem b06NestedTaggedDispatch_archived_seed_fifty_two_contractions
    (history : List Tpl) :
    let q := app B (app B s)
    let seed := app (tower 1) q
    let u := app (app s (app B q)) seed
    let a := app (app s (app B q)) u
    let b := app (app s (app B q)) a
    let e := app (app q a) b
    let continuation := app u b
    let argument54 := app a continuation
    let history54 := app (app q b) continuation :: e :: history
    let history56 := app (app q continuation) argument54 :: history54
    let argument60 := app a (app seed b)
    let history60 := app (app q b) (app seed b) :: argument54 :: history56
    let history62 := argument60 :: app (app q (app seed b)) argument60 :: history60
    let f := app (app A q) b
    let r := app B s
    let g := app (app r b) f
    let history70 := app a f :: app (app q f) (app a f) :: g :: history62
    let argument72 := app (app q (app B q)) b
    let argument74 := app (app q b) argument72
    let argument76 := app a argument72
    let history78 := app (app q argument72) argument76 :: argument74 :: history70
    let p := app (app B s) (app B q)
    let continuation80 := app p b
    let argument82 := app a continuation80
    let history82 := app (app q b) continuation80 :: argument76 :: history78
    let history84 := argument82 :: app (app q continuation80) argument82 :: history82
    let c := app (app s (app B q)) b
    let e84 := app (app q b) c
    let history92 := app (app q c) (app a c) :: e84 :: history84
    let argument94 := app b (app a c)
    let history94 := app (app q (app a c)) argument94 :: history92
    let history98 := app (app q c) (app u c) :: argument94 :: history94
    LOStepsExact 52
      (b06TaggedCallInput s s (app B q) a history)
      (b06TaggedCallInput s q (app u c) (app b (app u c)) history98) ∧
    decodeB06TaggedCallInput
      (b06TaggedCallInput s q (app u c) (app b (app u c)) history98) =
      some (q, app u c, app b (app u c), history98) := by
  dsimp only
  let q := app B (app B s)
  let seed := app (tower 1) q
  let u := app (app s (app B q)) seed
  let a := app (app s (app B q)) u
  let b := app (app s (app B q)) a
  let e := app (app q a) b
  let continuation := app u b
  let argument54 := app a continuation
  let history54 := app (app q b) continuation :: e :: history
  let history56 := app (app q continuation) argument54 :: history54
  let argument60 := app a (app seed b)
  let history60 := app (app q b) (app seed b) :: argument54 :: history56
  let history62 := argument60 :: app (app q (app seed b)) argument60 :: history60
  let f := app (app A q) b
  let r := app B s
  let g := app (app r b) f
  let history70 := app a f :: app (app q f) (app a f) :: g :: history62
  let argument72 := app (app q (app B q)) b
  let argument74 := app (app q b) argument72
  let argument76 := app a argument72
  let history78 := app (app q argument72) argument76 :: argument74 :: history70
  let p := app (app B s) (app B q)
  let continuation80 := app p b
  let argument82 := app a continuation80
  let history82 := app (app q b) continuation80 :: argument76 :: history78
  let history84 := argument82 :: app (app q continuation80) argument82 :: history82
  let c := app (app s (app B q)) b
  let e84 := app (app q b) c
  let history92 := app (app q c) (app a c) :: e84 :: history84
  let argument94 := app b (app a c)
  let history94 := app (app q (app a c)) argument94 :: history92
  let history98 := app (app q c) (app u c) :: argument94 :: history94
  have h₄₈ := b06NestedTaggedDispatch_archived_seed_forty_eight_contractions history
  have h₉₈ := b06NestedTaggedDispatch_Bq_S_Bq_cell_four_contractions
    q b u argument94 history94
  constructor
  · exact loStepsExact_trans h₄₈.1 h₉₈.1
  · simpa [q, seed, u, a, b, e, continuation, argument54, history54,
      history56, argument60, history60, history62, f, r, g, history70,
      argument72, argument74, argument76, history78, p, continuation80,
      argument82, history82, history84, c, e84, history92, argument94,
      history94, history98, b06TaggedCallInput] using h₉₈.2

/-- Compose the six-step stored-seed macro after step 98, reaching the exact
58-contraction endpoint at step 104. -/
theorem b06NestedTaggedDispatch_archived_seed_fifty_eight_contractions
    (history : List Tpl) :
    let q := app B (app B s)
    let seed := app (tower 1) q
    let u := app (app s (app B q)) seed
    let a := app (app s (app B q)) u
    let b := app (app s (app B q)) a
    let e := app (app q a) b
    let continuation := app u b
    let argument54 := app a continuation
    let history54 := app (app q b) continuation :: e :: history
    let history56 := app (app q continuation) argument54 :: history54
    let argument60 := app a (app seed b)
    let history60 := app (app q b) (app seed b) :: argument54 :: history56
    let history62 := argument60 :: app (app q (app seed b)) argument60 :: history60
    let f := app (app A q) b
    let r := app B s
    let g := app (app r b) f
    let history70 := app a f :: app (app q f) (app a f) :: g :: history62
    let argument72 := app (app q (app B q)) b
    let argument74 := app (app q b) argument72
    let argument76 := app a argument72
    let history78 := app (app q argument72) argument76 :: argument74 :: history70
    let p := app (app B s) (app B q)
    let continuation80 := app p b
    let argument82 := app a continuation80
    let history82 := app (app q b) continuation80 :: argument76 :: history78
    let history84 := argument82 :: app (app q continuation80) argument82 :: history82
    let c := app (app s (app B q)) b
    let e84 := app (app q b) c
    let history92 := app (app q c) (app a c) :: e84 :: history84
    let argument94 := app b (app a c)
    let history94 := app (app q (app a c)) argument94 :: history92
    let history98 := app (app q c) (app u c) :: argument94 :: history94
    let argument98 := app b (app u c)
    let history100 := app (app q (app u c)) argument98 :: history98
    let history104 := app (app q c) (app seed c) :: argument98 :: history100
    LOStepsExact 58
      (b06TaggedCallInput s s (app B q) a history)
      (b06TaggedCallInput s q (app seed c) (app b (app seed c)) history104) ∧
    decodeB06TaggedCallInput
      (b06TaggedCallInput s q (app seed c) (app b (app seed c)) history104) =
      some (q, app seed c, app b (app seed c), history104) := by
  dsimp only
  let q := app B (app B s)
  let seed := app (tower 1) q
  let u := app (app s (app B q)) seed
  let a := app (app s (app B q)) u
  let b := app (app s (app B q)) a
  let e := app (app q a) b
  let continuation := app u b
  let argument54 := app a continuation
  let history54 := app (app q b) continuation :: e :: history
  let history56 := app (app q continuation) argument54 :: history54
  let argument60 := app a (app seed b)
  let history60 := app (app q b) (app seed b) :: argument54 :: history56
  let history62 := argument60 :: app (app q (app seed b)) argument60 :: history60
  let f := app (app A q) b
  let r := app B s
  let g := app (app r b) f
  let history70 := app a f :: app (app q f) (app a f) :: g :: history62
  let argument72 := app (app q (app B q)) b
  let argument74 := app (app q b) argument72
  let argument76 := app a argument72
  let history78 := app (app q argument72) argument76 :: argument74 :: history70
  let p := app (app B s) (app B q)
  let continuation80 := app p b
  let argument82 := app a continuation80
  let history82 := app (app q b) continuation80 :: argument76 :: history78
  let history84 := argument82 :: app (app q continuation80) argument82 :: history82
  let c := app (app s (app B q)) b
  let e84 := app (app q b) c
  let history92 := app (app q c) (app a c) :: e84 :: history84
  let argument94 := app b (app a c)
  let history94 := app (app q (app a c)) argument94 :: history92
  let history98 := app (app q c) (app u c) :: argument94 :: history94
  let argument98 := app b (app u c)
  let history100 := app (app q (app u c)) argument98 :: history98
  let history104 := app (app q c) (app seed c) :: argument98 :: history100
  have h₅₂ := b06NestedTaggedDispatch_archived_seed_fifty_two_contractions history
  have h₁₀₄ := b06NestedTaggedDispatch_S_Bq_seeded_cell_six_contractions
    q seed b history98
  constructor
  · exact loStepsExact_trans h₅₂.1 h₁₀₄.1
  · simpa [q, seed, u, a, b, e, continuation, argument54, history54,
      history56, argument60, history60, history62, f, r, g, history70,
      argument72, argument74, argument76, history78, p, continuation80,
      argument82, history82, history84, c, e84, history92, argument94,
      history94, history98, argument98, history100, history104,
      b06TaggedCallInput] using h₁₀₄.2

/-- After the step-104 readback, the stored `tower 1` spine yields an exact
two-contraction readback. The previous argument and the newly computed
payload application are both retained in the history. -/
theorem b06NestedTaggedDispatch_archived_seed_step104_to_step106
    (q c argument : Tpl) (history : List Tpl) :
    let seed := app (tower 1) q
    let continuation := app seed c
    let computed := app (app q continuation) argument
    let historyNext := argument :: computed :: history
    LOStepsExact 2
      (b06TaggedCallInput s q continuation argument history)
      (b06TaggedCallInput s A q c historyNext) ∧
    decodeB06TaggedCallInput
      (b06TaggedCallInput s A q c historyNext) =
      some (A, q, c, historyNext) := by
  dsimp only
  let seed := app (tower 1) q
  let continuation := app seed c
  let computed := app (app q continuation) argument
  let historyNext := argument :: computed :: history
  have h := b06TaggedCallInput_two_step_explicit_readback
    s q continuation argument continuation
    (app q continuation) argument history []
    s A q c historyNext
    (by simp [spineHead])
    (by simp [spineArgs, List.append_assoc])
    (by simp [spineHead, continuation, seed, tower, A, B])
    (by simp [spineArgs, continuation, seed, tower, A, B, computed,
      historyNext, List.append_assoc])
  constructor
  · simpa [continuation, seed, tower, A, B, computed, historyNext,
      b06TaggedCallInput, applyLOArguments, List.append_assoc] using h.1
  · exact decodeB06TaggedCallInput_roundtrip s A q c historyNext

/-- Compose the concrete step-46 seed route with the uniform stored-seed
readback, giving the exact 60-contraction endpoint at step 106. -/
theorem b06NestedTaggedDispatch_archived_seed_sixty_contractions
    (history : List Tpl) :
    let q := app B (app B s)
    let seed := app (tower 1) q
    let u := app (app s (app B q)) seed
    let a := app (app s (app B q)) u
    let b := app (app s (app B q)) a
    let continuation := app u b
    let history54 := app (app q b) continuation :: app (app q a) b :: history
    let history56 := app (app q continuation) (app a continuation) :: history54
    let argument60 := app a (app seed b)
    let history60 := app (app q b) (app seed b) :: app a continuation :: history56
    let history62 := argument60 :: app (app q (app seed b)) argument60 :: history60
    let f := app (app A q) b
    let g := app (app (app B s) b) f
    let history70 := app a f :: app (app q f) (app a f) :: g :: history62
    let argument72 := app (app q (app B q)) b
    let argument74 := app (app q b) argument72
    let argument76 := app a argument72
    let history78 := app (app q argument72) argument76 :: argument74 :: history70
    let p := app (app B s) (app B q)
    let continuation80 := app p b
    let argument82 := app a continuation80
    let history82 := app (app q b) continuation80 :: argument76 :: history78
    let history84 := argument82 :: app (app q continuation80) argument82 :: history82
    let c := app (app s (app B q)) b
    let e84 := app (app q b) c
    let history92 := app (app q c) (app a c) :: e84 :: history84
    let argument94 := app b (app a c)
    let history94 := app (app q (app a c)) argument94 :: history92
    let history98 := app (app q c) (app u c) :: argument94 :: history94
    let argument98 := app b (app u c)
    let history100 := app (app q (app u c)) argument98 :: history98
    let history104 := app (app q c) (app seed c) :: argument98 :: history100
    let argument106 := app b (app seed c)
    let history106 := argument106 :: app (app q (app seed c)) argument106 :: history104
    LOStepsExact 60
      (b06TaggedCallInput s s (app B q) a history)
      (b06TaggedCallInput s A q c history106) ∧
    decodeB06TaggedCallInput
      (b06TaggedCallInput s A q c history106) =
      some (A, q, c, history106) := by
  dsimp only
  let q := app B (app B s)
  let seed := app (tower 1) q
  let u := app (app s (app B q)) seed
  let a := app (app s (app B q)) u
  let b := app (app s (app B q)) a
  let continuation := app u b
  let history54 := app (app q b) continuation :: app (app q a) b :: history
  let history56 := app (app q continuation) (app a continuation) :: history54
  let argument60 := app a (app seed b)
  let history60 := app (app q b) (app seed b) :: app a continuation :: history56
  let history62 := argument60 :: app (app q (app seed b)) argument60 :: history60
  let f := app (app A q) b
  let g := app (app (app B s) b) f
  let history70 := app a f :: app (app q f) (app a f) :: g :: history62
  let argument72 := app (app q (app B q)) b
  let argument74 := app (app q b) argument72
  let argument76 := app a argument72
  let history78 := app (app q argument72) argument76 :: argument74 :: history70
  let p := app (app B s) (app B q)
  let continuation80 := app p b
  let argument82 := app a continuation80
  let history82 := app (app q b) continuation80 :: argument76 :: history78
  let history84 := argument82 :: app (app q continuation80) argument82 :: history82
  let c := app (app s (app B q)) b
  let e84 := app (app q b) c
  let history92 := app (app q c) (app a c) :: e84 :: history84
  let argument94 := app b (app a c)
  let history94 := app (app q (app a c)) argument94 :: history92
  let history98 := app (app q c) (app u c) :: argument94 :: history94
  let argument98 := app b (app u c)
  let history100 := app (app q (app u c)) argument98 :: history98
  let history104 := app (app q c) (app seed c) :: argument98 :: history100
  let argument106 := app b (app seed c)
  let history106 := argument106 :: app (app q (app seed c)) argument106 :: history104
  have h₅₈ := b06NestedTaggedDispatch_archived_seed_fifty_eight_contractions history
  have h₁₀₆ := b06NestedTaggedDispatch_archived_seed_step104_to_step106
    q c argument106 history104
  constructor
  · simpa [q, seed, u, a, b, continuation, history54, history56,
      argument60, history60, history62, f, g, history70, argument72,
      argument74, argument76, history78, p, continuation80, argument82,
      history82, history84, c, e84, history92, argument94, history94,
      history98, argument98, history100, history104, argument106,
      history106, b06TaggedCallInput, B, A, tower, applyLOArguments,
      List.append_assoc] using loStepsExact_trans h₅₈.1 h₁₀₆.1
  · exact decodeB06TaggedCallInput_roundtrip s A q c history106

/-- The step-106 readback `(A,q,c)` has an exact two-contraction continuation:
the stored `B(B S)` spine exposes `B S` and the next argument. -/
theorem b06NestedTaggedDispatch_archived_seed_step106_to_step108
    (c : Tpl) (history : List Tpl) :
    let q := app B (app B s)
    let argument := app (app A q) c
    LOStepsExact 2
      (b06TaggedCallInput s A q c history)
      (b06TaggedCallInput s (app B s) c argument history) ∧
    decodeB06TaggedCallInput
      (b06TaggedCallInput s (app B s) c argument history) =
      some (app B s, c, argument, history) := by
  dsimp only
  let q := app B (app B s)
  let argument := app (app A q) c
  have h := b06TaggedCallInput_two_step_explicit_readback
    s A q c q (app A q) c history []
    s (app B s) c argument history
    (by simp [spineHead])
    (by simp [spineArgs, List.append_assoc])
    (by simp [spineHead, q, B])
    (by simp [spineArgs, q, B, A, argument, List.append_assoc])
  constructor
  · simpa [q, argument, b06TaggedCallInput, B, A, applyLOArguments,
      List.append_assoc] using h.1
  · exact decodeB06TaggedCallInput_roundtrip s (app B s) c argument history

/-- If the continuation is the stored cell `S (B q) b`, the step-108
readback exposes its `(B q,b)` spine after two contractions. -/
theorem b06NestedTaggedDispatch_archived_seed_step108_to_step110
    (q b argument : Tpl) (history : List Tpl) :
    let cell := app (app s (app B q)) b
    let nextArgument := app (app (app B s) cell) argument
    LOStepsExact 2
      (b06TaggedCallInput s (app B s) cell argument history)
      (b06TaggedCallInput (app B q) b argument nextArgument history) ∧
    decodeB06TaggedCallInput
      (b06TaggedCallInput (app B q) b argument nextArgument history) =
      some (b, argument, nextArgument, history) := by
  dsimp only
  let cell := app (app s (app B q)) b
  let nextArgument := app (app (app B s) cell) argument
  have h := b06TaggedCallInput_two_step_explicit_readback
    s (app B s) cell argument cell (app (app B s) cell) argument
    history []
    (app B q) b argument nextArgument history
    (by simp [spineHead])
    (by simp [spineArgs, List.append_assoc])
    (by simp [spineHead, cell])
    (by simp [spineArgs, cell, B, nextArgument, List.append_assoc])
  constructor
  · simpa [cell, nextArgument, b06TaggedCallInput, B,
      applyLOArguments, List.append_assoc] using h.1
  · exact decodeB06TaggedCallInput_roundtrip (app B q) b argument nextArgument history

/-- Package the stored-cell exposure and the following Bq dispatch. The
resulting tag is the incoming argument, while both payload applications are
retained as the next decoded fields. -/
theorem b06NestedTaggedDispatch_archived_seed_step108_to_step112
    (q b argument : Tpl) (history : List Tpl) :
    let cell := app (app s (app B q)) b
    let nextArgument := app (app (app B s) cell) argument
    LOStepsExact 4
      (b06TaggedCallInput s (app B s) cell argument history)
      (b06TaggedCallInput argument (app q argument) (app b argument)
        nextArgument history) ∧
    decodeB06TaggedCallInput
      (b06TaggedCallInput argument (app q argument) (app b argument)
        nextArgument history) =
      some (app q argument, app b argument, nextArgument, history) := by
  dsimp only
  let cell := app (app s (app B q)) b
  let nextArgument := app (app (app B s) cell) argument
  have h₁ := b06NestedTaggedDispatch_archived_seed_step108_to_step110
    q b argument history
  have h₂ := b06NestedTaggedDispatch_Bq_tag_recurrence
    q b argument nextArgument history
  constructor
  · simpa [cell, nextArgument] using loStepsExact_trans h₁.1 h₂.1
  · simpa [cell, nextArgument] using h₂.2

/-- A tag with the stored `((A q)c)` spine exposes `(q,Bq,c)` in two
contractions and moves the three untouched frame operands into history. -/
theorem b06NestedTaggedDispatch_Aq_cell_tag_two_contractions
    (q c payload continuation argument : Tpl) (history : List Tpl) :
    let tag := app (app A q) c
    let historyNext := continuation ::
      app payload continuation :: argument :: history
    LOStepsExact 2
      (b06TaggedCallInput tag payload continuation argument history)
      (b06TaggedCallInput s q (app B q) c historyNext) ∧
    decodeB06TaggedCallInput
      (b06TaggedCallInput s q (app B q) c historyNext) =
      some (q, app B q, c, historyNext) := by
  dsimp only
  let tag := app (app A q) c
  let historyNext := continuation ::
    app payload continuation :: argument :: history
  let rest := [c, continuation, app payload continuation, argument]
  have h := b06TaggedCallInput_two_step_explicit_readback
    tag payload continuation argument B B q history rest
    s q (app B q) c historyNext
    (by simp [spineHead, tag, A, B])
    (by simp [spineArgs, tag, A, B, rest, List.append_assoc])
    (by simp [spineHead, B])
    (by simp [spineArgs, B, rest, historyNext, List.append_assoc])
  constructor
  · simpa [tag, historyNext, rest, b06TaggedCallInput, B,
      applyLOArguments, List.append_assoc] using h.1
  · exact decodeB06TaggedCallInput_roundtrip s q (app B q) c historyNext

/-- With continuation `S (B q) b` and argument `(A q)c`, the stored-cell
and A-spine rules compose into a six-contraction readback at `(q,Bq,c)`. -/
theorem b06NestedTaggedDispatch_archived_seed_step108_to_step114
    (q b c : Tpl) (history : List Tpl) :
    let cell := app (app s (app B q)) b
    let argument := app (app A q) c
    let nextArgument := app (app (app B s) cell) argument
    let historyNext := app b argument ::
      app (app q argument) (app b argument) :: nextArgument :: history
    LOStepsExact 6
      (b06TaggedCallInput s (app B s) cell argument history)
      (b06TaggedCallInput s q (app B q) c historyNext) ∧
    decodeB06TaggedCallInput
      (b06TaggedCallInput s q (app B q) c historyNext) =
      some (q, app B q, c, historyNext) := by
  dsimp only
  let cell := app (app s (app B q)) b
  let argument := app (app A q) c
  let nextArgument := app (app (app B s) cell) argument
  let historyNext := app b argument ::
    app (app q argument) (app b argument) :: nextArgument :: history
  have h₁ := b06NestedTaggedDispatch_archived_seed_step108_to_step112
    q b argument history
  have h₂ := b06NestedTaggedDispatch_Aq_cell_tag_two_contractions
    q c (app q argument) (app b argument) nextArgument history
  constructor
  · simpa [cell, argument, nextArgument, historyNext] using
      loStepsExact_trans h₁.1 h₂.1
  · simpa [cell, argument, nextArgument, historyNext] using h₂.2

/-- The nested tag `q (B q)c`, for the fixed `q=B(B S)`, exposes its
four-place S spine in two contractions. The caller continuation becomes the
decoded argument; only the old computed field and argument move to history. -/
theorem b06NestedTaggedDispatch_nested_q_cell_two_contractions
    (c payload continuation argument : Tpl) (history : List Tpl) :
    let q := app B (app B s)
    let tag := app (app q (app B q)) c
    let payloadNext := app (app B s) (app B q)
    let historyNext := app payload continuation :: argument :: history
    LOStepsExact 2
      (b06TaggedCallInput tag payload continuation argument history)
      (b06TaggedCallInput (app B q) payloadNext c continuation historyNext) ∧
    decodeB06TaggedCallInput
      (b06TaggedCallInput (app B q) payloadNext c continuation historyNext) =
      some (payloadNext, c, continuation, historyNext) := by
  dsimp only
  let q := app B (app B s)
  let tag := app (app q (app B q)) c
  let payloadNext := app (app B s) (app B q)
  let historyNext := app payload continuation :: argument :: history
  let rest := [c, continuation, app payload continuation, argument]
  have h := b06TaggedCallInput_two_step_explicit_readback
    tag payload continuation argument s (app B s) (app B q) history rest
    (app B q) payloadNext c continuation historyNext
    (by simp [spineHead, tag, q, B])
    (by simp [spineArgs, tag, q, B, rest, List.append_assoc])
    (by simp [spineHead, B])
    (by simp [spineArgs, B, payloadNext, rest, historyNext,
      List.append_assoc])
  constructor
  · simpa [tag, q, payloadNext, historyNext, rest,
      b06TaggedCallInput, B, applyLOArguments, List.append_assoc] using h.1
  · exact decodeB06TaggedCallInput_roundtrip
      (app B q) payloadNext c continuation historyNext

/-- From the step-114 `(q,Bq,S(Bq)b)` state, four known dispatches compose
into an exact eight-contraction readback through step 122. -/
theorem b06NestedTaggedDispatch_archived_seed_step114_to_step122
    (b c : Tpl) (history : List Tpl) :
    let q := app B (app B s)
    let cell := app (app s (app B q)) b
    let argument116 := app (app q (app B q)) cell
    let argument118 := app (app q cell) argument116
    let continuation120 := app b argument116
    let history122 := app (app q argument116) continuation120 ::
      argument118 :: history
    LOStepsExact 8
      (b06TaggedCallInput s q (app B q) cell history)
      (b06TaggedCallInput (app B q) (app (app B s) (app B q))
        cell continuation120 history122) ∧
    decodeB06TaggedCallInput
      (b06TaggedCallInput (app B q) (app (app B s) (app B q))
        cell continuation120 history122) =
      some (app (app B s) (app B q), cell, continuation120, history122) := by
  dsimp only
  let q := app B (app B s)
  let cell := app (app s (app B q)) b
  let argument116 := app (app q (app B q)) cell
  let argument118 := app (app q cell) argument116
  let continuation120 := app b argument116
  let history122 := app (app q argument116) continuation120 ::
    argument118 :: history
  have h₁ := b06NestedTaggedDispatch_Bq_payload_recurrence
    q q cell history
  have h₂ := b06NestedTaggedDispatch_S_control_continuation_spine_two_contractions
    q b argument116 history
  have h₃ := b06NestedTaggedDispatch_Bq_tag_recurrence
    q b argument116 argument118 history
  have h₄ := b06NestedTaggedDispatch_nested_q_cell_two_contractions
    cell (app q argument116) (app b argument116) argument118 history
  constructor
  · simpa [q, cell, argument116, argument118, continuation120,
      history122, b06TaggedCallInput, B, applyLOArguments, List.append_assoc]
      using loStepsExact_trans h₁.1
        (loStepsExact_trans h₂.1 (loStepsExact_trans h₃.1 h₄.1))
  · simpa [q, cell, argument116, argument118, continuation120,
      history122, b06TaggedCallInput] using h₄.2

/-- A Bq tag over a stored `S(Bq)b` continuation composes the generic Bq
relay and cell-tag recurrence into a four-contraction readback. -/
theorem b06NestedTaggedDispatch_Bq_stored_cell_four_contractions
    (q b payload argument : Tpl) (history : List Tpl) :
    let cell := app (app s (app B q)) b
    let continuationNext := app payload cell
    let historyNext := app (app q cell) continuationNext :: argument :: history
    LOStepsExact 4
      (b06TaggedCallInput (app B q) payload cell argument history)
      (b06TaggedCallInput s q continuationNext (app b continuationNext)
        historyNext) ∧
    decodeB06TaggedCallInput
      (b06TaggedCallInput s q continuationNext (app b continuationNext)
        historyNext) =
      some (q, continuationNext, app b continuationNext, historyNext) := by
  dsimp only
  let cell := app (app s (app B q)) b
  let continuationNext := app payload cell
  let historyNext := app (app q cell) continuationNext :: argument :: history
  have h₁ := b06NestedTaggedDispatch_Bq_tag_recurrence
    q payload cell argument history
  have h₂ := b06NestedTaggedDispatch_S_Bq_cell_tag_two_contractions
    q b (app q cell) continuationNext argument history
  constructor
  · simpa [cell, continuationNext, historyNext] using
      loStepsExact_trans h₁.1 h₂.1
  · simpa [cell, continuationNext, historyNext] using h₂.2

/-- When the Bq relay leaves continuation `(B S)(B q)c`, its exposed
`S S (B q)c` spine composes with the four-step cell macro to reach step 128. -/
theorem b06NestedTaggedDispatch_Bq_stored_cell_continuation_six_contractions
    (q b argument : Tpl) (history : List Tpl) :
    let cell := app (app s (app B q)) b
    let payload := app (app B s) (app B q)
    let continuation := app payload cell
    let nextArgument := app b continuation
    let historyMiddle := app (app q cell) continuation :: argument :: history
    let historyNext := nextArgument ::
      app (app q continuation) nextArgument :: historyMiddle
    LOStepsExact 6
      (b06TaggedCallInput (app B q) payload cell argument history)
      (b06TaggedCallInput s s (app B q) cell historyNext) ∧
    decodeB06TaggedCallInput
      (b06TaggedCallInput s s (app B q) cell historyNext) =
      some (s, app B q, cell, historyNext) := by
  dsimp only
  let cell := app (app s (app B q)) b
  let payload := app (app B s) (app B q)
  let continuation := app payload cell
  let nextArgument := app b continuation
  let historyMiddle := app (app q cell) continuation :: argument :: history
  let historyNext := nextArgument ::
    app (app q continuation) nextArgument :: historyMiddle
  have h₄ := b06NestedTaggedDispatch_Bq_stored_cell_four_contractions
    q b payload argument history
  have h₂ := b06NestedTaggedDispatch_continuation_four_arg_spine_two_contractions
    q cell continuation nextArgument historyMiddle
    (by simp [spineHead, continuation, payload, cell, B])
    (by simp [spineArgs, continuation, payload, cell, B,
      List.append_assoc])
  constructor
  · simpa [cell, payload, continuation, nextArgument, historyMiddle,
      historyNext] using loStepsExact_trans h₄.1 h₂.1
  · simpa [cell, payload, continuation, nextArgument, historyMiddle,
      historyNext] using h₂.2

/-- Four B06 two-step readbacks compose from the step-128 `S,Bq,cell` state
through step 136, preserving the exact two-item history extension. -/
theorem b06NestedTaggedDispatch_archived_seed_step128_to_step136
    (q b : Tpl) (history : List Tpl) :
    let cell := app (app s (app B q)) b
    let argument130 := app (app s (app B q)) cell
    let argument132 := app (app q cell) argument130
    let continuation134 := app b argument130
    let argument136 := app cell continuation134
    let history136 := app (app q argument130) continuation134 ::
      argument132 :: history
    LOStepsExact 8
      (b06TaggedCallInput s s (app B q) cell history)
      (b06TaggedCallInput s q continuation134 argument136 history136) ∧
    decodeB06TaggedCallInput
      (b06TaggedCallInput s q continuation134 argument136 history136) =
      some (q, continuation134, argument136, history136) := by
  dsimp only
  let cell := app (app s (app B q)) b
  let argument130 := app (app s (app B q)) cell
  let argument132 := app (app q cell) argument130
  let continuation134 := app b argument130
  let argument136 := app cell continuation134
  let history136 := app (app q argument130) continuation134 ::
    argument132 :: history
  have h₁ := b06NestedTaggedDispatch_Bq_payload_recurrence
    q s cell history
  have h₂ := b06NestedTaggedDispatch_S_control_continuation_spine_two_contractions
    q b argument130 history
  have h₃ := b06NestedTaggedDispatch_Bq_tag_recurrence
    q b argument130 argument132 history
  have h₄ := b06NestedTaggedDispatch_S_Bq_cell_tag_two_contractions
    q cell (app q argument130) continuation134 argument132 history
  constructor
  · simpa [cell, argument130, argument132, continuation134, argument136,
      history136, b06TaggedCallInput, B, applyLOArguments, List.append_assoc]
      using loStepsExact_trans h₁.1
        (loStepsExact_trans h₂.1 (loStepsExact_trans h₃.1 h₄.1))
  · simpa [cell, argument130, argument132, continuation134, argument136,
      history136, b06TaggedCallInput] using h₄.2

/-- A step-136 call whose stored continuation has the observed `S (B q) a`
shape returns to the tagged-call grammar in two contractions. The readback
shifts the stored `a` and inner argument into the continuation slots and
prepends the computed `(q continuation) argument` to history. -/
theorem b06NestedTaggedDispatch_step136_to_step138
    (q a inner argument : Tpl) (history : List Tpl) :
    let b := app (app s (app B q)) a
    let continuation := app b inner
    let nextHistory := app (app q continuation) argument :: history
    LOStepsExact 2
      (b06TaggedCallInput s q continuation argument history)
      (b06TaggedCallInput (app B q) a inner argument nextHistory) ∧
    decodeB06TaggedCallInput
      (b06TaggedCallInput (app B q) a inner argument nextHistory) =
      some (a, inner, argument, nextHistory) := by
  dsimp only
  let b := app (app s (app B q)) a
  let continuation := app b inner
  let nextHistory := app (app q continuation) argument :: history
  have h := b06TaggedCallInput_two_step_explicit_readback
    s q continuation argument continuation (app q continuation) argument
    history [] (app B q) a inner argument nextHistory
    (by rfl)
    (by simp [spineArgs, List.append_assoc])
    (by simp [continuation, b, spineHead])
    (by simp [continuation, b, nextHistory, spineArgs, spineHead, B,
      List.append_assoc])
  simpa [b06TaggedCallInput, continuation, b, nextHistory, B,
    applyLOArguments] using h

/-- Compose the S-control readback with the Bq-tag recurrence. For a stored
`S (B q) a` continuation, four contractions return a new tagged call whose
fields are `(q inner, a inner, argument)` and whose history is retained. -/
theorem b06NestedTaggedDispatch_step136_to_step140
    (q a inner argument : Tpl) (history : List Tpl) :
    let b := app (app s (app B q)) a
    let continuation := app b inner
    let nextHistory := app (app q continuation) argument :: history
    LOStepsExact 4
      (b06TaggedCallInput s q continuation argument history)
      (b06TaggedCallInput inner (app q inner) (app a inner) argument nextHistory) ∧
    decodeB06TaggedCallInput
      (b06TaggedCallInput inner (app q inner) (app a inner) argument nextHistory) =
      some (app q inner, app a inner, argument, nextHistory) := by
  dsimp only
  let b := app (app s (app B q)) a
  let continuation := app b inner
  let nextHistory := app (app q continuation) argument :: history
  have h₁ := b06NestedTaggedDispatch_step136_to_step138
    q a inner argument history
  have h₂ := b06NestedTaggedDispatch_Bq_tag_recurrence
    q a inner argument nextHistory
  constructor
  · simpa [continuation, nextHistory, b06TaggedCallInput] using
      loStepsExact_trans h₁.1 h₂.1
  · simpa [continuation, nextHistory, b06TaggedCallInput] using h₂.2

/-- When the continuation is `S (B q) seed inner`, the S-control call reads
back to the stored Bq tag in two contractions and records the computed
application as one history item. -/
theorem b06NestedTaggedDispatch_S_Bq_seed_continuation_two_contractions
    (q seed inner argument : Tpl) (history : List Tpl) :
    let continuation := app (app (app s (app B q)) seed) inner
    let nextHistory := app (app q continuation) argument :: history
    LOStepsExact 2
      (b06TaggedCallInput s q continuation argument history)
      (b06TaggedCallInput (app B q) seed inner argument nextHistory) ∧
    decodeB06TaggedCallInput
      (b06TaggedCallInput (app B q) seed inner argument nextHistory) =
      some (seed, inner, argument, nextHistory) := by
  dsimp only
  let continuation := app (app (app s (app B q)) seed) inner
  let nextHistory := app (app q continuation) argument :: history
  have h := b06TaggedCallInput_two_step_explicit_readback
    s q continuation argument continuation (app q continuation) argument
    history [] (app B q) seed inner argument nextHistory
    (by rfl)
    (by simp [spineArgs, List.append_assoc])
    (by simp [continuation, spineHead])
    (by simp [continuation, nextHistory, spineArgs, B,
      List.append_assoc])
  simpa [b06TaggedCallInput, continuation, nextHistory, B,
    applyLOArguments] using h

/-- The tower-one seed `B (T₀ q)` has a four-argument S spine after it is
applied to `inner`. Two S-control contractions expose its `T₀,q` fields and
move the caller's argument pair into history. -/
theorem b06NestedTaggedDispatch_towerOne_continuation_two_contractions
    (q inner argument : Tpl) (history : List Tpl) :
    let seed := app (app B (tower 0)) q
    let continuation := app seed inner
    let computed := app (app q continuation) argument
    let nextHistory := argument :: computed :: history
    LOStepsExact 2
      (b06TaggedCallInput s q continuation argument history)
      (b06TaggedCallInput s (tower 0) q inner nextHistory) ∧
    decodeB06TaggedCallInput
      (b06TaggedCallInput s (tower 0) q inner nextHistory) =
      some (tower 0, q, inner, nextHistory) := by
  dsimp only
  let seed := app (app B (tower 0)) q
  let continuation := app seed inner
  let computed := app (app q continuation) argument
  let nextHistory := argument :: computed :: history
  have h := b06TaggedCallInput_two_step_explicit_readback
    s q continuation argument continuation (app q continuation) argument
    history [] s (tower 0) q inner nextHistory
    (by rfl)
    (by simp [spineArgs, List.append_assoc])
    (by simp [continuation, seed, spineHead, B])
    (by simp [continuation, seed, computed, nextHistory, spineArgs,
      spineHead, B, List.append_assoc])
  simpa [b06TaggedCallInput, continuation, seed, computed, nextHistory,
    B, applyLOArguments] using h

/-- The concrete B(BS) control exposes its stored `BS` payload and returns
the same inner argument as continuation in two S contractions. -/
theorem b06NestedTaggedDispatch_B_BS_control_two_contractions
    (inner : Tpl) (history : List Tpl) :
    let q := app B (app B s)
    let computed := app (app (tower 0) q) inner
    LOStepsExact 2
      (b06TaggedCallInput s (tower 0) q inner history)
      (b06TaggedCallInput s (app B s) inner computed history) ∧
    decodeB06TaggedCallInput
      (b06TaggedCallInput s (app B s) inner computed history) =
      some (app B s, inner, computed, history) := by
  dsimp only
  let q := app B (app B s)
  let computed := app (app (tower 0) q) inner
  have h := b06TaggedCallInput_two_step_explicit_readback
    s (tower 0) q inner q (app (tower 0) q) inner
    history [] s (app B s) inner computed history
    (by rfl)
    (by simp [spineArgs, B, List.append_assoc])
    (by simp [spineHead, q, B])
    (by simp [spineArgs, q, computed, B, List.append_assoc])
  simpa [b06TaggedCallInput, q, computed, B, applyLOArguments] using h

/-- Compose the observed step-140 spine shape through the tower-one seed
readback and the concrete B(BS) control split. Eighteen contractions reach a
new exact tagged state with payload `BS`; the formula records every history
item in insertion order. -/
theorem b06NestedTaggedDispatch_step140_to_step158
    (cell argument : Tpl) (history : List Tpl) :
    let q := app B (app B s)
    let seed := app (app B (tower 0)) q
    let stored := app (app s (app B q)) seed
    let tag := app (app s (app B q)) cell
    let payload := app q tag
    let continuation := app (app (app s (app B q)) stored) tag
    let argument142 := app cell continuation
    let history142 := app payload continuation :: argument :: history
    let history146 := app (app q continuation) argument142 :: history142
    let seedTag := app seed tag
    let storedTag := app stored tag
    let argument148 := app cell storedTag
    let history148 := app (app q tag) storedTag :: argument142 :: history146
    let history150 := app (app q storedTag) argument148 :: history148
    let argument154 := app cell seedTag
    let history154 := app (app q tag) seedTag :: argument148 :: history150
    let computed156 := app (app q seedTag) argument154
    let history156 := argument154 :: computed156 :: history154
    let computed158 := app (app (tower 0) q) tag
    LOStepsExact 18
      (b06TaggedCallInput tag payload continuation argument history)
      (b06TaggedCallInput s (app B s) tag computed158 history156) ∧
    decodeB06TaggedCallInput
      (b06TaggedCallInput s (app B s) tag computed158 history156) =
      some (app B s, tag, computed158, history156) := by
  dsimp only
  let q := app B (app B s)
  let seed := app (app B (tower 0)) q
  let stored := app (app s (app B q)) seed
  let tag := app (app s (app B q)) cell
  let payload := app q tag
  let continuation := app (app (app s (app B q)) stored) tag
  let argument142 := app cell continuation
  let history142 := app payload continuation :: argument :: history
  let history146 := app (app q continuation) argument142 :: history142
  let seedTag := app seed tag
  let storedTag := app stored tag
  let argument148 := app cell storedTag
  let history148 := app (app q tag) storedTag :: argument142 :: history146
  let history150 := app (app q storedTag) argument148 :: history148
  let argument154 := app cell seedTag
  let history154 := app (app q tag) seedTag :: argument148 :: history150
  let computed156 := app (app q seedTag) argument154
  let history156 := argument154 :: computed156 :: history154
  let computed158 := app (app (tower 0) q) tag
  have h₁ := b06NestedTaggedDispatch_S_Bq_seed_tag_recurrence
    q cell payload continuation argument history
  have h₂ := b06NestedTaggedDispatch_step136_to_step140
    q stored tag argument142 history142
  have h₃ := b06NestedTaggedDispatch_S_Bq_seed_tag_recurrence
    q cell (app q tag) storedTag argument142 history146
  have h₄ := b06NestedTaggedDispatch_S_Bq_seed_continuation_two_contractions
    q seed tag argument148 history148
  have h₅ := b06NestedTaggedDispatch_Bq_tag_recurrence
    q seed tag argument148 history150
  have h₆ := b06NestedTaggedDispatch_S_Bq_seed_tag_recurrence
    q cell (app q tag) seedTag argument148 history150
  have h₇ := b06NestedTaggedDispatch_towerOne_continuation_two_contractions
    q tag argument154 history154
  have h₈ := b06NestedTaggedDispatch_B_BS_control_two_contractions
    tag history156
  constructor
  · simpa [q, seed, stored, tag, payload, continuation, argument142,
      history142, history146, seedTag, storedTag, argument148,
      history148, history150, argument154, history154, computed156,
      history156, computed158, b06TaggedCallInput,
      B, applyLOArguments, List.append_assoc] using
      loStepsExact_trans h₁.1 (loStepsExact_trans h₂.1
        (loStepsExact_trans h₃.1 (loStepsExact_trans h₄.1
          (loStepsExact_trans h₅.1 (loStepsExact_trans h₆.1
            (loStepsExact_trans h₇.1 h₈.1))))))
  · simpa [q, seed, stored, tag, payload, continuation, argument142,
      history142, history146, seedTag, storedTag, argument148,
      history148, history150, argument154, history154, computed156,
      history156, computed158, b06TaggedCallInput,
      B, applyLOArguments] using h₈.2

/-- If a decoded continuation itself has one leading B layer, the generic
two-step B06 call reduction returns another decoded call state and retains
the full existing history. -/
theorem b06CallInput_B_continuation_reenters (payload control argument : Tpl)
    (history : List Tpl) :
    LOStepsExact 2
      (b06CallInput payload (app B control) argument history)
      (b06CallInput control argument
        (app (app payload (app B control)) argument) history) := by
  have h := b06CallInput_two_step payload (app B control) argument history
  simpa [b06CallInput, B, applyLOArguments, List.cons_append,
    List.append_assoc] using h

/-- A continuation `T₁ control = B A control` exposes a call state with
payload `A`, continuation `control`, and the old argument, while retaining
the computed result as the first history item. -/
theorem b06CallInput_towerOne_continuation_reenters (payload control argument : Tpl)
    (history : List Tpl) :
    LOStepsExact 2
      (b06CallInput payload (app (tower 1) control) argument history)
      (b06CallInput (tower 0) control argument
        (app (app payload (app (tower 1) control)) argument :: history)) := by
  have h := b06CallInput_two_step payload (app (tower 1) control)
    argument history
  simpa [b06CallInput, B, tower, A, applyLOArguments,
    List.cons_append, List.append_assoc] using h

/-- From the step-158 S-tagged frame, expose the stored `S (B q) cell`
continuation, follow the Bq recurrence, and read back the resulting `A q`
tag. Six contractions produce a new call with payload `q`, continuation
`B q`, and the exact three-item history extension. -/
theorem b06NestedTaggedDispatch_step158_to_step164
    (q cell : Tpl) (history : List Tpl) :
    let tag := app (app s (app B q)) cell
    let computed := app (app (tower 0) q) tag
    let argument160 := app (app (app B s) tag) computed
    let payload162 := app q computed
    let continuation162 := app cell computed
    let history164 := continuation162 ::
      app payload162 continuation162 :: argument160 :: history
    LOStepsExact 6
      (b06TaggedCallInput s (app B s) tag computed history)
      (b06TaggedCallInput s q (app B q) tag history164) ∧
    decodeB06TaggedCallInput
      (b06TaggedCallInput s q (app B q) tag history164) =
      some (q, app B q, tag, history164) := by
  dsimp only
  let tag := app (app s (app B q)) cell
  let computed := app (app (tower 0) q) tag
  let argument160 := app (app (app B s) tag) computed
  let payload162 := app q computed
  let continuation162 := app cell computed
  let history164 := continuation162 ::
    app payload162 continuation162 :: argument160 :: history
  have h160 := b06TaggedCallInput_two_step_explicit_readback
    s (app B s) tag computed tag (app (app B s) tag) computed
    history [] (app B q) cell computed argument160
    history
    (by simp [spineHead])
    (by simp [spineArgs, B, List.append_assoc])
    (by simp [spineHead, tag, B])
    (by simp [spineArgs, tag, B, argument160, List.append_assoc])
  have h162 := b06NestedTaggedDispatch_Bq_tag_recurrence
    q cell computed argument160 history
  have h164 := b06NestedTaggedDispatch_Aq_cell_tag_two_contractions
    q tag payload162 continuation162 argument160 history
  constructor
  · simpa [tag, computed, argument160, payload162, continuation162,
      history164, b06TaggedCallInput, B, A, tower, applyLOArguments,
      List.append_assoc] using
      loStepsExact_trans h160.1 (loStepsExact_trans h162.1 h164.1)
  · simpa [tag, computed, argument160, payload162, continuation162,
      history164, b06TaggedCallInput, B, A, tower, applyLOArguments,
      List.append_assoc] using h164.2

/-- A call with payload `q`, continuation `B q`, and argument `S (B q) cell`
returns in six contractions to a call whose tag is the old argument. The
intermediate nested-q readback and both generated applications are explicit;
the existing history is unchanged. -/
theorem b06NestedTaggedDispatch_Bq_cell_return_six_contractions
    (q cell : Tpl) (history : List Tpl) :
    let tag := app (app s (app B q)) cell
    let argument166 := app (app q (app B q)) tag
    let argument168 := app (app q tag) argument166
    let payload170 := app q argument166
    let continuation170 := app cell argument166
    LOStepsExact 6
      (b06TaggedCallInput s q (app B q) tag history)
      (b06TaggedCallInput argument166 payload170 continuation170
        argument168 history) ∧
    decodeB06TaggedCallInput
      (b06TaggedCallInput argument166 payload170 continuation170
        argument168 history) =
      some (payload170, continuation170, argument168, history) := by
  dsimp only
  let tag := app (app s (app B q)) cell
  let argument166 := app (app q (app B q)) tag
  let argument168 := app (app q tag) argument166
  let payload170 := app q argument166
  let continuation170 := app cell argument166
  have h166 := b06TaggedCallInput_two_step_explicit_readback
    s q (app B q) tag (app B q) (app q (app B q)) tag history []
    s q tag argument166 history
    (by simp [spineHead])
    (by simp [spineArgs, B, List.append_assoc])
    (by simp [spineHead, B])
    (by simp [spineArgs, B, argument166, tag, List.append_assoc])
  have h168 := b06TaggedCallInput_two_step_explicit_readback
    s q tag argument166 tag (app q tag) argument166 history []
    (app B q) cell argument166 argument168 history
    (by simp [spineHead])
    (by simp [spineArgs, List.append_assoc])
    (by simp [spineHead, tag, B])
    (by simp [spineArgs, tag, B, argument168, List.append_assoc])
  have h170 := b06NestedTaggedDispatch_Bq_tag_recurrence
    q cell argument166 argument168 history
  constructor
  · simpa [tag, argument166, argument168, payload170, continuation170,
      b06TaggedCallInput, B, applyLOArguments, List.append_assoc] using
      loStepsExact_trans h166.1 (loStepsExact_trans h168.1 h170.1)
  · simpa [tag, argument166, argument168, payload170, continuation170,
      b06TaggedCallInput, B, applyLOArguments, List.append_assoc] using h170.2

/-- For the concrete control q = B(BS), the step-170 nested tag exposes a
`(BS)(Bq)` payload in two contractions. Three existing local readbacks then
re-enter the stored-spine macro, which advances eight more contractions.
The resulting 16-step segment carries the full history and appends exactly
four entries. -/
theorem b06NestedTaggedDispatch_step170_to_step186
    (cell : Tpl) (history : List Tpl) :
    let q := app B (app B s)
    let tag := app (app s (app B q)) cell
    let argument166 := app (app q (app B q)) tag
    let argument168 := app (app q tag) argument166
    let payload170 := app q argument166
    let continuation170 := app cell argument166
    let history172 := app payload170 continuation170 :: argument168 :: history
    let payload172 := app (app B s) (app B q)
    let payload174 := app q tag
    let continuation174 := app payload172 tag
    let history176 := app payload174 continuation174 ::
      continuation170 :: history172
    let argument176 := app cell continuation174
    let history178 := argument176 ::
      app (app q continuation174) argument176 :: history176
    let c178 := app (app s (app B q)) tag
    let e178 := app (app q tag) c178
    let payload186 := app cell c178
    let argument186 := app tag payload186
    let history186 := app (app q c178) payload186 :: e178 :: history178
    LOStepsExact 16
      (b06TaggedCallInput argument166 payload170 continuation170
        argument168 history)
      (b06TaggedCallInput s q payload186 argument186 history186) ∧
    decodeB06TaggedCallInput
      (b06TaggedCallInput s q payload186 argument186 history186) =
      some (q, payload186, argument186, history186) := by
  dsimp only
  let q := app B (app B s)
  let tag := app (app s (app B q)) cell
  let argument166 := app (app q (app B q)) tag
  let argument168 := app (app q tag) argument166
  let payload170 := app q argument166
  let continuation170 := app cell argument166
  let history172 := app payload170 continuation170 :: argument168 :: history
  let payload172 := app (app B s) (app B q)
  let payload174 := app q tag
  let continuation174 := app payload172 tag
  let history176 := app payload174 continuation174 ::
    continuation170 :: history172
  let argument176 := app cell continuation174
  let history178 := argument176 ::
    app (app q continuation174) argument176 :: history176
  let c178 := app (app s (app B q)) tag
  let e178 := app (app q tag) c178
  let payload186 := app cell c178
  let argument186 := app tag payload186
  have h172 := b06TaggedCallInput_two_step_explicit_readback
    argument166 payload170 continuation170 argument168
    s (app B s) (app B q) history [tag, continuation170,
      app payload170 continuation170, argument168]
    (app B q) payload172 tag continuation170 history172
    (by simp [spineHead, argument166, tag, q, B])
    (by simp [spineArgs, argument166, tag, q, B, List.append_assoc])
    (by simp [spineHead, B])
    (by simp [spineArgs, B, payload172, tag, history172,
      List.append_assoc])
  have h174 := b06NestedTaggedDispatch_Bq_tag_recurrence
    q payload172 tag continuation170 history172
  have h176 := b06NestedTaggedDispatch_S_Bq_cell_tag_two_contractions
    q cell payload174 continuation174 continuation170 history172
  have h178 := b06NestedTaggedDispatch_continuation_four_arg_spine_two_contractions
    q tag continuation174 argument176 history176
    (by simp [spineHead, continuation174, payload172, B])
    (by simp [spineArgs, continuation174, payload172, B, List.append_assoc])
  have h186 := b06NestedTaggedDispatch_S_Bq_stored_spine_eight_contractions
    q cell history178
  constructor
  · simpa [q, tag, argument166, argument168, payload170, continuation170,
      history172, payload172, payload174, continuation174, history176,
      argument176, history178, c178, e178, payload186, argument186,
      b06TaggedCallInput, B, applyLOArguments, List.append_assoc] using
      loStepsExact_trans h172.1 (loStepsExact_trans h174.1
        (loStepsExact_trans h176.1
          (loStepsExact_trans h178.1 h186.1)))
  · simpa [q, tag, argument166, argument168, payload170, continuation170,
      history172, payload172, payload174, continuation174, history176,
      argument176, history178, c178, e178, payload186, argument186,
      b06TaggedCallInput, B, applyLOArguments, List.append_assoc] using h186.2

/-- A six-contraction cell-spine return that is uniform in the payload,
history, and the two successive stored cells. It peels one `S(Bq)` layer
from the call continuation while retaining the fixed tail cell. -/
theorem b06NestedTaggedDispatch_S_Bq_cell_ladder_six_contractions
    (q cell tailCell argument : Tpl) (history : List Tpl) :
    let cellTag := app (app s (app B q)) cell
    let tail := app (app s (app B q)) tailCell
    let continuation := app cellTag tail
    let firstHistory := app (app q continuation) argument :: history
    let continuedCell := app cell tail
    let argumentNext := app tailCell continuedCell
    let historyNext := app (app q tail) continuedCell ::
      argument :: firstHistory
    LOStepsExact 6
      (b06TaggedCallInput s q continuation argument history)
      (b06TaggedCallInput s q continuedCell argumentNext historyNext) ∧
    decodeB06TaggedCallInput
      (b06TaggedCallInput s q continuedCell argumentNext historyNext) =
      some (q, continuedCell, argumentNext, historyNext) := by
  dsimp only
  let cellTag := app (app s (app B q)) cell
  let tail := app (app s (app B q)) tailCell
  let continuation := app cellTag tail
  let firstHistory := app (app q continuation) argument :: history
  let continuedCell := app cell tail
  let argumentNext := app tailCell continuedCell
  let historyNext := app (app q tail) continuedCell ::
    argument :: firstHistory
  have h₁ := b06NestedTaggedDispatch_continuation_three_arg_spine_two_contractions
    q (app B q) cell tail continuation argument history
    (by simp [spineHead, continuation, cellTag, tail, B])
    (by simp [spineArgs, continuation, cellTag, tail, B, List.append_assoc])
  have h₂ := b06NestedTaggedDispatch_Bq_tag_recurrence
    q cell tail argument firstHistory
  have h₃ := b06NestedTaggedDispatch_S_Bq_cell_tag_two_contractions
    q tailCell (app q tail) (app cell tail) argument firstHistory
  constructor
  · simpa [cellTag, tail, continuation, firstHistory, continuedCell,
      argumentNext, historyNext, b06TaggedCallInput, B,
      applyLOArguments, List.append_assoc] using
      loStepsExact_trans h₁.1 (loStepsExact_trans h₂.1 h₃.1)
  · simpa [cellTag, tail, continuation, firstHistory, continuedCell,
      argumentNext, historyNext, b06TaggedCallInput, B,
      applyLOArguments, List.append_assoc] using h₃.2

/-- A finite stack of stored `S (B q)` cells, with its outermost cell first. -/
def b06CellNest (q : Tpl) : Nat → Tpl → Tpl
  | 0, base => base
  | n + 1, base => app (app s (app B q)) (b06CellNest q n base)

theorem b06CellNest_add (q : Tpl) (outer inner : Nat) (base : Tpl) :
    b06CellNest q (outer + inner) base =
      b06CellNest q outer (b06CellNest q inner base) := by
  induction outer with
  | zero => simp [b06CellNest]
  | succ outer ih =>
      simp [b06CellNest, Nat.succ_add, ih]

theorem b06CellNest_add_two (q : Tpl) (depth : Nat) (base : Tpl) :
    b06CellNest q (depth + 2) base =
      app (app s (app B q))
        (app (app s (app B q)) (b06CellNest q depth base)) := by
  rw [show depth + 2 = 2 + depth by omega, b06CellNest_add]
  rfl

#print axioms b06CellNest_add
#print axioms b06CellNest_add_two

/-- The step-234 active frame with three stored `S(Bq)` layers above the
depth-indexed seed nest. -/
def b06Step234Frame (depth : Nat) (history : List Tpl) : Tpl :=
  let q := app B (app B s)
  let seed := app (app B (tower 0)) q
  let cell := app (app s (app B q))
  b06TaggedCallInput s s (app B q)
    (cell (cell (cell (b06CellNest q depth seed)))) history

/-- The argument and history after peeling `depth` stored cells by the
six-contraction ladder. -/
def b06CellLadderRunData (q base tailCell : Tpl) :
    Nat → Tpl → List Tpl → Tpl × List Tpl
  | 0, argument, history => (argument, history)
  | n + 1, argument, history =>
      let tail := app (app s (app B q)) tailCell
      let continuation := app (b06CellNest q (n + 1) base) tail
      let continuationNext := app (b06CellNest q n base) tail
      let argumentNext := app tailCell continuationNext
      let historyNext :=
        app (app q tail) continuationNext :: argument ::
          app (app q continuation) argument :: history
      b06CellLadderRunData q base tailCell n argumentNext historyNext

/-- Each peeled `S(Bq)` cell contributes exactly three entries to the
retained history, independent of the payload and existing archive. -/
theorem b06CellLadderRunData_history_length (q base tailCell : Tpl)
    (depth : Nat) (argument : Tpl) (history : List Tpl) :
    (b06CellLadderRunData q base tailCell depth argument history).2.length =
      history.length + 3 * depth := by
  induction depth generalizing argument history with
  | zero => simp [b06CellLadderRunData]
  | succ depth ih =>
      simp [b06CellLadderRunData, ih, Nat.mul_succ, Nat.add_assoc,
        Nat.add_left_comm, Nat.add_comm]

/-- The cell ladder only prepends generated entries: the caller's original
history remains an unchanged suffix of the returned archive. -/
theorem b06CellLadderRunData_appends_history (q base tailCell : Tpl)
    (depth : Nat) (argument : Tpl) (history : List Tpl) :
    ∃ archivedPrefix : List Tpl,
      (b06CellLadderRunData q base tailCell depth argument history).2 =
        archivedPrefix ++ history ∧ archivedPrefix.length = 3 * depth := by
  induction depth generalizing argument history with
  | zero => exact ⟨[], by simp [b06CellLadderRunData], by simp⟩
  | succ depth ih =>
      let tail := app (app s (app B q)) tailCell
      let continuation := app (b06CellNest q (depth + 1) base) tail
      let continuationNext := app (b06CellNest q depth base) tail
      let argumentNext := app tailCell continuationNext
      let e₁ := app (app q tail) continuationNext
      let e₂ := argument
      let e₃ := app (app q continuation) argument
      let historyNext := e₁ :: e₂ :: e₃ :: history
      obtain ⟨archivedPrefix, hRun, hLen⟩ := ih argumentNext historyNext
      refine ⟨archivedPrefix ++ [e₁, e₂, e₃], ?_, ?_⟩
      · simpa [b06CellLadderRunData, tail, continuation, continuationNext,
          argumentNext, e₁, e₂, e₃, historyNext, List.append_assoc] using hRun
      · simp [hLen, Nat.mul_succ]

/-- With its starting argument fixed, the cell ladder generates the same
archive prefix for every caller history. The old suffix is carried but never
consulted by this recursive update. -/
theorem b06CellLadderRunData_prefix_independent (q base tailCell : Tpl)
    (depth : Nat) (argument : Tpl) (history₁ history₂ : List Tpl) :
    ∃ archivedPrefix : List Tpl,
      (b06CellLadderRunData q base tailCell depth argument history₁).2 =
        archivedPrefix ++ history₁ ∧
      (b06CellLadderRunData q base tailCell depth argument history₂).2 =
        archivedPrefix ++ history₂ ∧ archivedPrefix.length = 3 * depth := by
  induction depth generalizing argument history₁ history₂ with
  | zero => exact ⟨[], by simp [b06CellLadderRunData], by simp [b06CellLadderRunData], by simp⟩
  | succ depth ih =>
      let tail := app (app s (app B q)) tailCell
      let continuation := app (b06CellNest q (depth + 1) base) tail
      let continuationNext := app (b06CellNest q depth base) tail
      let argumentNext := app tailCell continuationNext
      let e₁ := app (app q tail) continuationNext
      let e₃ := app (app q continuation) argument
      let historyNext₁ := e₁ :: argument :: e₃ :: history₁
      let historyNext₂ := e₁ :: argument :: e₃ :: history₂
      obtain ⟨archivedPrefix, hRun₁, hRun₂, hLen⟩ :=
        ih argumentNext historyNext₁ historyNext₂
      refine ⟨archivedPrefix ++ [e₁, argument, e₃], ?_, ?_, ?_⟩
      · simpa [b06CellLadderRunData, tail, continuation, continuationNext,
          argumentNext, e₁, e₃, historyNext₁, List.append_assoc] using hRun₁
      · simpa [b06CellLadderRunData, tail, continuation, continuationNext,
          argumentNext, e₁, e₃, historyNext₂, List.append_assoc] using hRun₂
      · simp [hLen, Nat.mul_succ]

/-- The history-independent cell-ladder prefix is concretely the archive
generated when the same starting argument is run with empty history. -/
def b06CellLadderRunData_generated_prefix (q base tailCell : Tpl)
    (depth : Nat) (argument : Tpl) : List Tpl :=
  (b06CellLadderRunData q base tailCell depth argument []).2

theorem b06CellLadderRunData_eq_generated_prefix_append_history
    (q base tailCell : Tpl) (depth : Nat) (argument : Tpl)
    (history : List Tpl) :
    (b06CellLadderRunData q base tailCell depth argument history).2 =
      b06CellLadderRunData_generated_prefix q base tailCell depth argument ++
        history := by
  obtain ⟨archivedPrefix, hHistory, hEmpty, _⟩ :=
    b06CellLadderRunData_prefix_independent q base tailCell depth argument
      history []
  have hPrefix : archivedPrefix =
      b06CellLadderRunData_generated_prefix q base tailCell depth argument := by
    simpa [b06CellLadderRunData_generated_prefix] using hEmpty.symm
  rw [hPrefix] at hHistory
  exact hHistory

/-- The cell ladder's returned argument also depends only on its starting
argument and depth, not on the caller history. -/
theorem b06CellLadderRunData_argument_independent (q base tailCell : Tpl)
    (depth : Nat) (argument : Tpl) (history₁ history₂ : List Tpl) :
    (b06CellLadderRunData q base tailCell depth argument history₁).1 =
      (b06CellLadderRunData q base tailCell depth argument history₂).1 := by
  induction depth generalizing argument history₁ history₂ with
  | zero => rfl
  | succ depth ih =>
      let tail := app (app s (app B q)) tailCell
      let continuationNext := app (b06CellNest q depth base) tail
      let argumentNext := app tailCell continuationNext
      let e₁ := app (app q tail) continuationNext
      let e₃ := app (app q (app (b06CellNest q (depth + 1) base) tail)) argument
      have h := ih argumentNext
        (e₁ :: argument :: e₃ :: history₁)
        (e₁ :: argument :: e₃ :: history₂)
      simpa [b06CellLadderRunData, tail, continuationNext,
        argumentNext, e₁, e₃] using h

/-- Peeling an arbitrary finite nest of `S (B q)` cells takes exactly six
strict-LO contractions per layer. The active tag/payload convention returns
to `(S,q)` at every layer; the recursive data function records the exact
argument and ordered history updates. This is a finite stack-peeling theorem,
not an interpreter or a universality result. -/
theorem b06NestedTaggedDispatch_cell_ladder_n_six_contractions
    (q base tailCell argument : Tpl) (history : List Tpl) (depth : Nat) :
    let tail := app (app s (app B q)) tailCell
    let run := b06CellLadderRunData q base tailCell depth argument history
    LOStepsExact (6 * depth)
      (b06TaggedCallInput s q (app (b06CellNest q depth base) tail)
        argument history)
      (b06TaggedCallInput s q (app base tail) run.1 run.2) ∧
    decodeB06TaggedCallInput
      (b06TaggedCallInput s q (app base tail) run.1 run.2) =
      some (q, app base tail, run.1, run.2) := by
  induction depth generalizing argument history with
  | zero =>
      constructor
      · exact LOStepsExact.refl _
      · simpa [b06CellLadderRunData, b06CellNest] using
          decodeB06TaggedCallInput_roundtrip s q
            (app base (app (app s (app B q)) tailCell)) argument history
  | succ depth ih =>
      let tail := app (app s (app B q)) tailCell
      let continuation := app (b06CellNest q (depth + 1) base) tail
      let continuationNext := app (b06CellNest q depth base) tail
      let argumentNext := app tailCell continuationNext
      let historyNext :=
        app (app q tail) continuationNext :: argument ::
          app (app q continuation) argument :: history
      have hstep := b06NestedTaggedDispatch_S_Bq_cell_ladder_six_contractions
        q (b06CellNest q depth base) tailCell argument history
      have hrest := ih argumentNext historyNext
      constructor
      · have hpath := loStepsExact_trans hstep.1 hrest.1
        simpa [b06CellNest, b06CellLadderRunData, tail, continuation,
          continuationNext, argumentNext, historyNext, Nat.mul_succ,
          Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hpath
      · simpa [b06CellNest, b06CellLadderRunData, tail, continuation,
          continuationNext, argumentNext, historyNext] using hrest.2

/-- A tower-one continuation starts a second exact readback ladder after the
cell sequence in `b06NestedTaggedDispatch_S_Bq_cell_ladder_six_contractions`
has reached its seed. The eight-step rule is uniform in the tail cell,
caller argument, and history. -/
theorem b06NestedTaggedDispatch_step210_to_step218
    (tailCell argument : Tpl) (history : List Tpl) :
    let q := app B (app B s)
    let seed := app (app B (tower 0)) q
    let inner := app (app s (app B q)) tailCell
    let continuation := app seed inner
    let computed := app (app (tower 0) q) inner
    let firstHistory := argument :: app (app q continuation) argument :: history
    let nextArgument := app (app (app B s) inner) computed
    LOStepsExact 8
      (b06TaggedCallInput s q continuation argument history)
      (b06TaggedCallInput computed (app q computed)
        (app tailCell computed) nextArgument firstHistory) ∧
    decodeB06TaggedCallInput
      (b06TaggedCallInput computed (app q computed)
        (app tailCell computed) nextArgument firstHistory) =
      some (app q computed, app tailCell computed, nextArgument, firstHistory) := by
  dsimp only
  let q := app B (app B s)
  let seed := app (app B (tower 0)) q
  let inner := app (app s (app B q)) tailCell
  let continuation := app seed inner
  let computed := app (app (tower 0) q) inner
  let firstHistory := argument :: app (app q continuation) argument :: history
  let nextArgument := app (app (app B s) inner) computed
  have h₁ := b06NestedTaggedDispatch_towerOne_continuation_two_contractions
    q inner argument history
  have h₂ := b06NestedTaggedDispatch_B_BS_control_two_contractions
    inner firstHistory
  have h₃ := b06NestedTaggedDispatch_S_control_seed_recurrence
    (app B s) q tailCell computed firstHistory
  have h₄ := b06NestedTaggedDispatch_Bq_tag_recurrence
    q tailCell computed nextArgument firstHistory
  constructor
  · simpa [q, seed, inner, continuation, computed, firstHistory,
      nextArgument, b06TaggedCallInput, B, applyLOArguments,
      List.append_assoc] using
      loStepsExact_trans h₁.1
        (loStepsExact_trans h₂.1 (loStepsExact_trans h₃.1 h₄.1))
  · simpa [q, seed, inner, continuation, computed, firstHistory,
      nextArgument, b06TaggedCallInput, B, applyLOArguments,
      List.append_assoc] using h₄.2

/-- After any finite nest is peeled to the archived tower-one seed, the
existing eight-contraction seed rule applies. This packages the finite
stack-peeling schema with the known seed activation macro. -/
theorem b06NestedTaggedDispatch_cell_ladder_n_then_seed_eight
    (tailCell argument : Tpl) (history : List Tpl) (depth : Nat) :
    let q := app B (app B s)
    let seed := app (app B (tower 0)) q
    let tail := app (app s (app B q)) tailCell
    let run := b06CellLadderRunData q seed tailCell depth argument history
    let continuation := app seed tail
    let computed := app (app (tower 0) q) tail
    let firstHistory := run.1 :: app (app q continuation) run.1 :: run.2
    let nextArgument := app (app (app B s) tail) computed
    LOStepsExact (6 * depth + 8)
      (b06TaggedCallInput s q (app (b06CellNest q depth seed) tail)
        argument history)
      (b06TaggedCallInput computed (app q computed)
        (app tailCell computed) nextArgument firstHistory) ∧
    decodeB06TaggedCallInput
      (b06TaggedCallInput computed (app q computed)
        (app tailCell computed) nextArgument firstHistory) =
      some (app q computed, app tailCell computed, nextArgument, firstHistory) := by
  dsimp only
  let q := app B (app B s)
  let seed := app (app B (tower 0)) q
  let tail := app (app s (app B q)) tailCell
  let run := b06CellLadderRunData q seed tailCell depth argument history
  let continuation := app seed tail
  let computed := app (app (tower 0) q) tail
  let firstHistory := run.1 :: app (app q continuation) run.1 :: run.2
  let nextArgument := app (app (app B s) tail) computed
  have hLadder := b06NestedTaggedDispatch_cell_ladder_n_six_contractions
    q seed tailCell argument history depth
  have hSeed := b06NestedTaggedDispatch_step210_to_step218
    tailCell run.1 run.2
  constructor
  · simpa [q, seed, tail, run, continuation, computed, firstHistory,
      nextArgument, b06CellNest, b06CellLadderRunData, tower,
      b06TaggedCallInput, B, applyLOArguments, List.append_assoc]
      using loStepsExact_trans hLadder.1 hSeed.1
  · simpa [q, seed, tail, run, continuation, computed, firstHistory,
      nextArgument, b06CellNest, b06CellLadderRunData, tower,
      b06TaggedCallInput, B, applyLOArguments, List.append_assoc]
      using hSeed.2

/-- The step-218 `T₀` tag opens to the archived nested-q cell, then composes
the Bq recurrence, stored-cell readback, and archive-spine split. This gives
a uniform sixteen-contraction route to a new S-headed state. -/
theorem b06NestedTaggedDispatch_step218_to_step234
    (tailCell argument : Tpl) (history : List Tpl) :
    let q := app B (app B s)
    let inner := app (app s (app B q)) tailCell
    let seed := app (app B (tower 0)) q
    let continuation := app seed inner
    let computed := app (app (tower 0) q) inner
    let argument218 := app (app (app B s) inner) computed
    let history218 := argument :: app (app q continuation) argument :: history
    let payload218 := app q computed
    let continuation218 := app tailCell computed
    let history220 := continuation218 ::
      app payload218 continuation218 :: argument218 :: history218
    let argument222 := app (app q (app B q)) inner
    let argument224 := app (app q inner) argument222
    let p := app (app B s) (app B q)
    let argument228 := app tailCell argument222
    let history228 :=
      app (app q argument222) argument228 :: argument224 :: history220
    let history232 :=
      app (app q inner) (app p inner) ::
        argument228 :: history228
    let argument234 := app tailCell (app p inner)
    let history234 :=
      argument234 :: app (app q (app p inner)) argument234 :: history232
    LOStepsExact 16
      (b06TaggedCallInput computed payload218 continuation218
        argument218 history218)
      (b06TaggedCallInput s s (app B q) inner history234) ∧
    decodeB06TaggedCallInput
      (b06TaggedCallInput s s (app B q) inner history234) =
      some (s, app B q, inner, history234) := by
  dsimp only
  let q := app B (app B s)
  let inner := app (app s (app B q)) tailCell
  let seed := app (app B (tower 0)) q
  let continuation := app seed inner
  let computed := app (app (tower 0) q) inner
  let argument218 := app (app (app B s) inner) computed
  let history218 := argument :: app (app q continuation) argument :: history
  let payload218 := app q computed
  let continuation218 := app tailCell computed
  let history220 := continuation218 ::
    app payload218 continuation218 :: argument218 :: history218
  let argument222 := app (app q (app B q)) inner
  let argument224 := app (app q inner) argument222
  let p := app (app B s) (app B q)
  let argument228 := app tailCell argument222
  let history228 :=
    app (app q argument222) argument228 :: argument224 :: history220
  let history232 :=
    app (app q inner) (app p inner) ::
      argument228 :: history228
  let argument234 := app tailCell (app p inner)
  let history234 :=
    argument234 :: app (app q (app p inner)) argument234 :: history232
  have h₁ := b06NestedTaggedDispatch_Aq_cell_tag_two_contractions
    q inner payload218 continuation218 argument218 history218
  have h₂ := b06NestedTaggedDispatch_Bq_spine_recurrence
    q inner history220
  have h₃ := b06NestedTaggedDispatch_S_control_seed_recurrence
    q q tailCell argument222 history220
  have h₄ := b06NestedTaggedDispatch_Bq_tag_recurrence
    q tailCell argument222 argument224 history220
  have h₅ := b06NestedTaggedDispatch_nested_q_cell_two_contractions
    inner (app q argument222) argument228 argument224 history220
  have h₆ := b06NestedTaggedDispatch_Bq_tag_recurrence
    q (app (app B s) (app B q)) inner argument228 history228
  have h₇ := b06NestedTaggedDispatch_S_Bq_cell_tag_two_contractions
    q tailCell (app q inner) (app p inner) argument228 history228
  have h₈ := b06NestedTaggedDispatch_archive_spine_two_contractions
    q inner argument234 history232
  have h₈' :
      LOStepsExact 2
        (b06TaggedCallInput s q (app p inner)
          (app tailCell (app p inner))
          (app (app q inner) (app p inner) ::
            argument228 :: history228))
        (b06TaggedCallInput s s (app B q) inner history234) := by
    simpa [history232, argument234] using h₈.1
  constructor
  · simpa [q, inner, seed, continuation, computed, argument218,
      history218, payload218, continuation218, history220, argument222,
      argument224, p, argument228, history228, history232, argument234,
      history234, b06TaggedCallInput, B, tower, A, applyLOArguments,
      List.append_assoc] using
      loStepsExact_trans h₁.1
        (loStepsExact_trans h₂.1
          (loStepsExact_trans h₃.1
            (loStepsExact_trans h₄.1
              (loStepsExact_trans h₅.1
                (loStepsExact_trans h₆.1
                  (loStepsExact_trans h₇.1 h₈'))))))
  · simpa [q, inner, seed, continuation, computed, argument218,
      history218, payload218, continuation218, history220, argument222,
      argument224, p, argument228, history228, history232, argument234,
      history234, b06TaggedCallInput, B, tower, A, applyLOArguments,
      List.append_assoc] using h₈.2

/-- Compose the second ladder's two segments into one exact 24-contraction
route from a tower-one continuation to the S-headed step-234 state. -/
theorem b06NestedTaggedDispatch_step210_to_step234
    (tailCell argument : Tpl) (history : List Tpl) :
    let q := app B (app B s)
    let inner := app (app s (app B q)) tailCell
    let seed := app (app B (tower 0)) q
    let continuation := app seed inner
    let computed := app (app (tower 0) q) inner
    let argument218 := app (app (app B s) inner) computed
    let history218 := argument :: app (app q continuation) argument :: history
    let payload218 := app q computed
    let continuation218 := app tailCell computed
    let history220 := continuation218 ::
      app payload218 continuation218 :: argument218 :: history218
    let argument222 := app (app q (app B q)) inner
    let argument224 := app (app q inner) argument222
    let p := app (app B s) (app B q)
    let argument228 := app tailCell argument222
    let history228 := app (app q argument222) argument228 ::
      argument224 :: history220
    let history232 := app (app q inner) (app p inner) ::
      argument228 :: history228
    let argument234 := app tailCell (app p inner)
    let history234 := argument234 ::
      app (app q (app p inner)) argument234 :: history232
    LOStepsExact 24
      (b06TaggedCallInput s q continuation argument history)
      (b06TaggedCallInput s s (app B q) inner history234) ∧
    decodeB06TaggedCallInput
      (b06TaggedCallInput s s (app B q) inner history234) =
      some (s, app B q, inner, history234) := by
  dsimp only
  let q := app B (app B s)
  let inner := app (app s (app B q)) tailCell
  let seed := app (app B (tower 0)) q
  let continuation := app seed inner
  let computed := app (app (tower 0) q) inner
  let argument218 := app (app (app B s) inner) computed
  let history218 := argument :: app (app q continuation) argument :: history
  let payload218 := app q computed
  let continuation218 := app tailCell computed
  let history220 := continuation218 ::
    app payload218 continuation218 :: argument218 :: history218
  let argument222 := app (app q (app B q)) inner
  let argument224 := app (app q inner) argument222
  let p := app (app B s) (app B q)
  let argument228 := app tailCell argument222
  let history228 := app (app q argument222) argument228 ::
    argument224 :: history220
  let history232 := app (app q inner) (app p inner) ::
    argument228 :: history228
  let argument234 := app tailCell (app p inner)
  let history234 := argument234 ::
    app (app q (app p inner)) argument234 :: history232
  have h₁ := b06NestedTaggedDispatch_step210_to_step218
    tailCell argument history
  have h₂ := b06NestedTaggedDispatch_step218_to_step234
    tailCell argument history
  constructor
  · simpa [q, inner, seed, continuation, computed, argument218,
      history218, payload218, continuation218, history220, argument222,
      argument224, p, argument228, history228, history232, argument234,
      history234, b06TaggedCallInput, B, tower, A, applyLOArguments,
      List.append_assoc] using loStepsExact_trans h₁.1 h₂.1
  · simpa [q, inner, seed, continuation, computed, argument218,
      history218, payload218, continuation218, history220, argument222,
      argument224, p, argument228, history228, history232, argument234,
      history234, b06TaggedCallInput, B, tower, A, applyLOArguments,
      List.append_assoc] using h₂.2

/-- Peel any finite stored-cell nest to the tower-one seed, then follow the
existing 24-contraction route to the S-headed step-234 state. -/
theorem b06NestedTaggedDispatch_cell_ladder_n_to_step234
    (tailCell argument : Tpl) (history : List Tpl) (depth : Nat) :
    let q := app B (app B s)
    let seed := app (app B (tower 0)) q
    let inner := app (app s (app B q)) tailCell
    let run := b06CellLadderRunData q seed tailCell depth argument history
    let continuation := app seed inner
    let computed := app (app (tower 0) q) inner
    let argument218 := app (app (app B s) inner) computed
    let history218 := run.1 :: app (app q continuation) run.1 :: run.2
    let payload218 := app q computed
    let continuation218 := app tailCell computed
    let history220 := continuation218 ::
      app payload218 continuation218 :: argument218 :: history218
    let argument222 := app (app q (app B q)) inner
    let argument224 := app (app q inner) argument222
    let p := app (app B s) (app B q)
    let argument228 := app tailCell argument222
    let history228 := app (app q argument222) argument228 ::
      argument224 :: history220
    let history232 := app (app q inner) (app p inner) ::
      argument228 :: history228
    let argument234 := app tailCell (app p inner)
    let history234 := argument234 ::
      app (app q (app p inner)) argument234 :: history232
    LOStepsExact (6 * depth + 24)
      (b06TaggedCallInput s q (app (b06CellNest q depth seed) inner)
        argument history)
      (b06TaggedCallInput s s (app B q) inner history234) ∧
    decodeB06TaggedCallInput
      (b06TaggedCallInput s s (app B q) inner history234) =
      some (s, app B q, inner, history234) := by
  dsimp only
  let q := app B (app B s)
  let seed := app (app B (tower 0)) q
  let inner := app (app s (app B q)) tailCell
  let run := b06CellLadderRunData q seed tailCell depth argument history
  let continuation := app seed inner
  let computed := app (app (tower 0) q) inner
  let argument218 := app (app (app B s) inner) computed
  let history218 := run.1 :: app (app q continuation) run.1 :: run.2
  let payload218 := app q computed
  let continuation218 := app tailCell computed
  let history220 := continuation218 ::
    app payload218 continuation218 :: argument218 :: history218
  let argument222 := app (app q (app B q)) inner
  let argument224 := app (app q inner) argument222
  let p := app (app B s) (app B q)
  let argument228 := app tailCell argument222
  let history228 := app (app q argument222) argument228 ::
    argument224 :: history220
  let history232 := app (app q inner) (app p inner) ::
    argument228 :: history228
  let argument234 := app tailCell (app p inner)
  let history234 := argument234 ::
    app (app q (app p inner)) argument234 :: history232
  have hLadder := b06NestedTaggedDispatch_cell_ladder_n_six_contractions
    q seed tailCell argument history depth
  have hRoute := b06NestedTaggedDispatch_step210_to_step234
    tailCell run.1 run.2
  constructor
  · have hpath := loStepsExact_trans hLadder.1 hRoute.1
    simpa [q, seed, inner, run, continuation, computed, argument218,
      history218, payload218, continuation218, history220, argument222,
      argument224, p, argument228, history228, history232, argument234,
      history234, b06CellNest, b06CellLadderRunData, tower,
      b06TaggedCallInput, B, applyLOArguments, List.append_assoc]
      using hpath
  · simpa [q, seed, inner, run, continuation, computed, argument218,
      history218, payload218, continuation218, history220, argument222,
      argument224, p, argument228, history228, history232, argument234,
      history234, b06CellNest, b06CellLadderRunData, tower,
      b06TaggedCallInput, B, applyLOArguments, List.append_assoc]
      using hRoute.2

/-- From the S-headed step-234 state, an explicit two-step spine split and
three existing readbacks yield a uniform eight-contraction step to 242. -/
theorem b06NestedTaggedDispatch_step234_to_step242
    (control tailCell : Tpl) (history : List Tpl) :
    let inner := app (app s (app B control)) tailCell
    let argument236 := app (app s (app B control)) inner
    let argument238 := app (app control inner) argument236
    let continuation240 := app tailCell argument236
    let argument240 := app control argument236
    let argument242 := app inner continuation240
    let history242 :=
      app argument240 continuation240 :: argument238 :: history
    LOStepsExact 8
      (b06TaggedCallInput s s (app B control) inner history)
      (b06TaggedCallInput s control continuation240 argument242 history242) ∧
    decodeB06TaggedCallInput
      (b06TaggedCallInput s control continuation240 argument242 history242) =
      some (control, continuation240, argument242, history242) := by
  dsimp only
  let inner := app (app s (app B control)) tailCell
  let argument236 := app (app s (app B control)) inner
  let argument238 := app (app control inner) argument236
  let continuation240 := app tailCell argument236
  let argument240 := app control argument236
  let argument242 := app inner continuation240
  let history242 := app argument240 continuation240 :: argument238 :: history
  have h₁ := b06TaggedCallInput_two_step_explicit_readback
    s s (app B control) inner (app B control)
    (app s (app B control)) inner history []
    s control inner argument236 history
    (by rfl)
    (by simp [spineArgs, List.append_assoc])
    (by simp [spineHead, B])
    (by simp [spineArgs, B, argument236, List.append_assoc])
  have h₂ := b06NestedTaggedDispatch_S_control_seed_recurrence
    control control tailCell argument236 history
  have h₃ := b06NestedTaggedDispatch_Bq_tag_recurrence
    control tailCell argument236 argument238 history
  have h₄ := b06NestedTaggedDispatch_S_Bq_cell_tag_two_contractions
    control inner (app control argument236) continuation240 argument238 history
  constructor
  · simpa [inner, argument236, argument238, continuation240,
      argument240, argument242, history242, b06TaggedCallInput,
      B, applyLOArguments, List.append_assoc] using
      loStepsExact_trans h₁.1
        (loStepsExact_trans h₂.1 (loStepsExact_trans h₃.1 h₄.1))
  · simpa [inner, argument236, argument238, continuation240,
      argument240, argument242, history242, b06TaggedCallInput,
      B, applyLOArguments, List.append_assoc] using h₄.2

/-- The exact step-242 continuation has three S-spine arguments, so the
generic continuation split exposes the stored `B control` and cell. -/
theorem b06NestedTaggedDispatch_step242_to_step244
    (control cell : Tpl) (history : List Tpl) :
    let tailCell := app (app s (app B control)) cell
    let inner := app (app s (app B control)) tailCell
    let argument236 := app (app s (app B control)) inner
    let continuation240 := app tailCell argument236
    let argument242 := app inner continuation240
    let computed244 := app (app control continuation240) argument242
    let history244 := computed244 :: history
    LOStepsExact 2
      (b06TaggedCallInput s control continuation240 argument242 history)
      (b06TaggedCallInput (app B control) cell argument236 argument242 history244) ∧
    decodeB06TaggedCallInput
      (b06TaggedCallInput (app B control) cell argument236 argument242 history244) =
      some (cell, argument236, argument242, history244) := by
  dsimp only
  let tailCell := app (app s (app B control)) cell
  let inner := app (app s (app B control)) tailCell
  let argument236 := app (app s (app B control)) inner
  let continuation240 := app tailCell argument236
  let argument242 := app inner continuation240
  let computed244 := app (app control continuation240) argument242
  let history244 := computed244 :: history
  have hhead : spineHead continuation240 = s := by
    simp [continuation240, tailCell, spineHead]
  have hspine : spineArgs continuation240 =
      [app B control, cell, argument236] := by
    simp [continuation240, tailCell, spineArgs, B, List.append_assoc]
  have h := b06NestedTaggedDispatch_continuation_three_arg_spine_two_contractions
    control (app B control) cell argument236 continuation240 argument242
    history hhead hspine
  simpa [tailCell, inner, argument236, continuation240, argument242,
    computed244, history244, b06TaggedCallInput] using h

/-- After the step-242 continuation split, the next six contractions combine
the Bq-tag recurrence, the stored S(Bq)-cell tag rule, and a three-argument
continuation readback. The cell and history remain arbitrary. -/
theorem b06NestedTaggedDispatch_step244_to_step250
    (q cell storedCell argument : Tpl) (history : List Tpl) :
    let stored := app (app s (app B q)) storedCell
    let tailCell := app (app s (app B q)) cell
    let payload246 := app q tailCell
    let continuation246 := app stored tailCell
    let history248 := app payload246 continuation246 :: argument :: history
    let argument248 := app cell continuation246
    let history250 := app (app q continuation246) argument248 :: history248
    LOStepsExact 6
      (b06TaggedCallInput (app B q) stored tailCell argument history)
      (b06TaggedCallInput (app B q) storedCell tailCell argument248 history250) ∧
    decodeB06TaggedCallInput
      (b06TaggedCallInput (app B q) storedCell tailCell argument248 history250) =
      some (storedCell, tailCell, argument248, history250) := by
  dsimp only
  let stored := app (app s (app B q)) storedCell
  let tailCell := app (app s (app B q)) cell
  let payload246 := app q tailCell
  let continuation246 := app stored tailCell
  let history248 := app payload246 continuation246 :: argument :: history
  let argument248 := app cell continuation246
  let history250 := app (app q continuation246) argument248 :: history248
  have h₁ := b06NestedTaggedDispatch_Bq_tag_recurrence
    q stored tailCell argument history
  have h₂ := b06NestedTaggedDispatch_S_Bq_cell_tag_two_contractions
    q cell payload246 continuation246 argument history
  have hhead : spineHead continuation246 = s := by
    simp [continuation246, stored, spineHead]
  have hspine : spineArgs continuation246 =
      [app B q, storedCell, tailCell] := by
    simp [continuation246, stored, spineArgs, B, List.append_assoc]
  have h₃ := b06NestedTaggedDispatch_continuation_three_arg_spine_two_contractions
    q (app B q) storedCell tailCell continuation246 argument248 history248
    hhead hspine
  constructor
  · simpa [stored, tailCell, payload246, continuation246, history248,
      argument248, history250, b06TaggedCallInput, B, applyLOArguments,
      List.append_assoc] using loStepsExact_trans h₁.1
        (loStepsExact_trans h₂.1 h₃.1)
  · simpa [stored, tailCell, payload246, continuation246, history248,
      argument248, history250, b06TaggedCallInput] using h₃.2

/-- The argument and history after repeatedly peeling stored `S(Bq)` cells
from a Bq-tagged call. Each iteration uses the exact local step-244 return. -/
def b06BqCellLadderRunData (q cell base : Tpl) :
    Nat → Tpl → List Tpl → Tpl × List Tpl
  | 0, argument, history => (argument, history)
  | n + 1, argument, history =>
      let tailCell := app (app s (app B q)) cell
      let continuation := app (b06CellNest q (n + 1) base) tailCell
      let argumentNext := app cell continuation
      let history248 := app (app q tailCell) continuation :: argument :: history
      let historyNext := app (app q continuation) argumentNext :: history248
      b06BqCellLadderRunData q cell base n argumentNext historyNext

/-- Each Bq-tagged stored cell contributes exactly three entries to the
retained history. -/
theorem b06BqCellLadderRunData_history_length (q cell base : Tpl)
    (depth : Nat) (argument : Tpl) (history : List Tpl) :
    (b06BqCellLadderRunData q cell base depth argument history).2.length =
      history.length + 3 * depth := by
  induction depth generalizing argument history with
  | zero => simp [b06BqCellLadderRunData]
  | succ depth ih =>
      simp [b06BqCellLadderRunData, ih, Nat.mul_succ, Nat.add_assoc,
        Nat.add_left_comm, Nat.add_comm] <;> omega

/-- The Bq-cell ladder also preserves its input history as a suffix. -/
theorem b06BqCellLadderRunData_appends_history (q cell base : Tpl)
    (depth : Nat) (argument : Tpl) (history : List Tpl) :
    ∃ archivedPrefix : List Tpl,
      (b06BqCellLadderRunData q cell base depth argument history).2 =
        archivedPrefix ++ history ∧ archivedPrefix.length = 3 * depth := by
  induction depth generalizing argument history with
  | zero => exact ⟨[], by simp [b06BqCellLadderRunData], by simp⟩
  | succ depth ih =>
      let tailCell := app (app s (app B q)) cell
      let continuation := app (b06CellNest q (depth + 1) base) tailCell
      let argumentNext := app cell continuation
      let e₁ := app (app q continuation) argumentNext
      let e₂ := app (app q tailCell) continuation
      let e₃ := argument
      let historyNext := e₁ :: e₂ :: e₃ :: history
      obtain ⟨archivedPrefix, hRun, hLen⟩ := ih argumentNext historyNext
      refine ⟨archivedPrefix ++ [e₁, e₂, e₃], ?_, ?_⟩
      · simpa [b06BqCellLadderRunData, tailCell, continuation,
          argumentNext, e₁, e₂, e₃, historyNext, List.append_assoc] using hRun
      · simp [hLen, Nat.mul_succ]

/-- With its starting argument fixed, the Bq-cell ladder generates the same
archive prefix for every caller history. -/
theorem b06BqCellLadderRunData_prefix_independent (q cell base : Tpl)
    (depth : Nat) (argument : Tpl) (history₁ history₂ : List Tpl) :
    ∃ archivedPrefix : List Tpl,
      (b06BqCellLadderRunData q cell base depth argument history₁).2 =
        archivedPrefix ++ history₁ ∧
      (b06BqCellLadderRunData q cell base depth argument history₂).2 =
        archivedPrefix ++ history₂ ∧ archivedPrefix.length = 3 * depth := by
  induction depth generalizing argument history₁ history₂ with
  | zero => exact ⟨[], by simp [b06BqCellLadderRunData], by simp [b06BqCellLadderRunData], by simp⟩
  | succ depth ih =>
      let tailCell := app (app s (app B q)) cell
      let continuation := app (b06CellNest q (depth + 1) base) tailCell
      let argumentNext := app cell continuation
      let e₁ := app (app q continuation) argumentNext
      let e₂ := app (app q tailCell) continuation
      let historyNext₁ := e₁ :: e₂ :: argument :: history₁
      let historyNext₂ := e₁ :: e₂ :: argument :: history₂
      obtain ⟨archivedPrefix, hRun₁, hRun₂, hLen⟩ :=
        ih argumentNext historyNext₁ historyNext₂
      refine ⟨archivedPrefix ++ [e₁, e₂, argument], ?_, ?_, ?_⟩
      · simpa [b06BqCellLadderRunData, tailCell, continuation,
          argumentNext, e₁, e₂, historyNext₁, List.append_assoc] using hRun₁
      · simpa [b06BqCellLadderRunData, tailCell, continuation,
          argumentNext, e₁, e₂, historyNext₂, List.append_assoc] using hRun₂
      · simp [hLen, Nat.mul_succ]

/-- The history-independent Bq-ladder prefix is its output from empty
history at the same starting argument and depth. -/
def b06BqCellLadderRunData_generated_prefix (q cell base : Tpl)
    (depth : Nat) (argument : Tpl) : List Tpl :=
  (b06BqCellLadderRunData q cell base depth argument []).2

theorem b06BqCellLadderRunData_eq_generated_prefix_append_history
    (q cell base : Tpl) (depth : Nat) (argument : Tpl)
    (history : List Tpl) :
    (b06BqCellLadderRunData q cell base depth argument history).2 =
      b06BqCellLadderRunData_generated_prefix q cell base depth argument ++
        history := by
  obtain ⟨archivedPrefix, hHistory, hEmpty, _⟩ :=
    b06BqCellLadderRunData_prefix_independent q cell base depth argument
      history []
  have hPrefix : archivedPrefix =
      b06BqCellLadderRunData_generated_prefix q cell base depth argument := by
    simpa [b06BqCellLadderRunData_generated_prefix] using hEmpty.symm
  rw [hPrefix] at hHistory
  exact hHistory

/-- The Bq-cell ladder's returned argument is independent of caller history. -/
theorem b06BqCellLadderRunData_argument_independent (q cell base : Tpl)
    (depth : Nat) (argument : Tpl) (history₁ history₂ : List Tpl) :
    (b06BqCellLadderRunData q cell base depth argument history₁).1 =
      (b06BqCellLadderRunData q cell base depth argument history₂).1 := by
  induction depth generalizing argument history₁ history₂ with
  | zero => rfl
  | succ depth ih =>
      let tailCell := app (app s (app B q)) cell
      let continuation := app (b06CellNest q (depth + 1) base) tailCell
      let argumentNext := app cell continuation
      let e₁ := app (app q continuation) argumentNext
      let e₂ := app (app q tailCell) continuation
      have h := ih argumentNext
        (e₁ :: e₂ :: argument :: history₁)
        (e₁ :: e₂ :: argument :: history₂)
      simpa [b06BqCellLadderRunData, tailCell, continuation,
        argumentNext, e₁, e₂] using h

/-- Any finite stored `S(Bq)` nest in the Bq payload can be peeled with six
strict-LO contractions per layer, while preserving the fixed tail and
recording the exact argument/history update. -/
theorem b06NestedTaggedDispatch_bq_cell_ladder_n_six_contractions
    (q cell base argument : Tpl) (history : List Tpl) (depth : Nat) :
    let tailCell := app (app s (app B q)) cell
    let run := b06BqCellLadderRunData q cell base depth argument history
    LOStepsExact (6 * depth)
      (b06TaggedCallInput (app B q) (b06CellNest q depth base)
        tailCell argument history)
      (b06TaggedCallInput (app B q) base tailCell run.1 run.2) ∧
    decodeB06TaggedCallInput
      (b06TaggedCallInput (app B q) base tailCell run.1 run.2) =
      some (base, tailCell, run.1, run.2) := by
  induction depth generalizing argument history with
  | zero =>
      constructor
      · exact LOStepsExact.refl _
      · simpa [b06BqCellLadderRunData, b06CellNest] using
          decodeB06TaggedCallInput_roundtrip (app B q) base
            (app (app s (app B q)) cell) argument history
  | succ depth ih =>
      let tailCell := app (app s (app B q)) cell
      let continuation := app (b06CellNest q (depth + 1) base) tailCell
      let argumentNext := app cell continuation
      let history248 := app (app q tailCell) continuation :: argument :: history
      let historyNext := app (app q continuation) argumentNext :: history248
      have hstep := b06NestedTaggedDispatch_step244_to_step250
        q cell (b06CellNest q depth base) argument history
      have hrest := ih argumentNext historyNext
      constructor
      · have hpath := loStepsExact_trans hstep.1 hrest.1
        simpa [b06CellNest, b06BqCellLadderRunData, tailCell,
          continuation, argumentNext, history248, historyNext,
          Nat.mul_succ, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]
          using hpath
      · simpa [b06CellNest, b06BqCellLadderRunData, tailCell,
          continuation, argumentNext, history248, historyNext] using hrest.2

/-- Four applications of the six-step stored-cell rule peel the concrete
four-cell S(Bq) prefix, uniformly in the remaining tail base, caller
argument, and history. This gives one exact 24-contraction composition. -/
theorem b06NestedTaggedDispatch_step244_to_step268
    (q tailBase seed argument : Tpl) (history : List Tpl) :
    let tailCell := app (app s (app B q)) tailBase
    let u := app (app s (app B q)) seed
    let argument16 := app (app s (app B q)) u
    let bTerm := app (app s (app B q)) argument16
    let c94 := app (app s (app B q)) bTerm
    let argument250 := app tailBase (app c94 tailCell)
    let history250 := app (app q (app c94 tailCell)) argument250 ::
      app (app q tailCell) (app c94 tailCell) :: argument :: history
    let argument256 := app tailBase (app bTerm tailCell)
    let history256 := app (app q (app bTerm tailCell)) argument256 ::
      app (app q tailCell) (app bTerm tailCell) :: argument250 :: history250
    let argument262 := app tailBase (app argument16 tailCell)
    let history262 := app (app q (app argument16 tailCell)) argument262 ::
      app (app q tailCell) (app argument16 tailCell) :: argument256 :: history256
    let argument268 := app tailBase (app u tailCell)
    let history268 := app (app q (app u tailCell)) argument268 ::
      app (app q tailCell) (app u tailCell) :: argument262 :: history262
    LOStepsExact 24
      (b06TaggedCallInput (app B q) c94 tailCell argument history)
      (b06TaggedCallInput (app B q) seed tailCell argument268 history268) ∧
    decodeB06TaggedCallInput
      (b06TaggedCallInput (app B q) seed tailCell argument268 history268) =
      some (seed, tailCell, argument268, history268) := by
  dsimp only
  let tailCell := app (app s (app B q)) tailBase
  let u := app (app s (app B q)) seed
  let argument16 := app (app s (app B q)) u
  let bTerm := app (app s (app B q)) argument16
  let c94 := app (app s (app B q)) bTerm
  let argument250 := app tailBase (app c94 tailCell)
  let history250 := app (app q (app c94 tailCell)) argument250 ::
    app (app q tailCell) (app c94 tailCell) :: argument :: history
  let argument256 := app tailBase (app bTerm tailCell)
  let history256 := app (app q (app bTerm tailCell)) argument256 ::
    app (app q tailCell) (app bTerm tailCell) :: argument250 :: history250
  let argument262 := app tailBase (app argument16 tailCell)
  let history262 := app (app q (app argument16 tailCell)) argument262 ::
    app (app q tailCell) (app argument16 tailCell) :: argument256 :: history256
  let argument268 := app tailBase (app u tailCell)
  let history268 := app (app q (app u tailCell)) argument268 ::
    app (app q tailCell) (app u tailCell) :: argument262 :: history262
  have h₁ := b06NestedTaggedDispatch_step244_to_step250
    q tailBase bTerm argument history
  have h₂ := b06NestedTaggedDispatch_step244_to_step250
    q tailBase argument16 argument250 history250
  have h₃ := b06NestedTaggedDispatch_step244_to_step250
    q tailBase u argument256 history256
  have h₄ := b06NestedTaggedDispatch_step244_to_step250
    q tailBase seed argument262 history262
  constructor
  · simpa [tailCell, u, argument16, bTerm, c94, argument250, history250,
      argument256, history256, argument262, history262, argument268,
      history268, b06TaggedCallInput, B, applyLOArguments, List.append_assoc]
      using loStepsExact_trans h₁.1
        (loStepsExact_trans h₂.1 (loStepsExact_trans h₃.1 h₄.1))
  · simpa [tailCell, u, argument16, bTerm, c94, argument250, history250,
      argument256, history256, argument262, history262, argument268,
      history268, b06TaggedCallInput] using h₄.2

/-- The seed at the end of the cell peel passes through one Bq-tag recurrence
and the stored S(Bq)-cell rule, exposing the next S-tagged continuation. -/
theorem b06NestedTaggedDispatch_step268_to_step272
    (q cell seed argument : Tpl) (history : List Tpl) :
    let tailCell := app (app s (app B q)) cell
    let continuation270 := app seed tailCell
    let payload270 := app q tailCell
    let argument272 := app cell continuation270
    let history272 := app payload270 continuation270 :: argument :: history
    LOStepsExact 4
      (b06TaggedCallInput (app B q) seed tailCell argument history)
      (b06TaggedCallInput s q continuation270 argument272 history272) ∧
    decodeB06TaggedCallInput
      (b06TaggedCallInput s q continuation270 argument272 history272) =
      some (q, continuation270, argument272, history272) := by
  dsimp only
  let tailCell := app (app s (app B q)) cell
  let continuation270 := app seed tailCell
  let payload270 := app q tailCell
  let argument272 := app cell continuation270
  let history272 := app payload270 continuation270 :: argument :: history
  have h₁ := b06NestedTaggedDispatch_Bq_tag_recurrence
    q seed tailCell argument history
  have h₂ := b06NestedTaggedDispatch_S_Bq_cell_tag_two_contractions
    q cell payload270 continuation270 argument history
  constructor
  · simpa [tailCell, continuation270, payload270, argument272, history272,
      b06TaggedCallInput, B, applyLOArguments, List.append_assoc] using
      loStepsExact_trans h₁.1 h₂.1
  · simpa [tailCell, continuation270, payload270, argument272, history272,
      b06TaggedCallInput] using h₂.2

/-- With the concrete tower-one seed, the step-272 continuation has spine
`S (T₀ q) q tailCell`; two exact readback contractions expose that spine. -/
theorem b06NestedTaggedDispatch_step272_to_step274
    (q cell argument : Tpl) (history : List Tpl) :
    let tailCell := app (app s (app B q)) cell
    let seed := app (tower 1) q
    let continuation272 := app seed tailCell
    let argument272 := app cell continuation272
    let history272 := app (app q tailCell) continuation272 ::
      argument :: history
    let computed274 := app (app q continuation272) argument272
    let history274 := argument272 :: computed274 :: history272
    LOStepsExact 2
      (b06TaggedCallInput s q continuation272 argument272 history272)
      (b06TaggedCallInput s (tower 0) q tailCell history274) ∧
    decodeB06TaggedCallInput
      (b06TaggedCallInput s (tower 0) q tailCell history274) =
      some (tower 0, q, tailCell, history274) := by
  dsimp only
  let tailCell := app (app s (app B q)) cell
  let seed := app (tower 1) q
  let continuation272 := app seed tailCell
  let argument272 := app cell continuation272
  let history272 := app (app q tailCell) continuation272 ::
    argument :: history
  let computed274 := app (app q continuation272) argument272
  let history274 := argument272 :: computed274 :: history272
  have hhead : spineHead continuation272 = s := by
    simp [continuation272, seed, tailCell, tower, spineHead, B]
  have hspine : spineArgs continuation272 =
      [s, tower 0, q, tailCell] := by
    simp [continuation272, seed, tailCell, tower, spineArgs, B,
      List.append_assoc]
  have h := b06TaggedCallInput_two_step_explicit_readback
    s q continuation272 argument272 continuation272
    (app q continuation272) argument272 history272 []
    s (tower 0) q tailCell history274
    (by simp [spineHead])
    (by simp [spineArgs])
    hhead
    (by simp [hspine, history274, computed274, List.append_assoc])
  simpa [tailCell, seed, continuation272, argument272, history272,
    computed274, history274, tower, A, B, b06TaggedCallInput,
    applyLOArguments, List.append_assoc] using h

/-- The step-274 state first reads back the two-argument spine of q, then
uses the stored S(Bq) continuation rule to expose the next cell. -/
theorem b06NestedTaggedDispatch_step274_to_step278
    (cell : Tpl) (history : List Tpl) :
    let q := app B (app B s)
    let tailCell := app (app s (app B q)) cell
    let argument276 := app (app (tower 0) q) tailCell
    let argument278 := app (app (app B s) tailCell) argument276
    LOStepsExact 4
      (b06TaggedCallInput s (tower 0) q tailCell history)
      (b06TaggedCallInput (app B q) cell argument276 argument278 history) ∧
    decodeB06TaggedCallInput
      (b06TaggedCallInput (app B q) cell argument276 argument278 history) =
      some (cell, argument276, argument278, history) := by
  dsimp only
  let q := app B (app B s)
  let tailCell := app (app s (app B q)) cell
  let argument276 := app (app (tower 0) q) tailCell
  let argument278 := app (app (app B s) tailCell) argument276
  have hhead : spineHead q = s := by
    simp [q, spineHead, B]
  have hspine : spineArgs q = [s, app B s] := by
    simp [q, spineArgs, B]
  have h₁ := b06TaggedCallInput_two_step_explicit_readback
    s (tower 0) q tailCell q (app (tower 0) q) tailCell
    history [] s (app B s) tailCell argument276 history
    (by simp [spineHead])
    (by simp [spineArgs])
    hhead
    (by simp [hspine, argument276, List.append_assoc])
  have h₂ := b06NestedTaggedDispatch_S_control_seed_recurrence
    (app B s) q cell argument276 history
  constructor
  · simpa [q, tailCell, argument276, argument278, tower, A, B,
      b06TaggedCallInput, applyLOArguments, List.append_assoc] using
      loStepsExact_trans h₁.1 h₂.1
  · simpa [q, tailCell, argument276, argument278, tower, A, B,
      b06TaggedCallInput] using h₂.2

/-- On the concrete tower-one seed, the readbacks from step 268 through step
278 compose into one exact ten-contraction theorem. -/
theorem b06NestedTaggedDispatch_step268_to_step278
    (cell argument : Tpl) (history : List Tpl) :
    let q := app B (app B s)
    let tailCell := app (app s (app B q)) cell
    let seed := app (tower 1) q
    let continuation270 := app seed tailCell
    let argument272 := app cell continuation270
    let history272 := app (app q tailCell) continuation270 ::
      argument :: history
    let computed274 := app (app q continuation270) argument272
    let history274 := argument272 :: computed274 :: history272
    let argument276 := app (app (tower 0) q) tailCell
    let argument278 := app (app (app B s) tailCell) argument276
    LOStepsExact 10
      (b06TaggedCallInput (app B q) seed tailCell argument history)
      (b06TaggedCallInput (app B q) cell argument276 argument278 history274) ∧
    decodeB06TaggedCallInput
      (b06TaggedCallInput (app B q) cell argument276 argument278 history274) =
      some (cell, argument276, argument278, history274) := by
  dsimp only
  let q := app B (app B s)
  let tailCell := app (app s (app B q)) cell
  let seed := app (tower 1) q
  let continuation270 := app seed tailCell
  let argument272 := app cell continuation270
  let history272 := app (app q tailCell) continuation270 ::
    argument :: history
  let computed274 := app (app q continuation270) argument272
  let history274 := argument272 :: computed274 :: history272
  let argument276 := app (app (tower 0) q) tailCell
  let argument278 := app (app (app B s) tailCell) argument276
  have h₁ := b06NestedTaggedDispatch_step268_to_step272
    q cell seed argument history
  have h₂ := b06NestedTaggedDispatch_step272_to_step274
    q cell argument history
  have h₃ := b06NestedTaggedDispatch_step274_to_step278
    cell history274
  constructor
  · simpa [q, tailCell, seed, continuation270, argument272, history272,
      computed274, history274, argument276, argument278, tower, A, B,
      b06TaggedCallInput, applyLOArguments, List.append_assoc] using
      loStepsExact_trans h₁.1 (loStepsExact_trans h₂.1 h₃.1)
  · simpa [q, tailCell, seed, continuation270, argument272, history272,
      computed274, history274, argument276, argument278, tower, A, B,
      b06TaggedCallInput] using h₃.2

/-- After peeling any finite Bq-tagged cell nest to the tower-one seed, the
known ten-step seed readback reaches the step-278 configuration. -/
theorem b06NestedTaggedDispatch_bq_cell_ladder_n_to_step278
    (cell argument : Tpl) (history : List Tpl) (depth : Nat) :
    let q := app B (app B s)
    let seed := app (tower 1) q
    let tailCell := app (app s (app B q)) cell
    let run := b06BqCellLadderRunData q cell seed depth argument history
    let continuation270 := app seed tailCell
    let argument272 := app cell continuation270
    let history272 := app (app q tailCell) continuation270 :: run.1 :: run.2
    let computed274 := app (app q continuation270) argument272
    let history274 := argument272 :: computed274 :: history272
    let argument276 := app (app (tower 0) q) tailCell
    let argument278 := app (app (app B s) tailCell) argument276
    LOStepsExact (6 * depth + 10)
      (b06TaggedCallInput (app B q) (b06CellNest q depth seed)
        tailCell argument history)
      (b06TaggedCallInput (app B q) cell argument276 argument278 history274) ∧
    decodeB06TaggedCallInput
      (b06TaggedCallInput (app B q) cell argument276 argument278 history274) =
      some (cell, argument276, argument278, history274) := by
  dsimp only
  let q := app B (app B s)
  let seed := app (tower 1) q
  let tailCell := app (app s (app B q)) cell
  let run := b06BqCellLadderRunData q cell seed depth argument history
  let continuation270 := app seed tailCell
  let argument272 := app cell continuation270
  let history272 := app (app q tailCell) continuation270 :: run.1 :: run.2
  let computed274 := app (app q continuation270) argument272
  let history274 := argument272 :: computed274 :: history272
  let argument276 := app (app (tower 0) q) tailCell
  let argument278 := app (app (app B s) tailCell) argument276
  have hLadder := b06NestedTaggedDispatch_bq_cell_ladder_n_six_contractions
    q cell seed argument history depth
  have hSeed := b06NestedTaggedDispatch_step268_to_step278
    cell run.1 run.2
  constructor
  · have hpath := loStepsExact_trans hLadder.1 hSeed.1
    simpa [q, seed, tailCell, run, continuation270, argument272,
      history272, computed274, history274, argument276, argument278,
      b06CellNest, b06BqCellLadderRunData, tower, b06TaggedCallInput,
      B, applyLOArguments, List.append_assoc] using hpath
  · simpa [q, seed, tailCell, run, continuation270, argument272,
      history272, computed274, history274, argument276, argument278,
      b06CellNest, b06BqCellLadderRunData, tower, b06TaggedCallInput,
      B, applyLOArguments, List.append_assoc] using hSeed.2

/-- A `T₀ q tailCell` tag exposes the stored B,B,q,tailCell prefix in two
contractions, retaining the remaining call fields in history order. -/
theorem b06NestedTaggedDispatch_T0_tag_two_contractions
    (q cell payload continuation argument : Tpl) (history : List Tpl) :
    let tailCell := app (app s (app B q)) cell
    let tag := app (app (tower 0) q) tailCell
    let computed := app payload continuation
    let historyNext := continuation :: computed :: argument :: history
    LOStepsExact 2
      (b06TaggedCallInput tag payload continuation argument history)
      (b06TaggedCallInput s q (app B q) tailCell historyNext) ∧
    decodeB06TaggedCallInput
      (b06TaggedCallInput s q (app B q) tailCell historyNext) =
      some (q, app B q, tailCell, historyNext) := by
  dsimp only
  let tailCell := app (app s (app B q)) cell
  let tag := app (app (tower 0) q) tailCell
  let computed := app payload continuation
  let historyNext := continuation :: computed :: argument :: history
  have hhead : spineHead tag = s := by
    simp [tag, tailCell, tower, A, spineHead, B]
  have hspine : spineArgs tag = [B, B, q, tailCell] := by
    simp [tag, tailCell, tower, A, spineArgs, B, List.append_assoc]
  have hsplit : spineArgs tag ++
      [continuation, app payload continuation, argument] =
      [B, B, q, tailCell, continuation, computed, argument] := by
    simp [hspine, computed]
  have h := b06TaggedCallInput_two_step_explicit_readback
    tag payload continuation argument B B q history
    [tailCell, continuation, computed, argument]
    s q (app B q) tailCell historyNext
    hhead hsplit
    (by simp [spineHead, B])
    (by simp [spineArgs, B, historyNext, computed, List.append_assoc])
  simpa [tailCell, tag, computed, historyNext, tower, A, B,
    b06TaggedCallInput, applyLOArguments, List.append_assoc] using h

/-- The Bq recurrence followed by the T₀-tag split advances the exact
step-278 state four contractions to an S-tagged `(q,Bq)` state. -/
theorem b06NestedTaggedDispatch_step278_to_step282
    (cell argument : Tpl) (history : List Tpl) :
    let q := app B (app B s)
    let tailCell := app (app s (app B q)) cell
    let tag := app (app (tower 0) q) tailCell
    let payload := app q tag
    let continuation := app cell tag
    let history282 := continuation :: app payload continuation ::
      argument :: history
    LOStepsExact 4
      (b06TaggedCallInput (app B q) cell tag argument history)
      (b06TaggedCallInput s q (app B q) tailCell history282) ∧
    decodeB06TaggedCallInput
      (b06TaggedCallInput s q (app B q) tailCell history282) =
      some (q, app B q, tailCell, history282) := by
  dsimp only
  let q := app B (app B s)
  let tailCell := app (app s (app B q)) cell
  let tag := app (app (tower 0) q) tailCell
  let payload := app q tag
  let continuation := app cell tag
  let history282 := continuation :: app payload continuation ::
    argument :: history
  have h₁ := b06NestedTaggedDispatch_Bq_tag_recurrence
    q cell tag argument history
  have h₂ := b06NestedTaggedDispatch_T0_tag_two_contractions
    q cell payload continuation argument history
  constructor
  · simpa [q, tailCell, tag, payload, continuation, history282,
      tower, A, B, b06TaggedCallInput, applyLOArguments, List.append_assoc]
      using loStepsExact_trans h₁.1 h₂.1
  · simpa [q, tailCell, tag, payload, continuation, history282,
      tower, A, B, b06TaggedCallInput] using h₂.2

/-- The step-282 S-tagged return is the input shape of the existing six-step
Bq-cell macro, giving one exact ten-contraction readback from step 278. -/
theorem b06NestedTaggedDispatch_step278_to_step288
    (cell argument : Tpl) (history : List Tpl) :
    let q := app B (app B s)
    let tailCell := app (app s (app B q)) cell
    let tag := app (app (tower 0) q) tailCell
    let history282 := app cell tag :: app (app q tag) (app cell tag) ::
      argument :: history
    let argument286 := app (app q (app B q)) tailCell
    let payload288 := app q argument286
    let continuation288 := app cell argument286
    let argument288 := app (app q tailCell) argument286
    LOStepsExact 10
      (b06TaggedCallInput (app B q) cell tag argument history)
      (b06TaggedCallInput argument286 payload288 continuation288 argument288 history282) ∧
    decodeB06TaggedCallInput
      (b06TaggedCallInput argument286 payload288 continuation288 argument288 history282) =
      some (payload288, continuation288, argument288, history282) := by
  dsimp only
  let q := app B (app B s)
  let tailCell := app (app s (app B q)) cell
  let tag := app (app (tower 0) q) tailCell
  let history282 := app cell tag :: app (app q tag) (app cell tag) ::
    argument :: history
  let argument286 := app (app q (app B q)) tailCell
  let payload288 := app q argument286
  let continuation288 := app cell argument286
  let argument288 := app (app q tailCell) argument286
  have h₁ := b06NestedTaggedDispatch_step278_to_step282
    cell argument history
  have h₂ := b06NestedTaggedDispatch_Bq_cell_return_six_contractions
    q cell history282
  constructor
  · simpa [q, tailCell, tag, history282, argument286, payload288,
      continuation288, argument288, tower, A, B, b06TaggedCallInput,
      applyLOArguments, List.append_assoc] using loStepsExact_trans h₁.1 h₂.1
  · simpa [q, tailCell, tag, history282, argument286, payload288,
      continuation288, argument288, tower, A, B, b06TaggedCallInput] using h₂.2

/-- The concrete step-288 `q (B q) tailCell` tag has two further two-step
readbacks. The first exposes the stored tail cell and adds the completed
payload/caller argument to history; the second rotates that tail cell into
the tag without changing history. -/
theorem b06NestedTaggedDispatch_step288_to_step292
    (cell : Tpl) (history : List Tpl) :
    let q := app B (app B s)
    let tailCell := app (app s (app B q)) cell
    let argument286 := app (app q (app B q)) tailCell
    let payload288 := app q argument286
    let continuation288 := app cell argument286
    let argument288 := app (app q tailCell) argument286
    let payload290 := app (app B s) (app B q)
    let history290 := app payload288 continuation288 :: argument288 :: history
    let payload292 := app q tailCell
    let continuation292 := app payload290 tailCell
    LOStepsExact 4
      (b06TaggedCallInput argument286 payload288 continuation288 argument288 history)
      (b06TaggedCallInput tailCell payload292 continuation292 continuation288 history290) ∧
    decodeB06TaggedCallInput
      (b06TaggedCallInput tailCell payload292 continuation292 continuation288 history290) =
      some (payload292, continuation292, continuation288, history290) := by
  dsimp only
  let q := app B (app B s)
  let tailCell := app (app s (app B q)) cell
  let argument286 := app (app q (app B q)) tailCell
  let payload288 := app q argument286
  let continuation288 := app cell argument286
  let argument288 := app (app q tailCell) argument286
  let payload290 := app (app B s) (app B q)
  let history290 := app payload288 continuation288 :: argument288 :: history
  let payload292 := app q tailCell
  let continuation292 := app payload290 tailCell
  have h₁ := b06TaggedCallInput_two_step_explicit_readback
    argument286 payload288 continuation288 argument288
    s (app B s) (app B q)
    history
    [tailCell, continuation288, app payload288 continuation288, argument288]
    (app B q) payload290 tailCell continuation288 history290
    (by simp [argument286, q, B, spineHead])
    (by simp [argument286, q, B, spineArgs, List.append_assoc])
    (by rfl)
    (by simp [payload290, history290, B, spineArgs, List.append_assoc])
  have h₂ := b06TaggedCallInput_two_step_explicit_readback
    (app B q) payload290 tailCell continuation288
    s q tailCell history290 [app payload290 tailCell, continuation288]
    tailCell payload292 continuation292 continuation288 history290
    (by simp [B, spineHead])
    (by simp [B, spineArgs, List.append_assoc])
    (by rfl)
    (by simp [payload292, continuation292, spineArgs, List.append_assoc])
  constructor
  · simpa [q, tailCell, argument286, payload288, continuation288,
      argument288, payload290, history290, payload292, continuation292,
      B, b06TaggedCallInput, applyLOArguments, List.append_assoc]
      using loStepsExact_trans h₁.1 h₂.1
  · simpa [q, tailCell, argument286, payload288, continuation288,
      argument288, payload290, history290, payload292, continuation292,
      B, b06TaggedCallInput, applyLOArguments] using h₂.2

/-- Compose the step-278 route with the new four-step continuation. This is a
uniform fourteen-contraction readback, including the precise history update. -/
theorem b06NestedTaggedDispatch_step278_to_step292
    (cell argument : Tpl) (history : List Tpl) :
    let q := app B (app B s)
    let tailCell := app (app s (app B q)) cell
    let tag := app (app (tower 0) q) tailCell
    let history282 := app cell tag :: app (app q tag) (app cell tag) ::
      argument :: history
    let argument286 := app (app q (app B q)) tailCell
    let payload288 := app q argument286
    let continuation288 := app cell argument286
    let argument288 := app (app q tailCell) argument286
    let payload290 := app (app B s) (app B q)
    let history290 := app payload288 continuation288 :: argument288 :: history282
    let payload292 := app q tailCell
    let continuation292 := app payload290 tailCell
    LOStepsExact 14
      (b06TaggedCallInput (app B q) cell tag argument history)
      (b06TaggedCallInput tailCell payload292 continuation292 continuation288 history290) ∧
    decodeB06TaggedCallInput
      (b06TaggedCallInput tailCell payload292 continuation292 continuation288 history290) =
      some (payload292, continuation292, continuation288, history290) := by
  dsimp only
  let q := app B (app B s)
  let tailCell := app (app s (app B q)) cell
  let tag := app (app (tower 0) q) tailCell
  let history282 := app cell tag :: app (app q tag) (app cell tag) ::
    argument :: history
  let argument286 := app (app q (app B q)) tailCell
  let payload288 := app q argument286
  let continuation288 := app cell argument286
  let argument288 := app (app q tailCell) argument286
  let payload290 := app (app B s) (app B q)
  let history290 := app payload288 continuation288 :: argument288 :: history282
  let payload292 := app q tailCell
  let continuation292 := app payload290 tailCell
  have h₁ := b06NestedTaggedDispatch_step278_to_step288 cell argument history
  have h₂ := b06NestedTaggedDispatch_step288_to_step292 cell history282
  constructor
  · simpa [q, tailCell, tag, history282, argument286, payload288,
      continuation288, argument288, payload290, history290, payload292,
      continuation292, tower, A, B, b06TaggedCallInput, applyLOArguments,
      List.append_assoc] using loStepsExact_trans h₁.1 h₂.1
  · simpa [q, tailCell, tag, history282, argument286, payload288,
      continuation288, argument288, payload290, history290, payload292,
      continuation292, tower, A, B, b06TaggedCallInput] using h₂.2

/-- The step-292 `S(Bq)cell` tag first opens its stored cell, then the
resulting bare-S tag uses the continuation spine. Four contractions expose
the repeated `(S,Bq,tailCell)` fields and retain all four computed terms. -/
theorem b06NestedTaggedDispatch_step292_to_step296
    (cell : Tpl) (history : List Tpl) :
    let q := app B (app B s)
    let tailCell := app (app s (app B q)) cell
    let payload290 := app (app B s) (app B q)
    let payload292 := app q tailCell
    let continuation292 := app payload290 tailCell
    let argument292 := app cell (app (app q (app B q)) tailCell)
    let history294 := app payload292 continuation292 :: argument292 :: history
    let argument294 := app cell continuation292
    let history296 := argument294 :: app (app q continuation292) argument294 ::
      history294
    LOStepsExact 4
      (b06TaggedCallInput tailCell payload292 continuation292 argument292 history)
      (b06TaggedCallInput s s (app B q) tailCell history296) ∧
    decodeB06TaggedCallInput
      (b06TaggedCallInput s s (app B q) tailCell history296) =
      some (s, app B q, tailCell, history296) := by
  dsimp only
  let q := app B (app B s)
  let tailCell := app (app s (app B q)) cell
  let payload290 := app (app B s) (app B q)
  let payload292 := app q tailCell
  let continuation292 := app payload290 tailCell
  let argument292 := app cell (app (app q (app B q)) tailCell)
  let history294 := app payload292 continuation292 :: argument292 :: history
  let argument294 := app cell continuation292
  let history296 := argument294 :: app (app q continuation292) argument294 ::
    history294
  have h₁ := b06TaggedCallInput_two_step_explicit_readback
    tailCell payload292 continuation292 argument292
    (app B q) cell continuation292 history
    [app payload292 continuation292, argument292]
    s q continuation292 argument294 history294
    (by simp [tailCell, B, spineHead])
    (by simp [tailCell, B, spineArgs, List.append_assoc])
    (by simp [B, spineHead])
    (by simp [history294, argument294, B, spineArgs, List.append_assoc])
  have h₂ := b06TaggedCallInput_two_step_explicit_readback
    s q continuation292 argument294
    continuation292 (app q continuation292) argument294
    history294 []
    s s (app B q) tailCell history296
    (by rfl)
    (by simp [spineArgs, List.append_assoc])
    (by simp [continuation292, payload290, B, spineHead])
    (by simp [continuation292, payload290, history296, tailCell,
      B, spineArgs, List.append_assoc])
  constructor
  · simpa [q, tailCell, payload290, payload292, continuation292,
      argument292, history294, argument294, history296, B,
      b06TaggedCallInput, applyLOArguments, List.append_assoc]
      using loStepsExact_trans h₁.1 h₂.1
  · simpa [q, tailCell, payload290, payload292, continuation292,
      argument292, history294, argument294, history296, B,
      b06TaggedCallInput, applyLOArguments] using h₂.2

/-- The step-292 to step-296 local macro composes with the prior 14-step
route, yielding an exact 18-contraction theorem from step 278. -/
theorem b06NestedTaggedDispatch_step278_to_step296
    (cell argument : Tpl) (history : List Tpl) :
    let q := app B (app B s)
    let tailCell := app (app s (app B q)) cell
    let tag := app (app (tower 0) q) tailCell
    let history282 := app cell tag :: app (app q tag) (app cell tag) ::
      argument :: history
    let argument286 := app (app q (app B q)) tailCell
    let payload288 := app q argument286
    let continuation288 := app cell argument286
    let argument288 := app (app q tailCell) argument286
    let payload290 := app (app B s) (app B q)
    let history290 := app payload288 continuation288 :: argument288 :: history282
    let payload292 := app q tailCell
    let continuation292 := app payload290 tailCell
    let argument292 := continuation288
    let history294 := app payload292 continuation292 :: argument292 :: history290
    let argument294 := app cell continuation292
    let history296 := argument294 :: app (app q continuation292) argument294 ::
      history294
    LOStepsExact 18
      (b06TaggedCallInput (app B q) cell tag argument history)
      (b06TaggedCallInput s s (app B q) tailCell history296) ∧
    decodeB06TaggedCallInput
      (b06TaggedCallInput s s (app B q) tailCell history296) =
      some (s, app B q, tailCell, history296) := by
  dsimp only
  let q := app B (app B s)
  let tailCell := app (app s (app B q)) cell
  let tag := app (app (tower 0) q) tailCell
  let history282 := app cell tag :: app (app q tag) (app cell tag) ::
    argument :: history
  let argument286 := app (app q (app B q)) tailCell
  let payload288 := app q argument286
  let continuation288 := app cell argument286
  let argument288 := app (app q tailCell) argument286
  let payload290 := app (app B s) (app B q)
  let history290 := app payload288 continuation288 :: argument288 :: history282
  let payload292 := app q tailCell
  let continuation292 := app payload290 tailCell
  let argument292 := continuation288
  let history294 := app payload292 continuation292 :: argument292 :: history290
  let argument294 := app cell continuation292
  let history296 := argument294 :: app (app q continuation292) argument294 ::
    history294
  have h₁ := b06NestedTaggedDispatch_step278_to_step292 cell argument history
  have h₂ := b06NestedTaggedDispatch_step292_to_step296 cell history290
  constructor
  · simpa [q, tailCell, tag, history282, argument286, payload288,
      continuation288, argument288, payload290, history290, payload292,
      continuation292, argument292, history294, argument294, history296,
      tower, A, B, b06TaggedCallInput, applyLOArguments, List.append_assoc]
      using loStepsExact_trans h₁.1 h₂.1
  · simpa [q, tailCell, tag, history282, argument286, payload288,
      continuation288, argument288, payload290, history290, payload292,
      continuation292, argument292, history294, argument294, history296,
      tower, A, B, b06TaggedCallInput] using h₂.2

/-- The step-296 `S,S,Bq,tailCell` state undergoes two exact tag splits.
They return to the Bq-tagged call grammar with the stored cell moved into
the continuation and no history change. -/
theorem b06NestedTaggedDispatch_step296_to_step300
    (cell : Tpl) (history : List Tpl) :
    let q := app B (app B s)
    let tailCell := app (app s (app B q)) cell
    let argument298 := app (app s (app B q)) tailCell
    let argument300 := app (app q tailCell) argument298
    LOStepsExact 4
      (b06TaggedCallInput s s (app B q) tailCell history)
      (b06TaggedCallInput (app B q) cell argument298 argument300 history) ∧
    decodeB06TaggedCallInput
      (b06TaggedCallInput (app B q) cell argument298 argument300 history) =
      some (cell, argument298, argument300, history) := by
  dsimp only
  let q := app B (app B s)
  let tailCell := app (app s (app B q)) cell
  let argument298 := app (app s (app B q)) tailCell
  let argument300 := app (app q tailCell) argument298
  have h₁ := b06TaggedCallInput_two_step_explicit_readback
    s s (app B q) tailCell
    (app B q) (app s (app B q)) tailCell history []
    s q tailCell argument298 history
    (by rfl)
    (by simp [B, spineArgs, List.append_assoc])
    (by simp [B, spineHead])
    (by simp [argument298, B, spineArgs, List.append_assoc])
  have h₂ := b06TaggedCallInput_two_step_explicit_readback
    s q tailCell argument298
    tailCell (app q tailCell) argument298 history []
    (app B q) cell argument298 argument300 history
    (by rfl)
    (by simp [B, spineArgs, List.append_assoc])
    (by simp [tailCell, B, spineHead])
    (by simp [argument300, tailCell, B, spineArgs, List.append_assoc])
  constructor
  · simpa [q, tailCell, argument298, argument300, B,
      b06TaggedCallInput, applyLOArguments, List.append_assoc]
      using loStepsExact_trans h₁.1 h₂.1
  · simpa [q, tailCell, argument298, argument300, B,
      b06TaggedCallInput, applyLOArguments] using h₂.2

/-- Compose the eighteen-contraction route with the step-296 tag splits. -/
theorem b06NestedTaggedDispatch_step278_to_step300
    (cell argument : Tpl) (history : List Tpl) :
    let q := app B (app B s)
    let tailCell := app (app s (app B q)) cell
    let tag := app (app (tower 0) q) tailCell
    let history282 := app cell tag :: app (app q tag) (app cell tag) ::
      argument :: history
    let argument286 := app (app q (app B q)) tailCell
    let payload288 := app q argument286
    let continuation288 := app cell argument286
    let argument288 := app (app q tailCell) argument286
    let payload290 := app (app B s) (app B q)
    let history290 := app payload288 continuation288 :: argument288 :: history282
    let payload292 := app q tailCell
    let continuation292 := app payload290 tailCell
    let history294 := app payload292 continuation292 :: continuation288 :: history290
    let argument294 := app cell continuation292
    let history296 := argument294 :: app (app q continuation292) argument294 ::
      history294
    let argument298 := app (app s (app B q)) tailCell
    let argument300 := app (app q tailCell) argument298
    LOStepsExact 22
      (b06TaggedCallInput (app B q) cell tag argument history)
      (b06TaggedCallInput (app B q) cell argument298 argument300 history296) ∧
    decodeB06TaggedCallInput
      (b06TaggedCallInput (app B q) cell argument298 argument300 history296) =
      some (cell, argument298, argument300, history296) := by
  dsimp only
  let q := app B (app B s)
  let tailCell := app (app s (app B q)) cell
  let tag := app (app (tower 0) q) tailCell
  let history282 := app cell tag :: app (app q tag) (app cell tag) ::
    argument :: history
  let argument286 := app (app q (app B q)) tailCell
  let payload288 := app q argument286
  let continuation288 := app cell argument286
  let argument288 := app (app q tailCell) argument286
  let payload290 := app (app B s) (app B q)
  let history290 := app payload288 continuation288 :: argument288 :: history282
  let payload292 := app q tailCell
  let continuation292 := app payload290 tailCell
  let history294 := app payload292 continuation292 :: continuation288 :: history290
  let argument294 := app cell continuation292
  let history296 := argument294 :: app (app q continuation292) argument294 ::
    history294
  let argument298 := app (app s (app B q)) tailCell
  let argument300 := app (app q tailCell) argument298
  have h₁ := b06NestedTaggedDispatch_step278_to_step296 cell argument history
  have h₂ := b06NestedTaggedDispatch_step296_to_step300 cell history296
  constructor
  · simpa [q, tailCell, tag, history282, argument286, payload288,
      continuation288, argument288, payload290, history290, payload292,
      continuation292, history294, argument294, history296, argument298,
      argument300, tower, A, B, b06TaggedCallInput, applyLOArguments,
      List.append_assoc] using loStepsExact_trans h₁.1 h₂.1
  · simpa [q, tailCell, tag, history282, argument286, payload288,
      continuation288, argument288, payload290, history290, payload292,
      continuation292, history294, argument294, history296, argument298,
      argument300, tower, A, B, b06TaggedCallInput] using h₂.2

/-- At step 300, the existing Bq-tag and stored-cell tag rules compose into
four contractions, returning to an S-tagged state and adding two history
terms. -/
theorem b06NestedTaggedDispatch_step300_to_step304
    (cell : Tpl) (history : List Tpl) :
    let q := app B (app B s)
    let tailCell := app (app s (app B q)) cell
    let argument298 := app (app s (app B q)) tailCell
    let argument300 := app (app q tailCell) argument298
    let payload302 := app q argument298
    let continuation302 := app cell argument298
    let argument304 := app tailCell continuation302
    let history304 := app payload302 continuation302 :: argument300 :: history
    LOStepsExact 4
      (b06TaggedCallInput (app B q) cell argument298 argument300 history)
      (b06TaggedCallInput s q continuation302 argument304 history304) ∧
    decodeB06TaggedCallInput
      (b06TaggedCallInput s q continuation302 argument304 history304) =
      some (q, continuation302, argument304, history304) := by
  dsimp only
  let q := app B (app B s)
  let tailCell := app (app s (app B q)) cell
  let argument298 := app (app s (app B q)) tailCell
  let argument300 := app (app q tailCell) argument298
  let payload302 := app q argument298
  let continuation302 := app cell argument298
  let argument304 := app tailCell continuation302
  let history304 := app payload302 continuation302 :: argument300 :: history
  have h₁ := b06NestedTaggedDispatch_Bq_tag_two_contractions
    q cell argument298 argument300 history
  have h₂ := b06NestedTaggedDispatch_S_Bq_tag_two_contractions
    q tailCell payload302 continuation302 argument300 history
  constructor
  · simpa [q, tailCell, argument298, argument300, payload302,
      continuation302, argument304, history304, B, b06TaggedCallInput,
      applyLOArguments, List.append_assoc] using loStepsExact_trans h₁.1 h₂.1
  · simpa [q, tailCell, argument298, argument300, payload302,
      continuation302, argument304, history304, B, b06TaggedCallInput]
      using h₂.2

/-- Compose the step-300 return with the two existing tag rules. -/
theorem b06NestedTaggedDispatch_step278_to_step304
    (cell argument : Tpl) (history : List Tpl) :
    let q := app B (app B s)
    let tailCell := app (app s (app B q)) cell
    let tag := app (app (tower 0) q) tailCell
    let history282 := app cell tag :: app (app q tag) (app cell tag) ::
      argument :: history
    let argument286 := app (app q (app B q)) tailCell
    let payload288 := app q argument286
    let continuation288 := app cell argument286
    let argument288 := app (app q tailCell) argument286
    let payload290 := app (app B s) (app B q)
    let history290 := app payload288 continuation288 :: argument288 :: history282
    let payload292 := app q tailCell
    let continuation292 := app payload290 tailCell
    let history294 := app payload292 continuation292 :: continuation288 :: history290
    let argument294 := app cell continuation292
    let history296 := argument294 :: app (app q continuation292) argument294 ::
      history294
    let argument298 := app (app s (app B q)) tailCell
    let argument300 := app (app q tailCell) argument298
    let payload302 := app q argument298
    let continuation302 := app cell argument298
    let argument304 := app tailCell continuation302
    let history304 := app payload302 continuation302 :: argument300 :: history296
    LOStepsExact 26
      (b06TaggedCallInput (app B q) cell tag argument history)
      (b06TaggedCallInput s q continuation302 argument304 history304) ∧
    decodeB06TaggedCallInput
      (b06TaggedCallInput s q continuation302 argument304 history304) =
      some (q, continuation302, argument304, history304) := by
  dsimp only
  let q := app B (app B s)
  let tailCell := app (app s (app B q)) cell
  let tag := app (app (tower 0) q) tailCell
  let history282 := app cell tag :: app (app q tag) (app cell tag) ::
    argument :: history
  let argument286 := app (app q (app B q)) tailCell
  let payload288 := app q argument286
  let continuation288 := app cell argument286
  let argument288 := app (app q tailCell) argument286
  let payload290 := app (app B s) (app B q)
  let history290 := app payload288 continuation288 :: argument288 :: history282
  let payload292 := app q tailCell
  let continuation292 := app payload290 tailCell
  let history294 := app payload292 continuation292 :: continuation288 :: history290
  let argument294 := app cell continuation292
  let history296 := argument294 :: app (app q continuation292) argument294 ::
    history294
  let argument298 := app (app s (app B q)) tailCell
  let argument300 := app (app q tailCell) argument298
  let payload302 := app q argument298
  let continuation302 := app cell argument298
  let argument304 := app tailCell continuation302
  let history304 := app payload302 continuation302 :: argument300 :: history296
  have h₁ := b06NestedTaggedDispatch_step278_to_step300 cell argument history
  have h₂ := b06NestedTaggedDispatch_step300_to_step304 cell history296
  constructor
  · simpa [q, tailCell, tag, history282, argument286, payload288,
      continuation288, argument288, payload290, history290, payload292,
      continuation292, history294, argument294, history296, argument298,
      argument300, payload302, continuation302, argument304, history304,
      tower, A, B, b06TaggedCallInput, applyLOArguments, List.append_assoc]
      using loStepsExact_trans h₁.1 h₂.1
  · simpa [q, tailCell, tag, history282, argument286, payload288,
      continuation288, argument288, payload290, history290, payload292,
      continuation292, history294, argument294, history296, argument298,
      argument300, payload302, continuation302, argument304, history304,
      tower, A, B, b06TaggedCallInput] using h₂.2

/-- When an S-tagged call stores a continuation with spine
`S (B q) cell tail`, two strict-LO contractions expose the stored cell and
tail as the next decoded fields. The generated application is prepended to
the retained history. -/
theorem b06NestedTaggedDispatch_S_tag_stored_cell_tail_two_contractions
    (q cell tail payload argument : Tpl) (history : List Tpl) :
    let continuation := app (app (app s (app B q)) cell) tail
    LOStepsExact 2
      (b06TaggedCallInput s payload continuation argument history)
      (b06TaggedCallInput (app B q) cell tail argument
        (app (app payload continuation) argument :: history)) ∧
    decodeB06TaggedCallInput
      (b06TaggedCallInput (app B q) cell tail argument
        (app (app payload continuation) argument :: history)) =
      some (cell, tail, argument,
        app (app payload continuation) argument :: history) := by
  dsimp only
  let continuation := app (app (app s (app B q)) cell) tail
  have h := b06TaggedCallInput_two_step_explicit_readback
    s payload continuation argument
    continuation (app payload continuation) argument history []
    (app B q) cell tail argument
    (app (app payload continuation) argument :: history)
    (by simp [spineHead])
    (by simp [spineArgs, List.append_assoc])
    (by simp [continuation, spineHead])
    (by simp [continuation, spineArgs, B, List.append_assoc])
  simpa [continuation, b06TaggedCallInput, applyLOArguments, B,
    List.cons_append, List.append_assoc] using h

/-- With a stored cell of shape `S (B q) cell`, the finite route from step
278 composes with the stored-spine successor above to reach step 306. This
is uniform in the cell payload, caller argument, and retained history; it
does not assert that this shape is preserved at the next transition. -/
theorem b06NestedTaggedDispatch_step278_to_step306
    (cell argument : Tpl) (history : List Tpl) :
    let q := app B (app B s)
    let storedCell := app (app s (app B q)) cell
    let tailCell := app (app s (app B q)) storedCell
    let tag := app (app (tower 0) q) tailCell
    let history282 := app storedCell tag :: app (app q tag) (app storedCell tag) ::
      argument :: history
    let argument286 := app (app q (app B q)) tailCell
    let payload288 := app q argument286
    let continuation288 := app storedCell argument286
    let argument288 := app (app q tailCell) argument286
    let payload290 := app (app B s) (app B q)
    let history290 := app payload288 continuation288 :: argument288 :: history282
    let payload292 := app q tailCell
    let continuation292 := app payload290 tailCell
    let history294 := app payload292 continuation292 :: continuation288 :: history290
    let argument294 := app storedCell continuation292
    let history296 := argument294 :: app (app q continuation292) argument294 ::
      history294
    let argument298 := app (app s (app B q)) tailCell
    let argument300 := app (app q tailCell) argument298
    let payload302 := app q argument298
    let continuation302 := app storedCell argument298
    let argument304 := app tailCell continuation302
    let history304 := app payload302 continuation302 :: argument300 :: history296
    let history306 := app (app q continuation302) argument304 :: history304
    LOStepsExact 28
      (b06TaggedCallInput (app B q) storedCell tag argument history)
      (b06TaggedCallInput (app B q) cell argument298 argument304 history306) ∧
    decodeB06TaggedCallInput
      (b06TaggedCallInput (app B q) cell argument298 argument304 history306) =
      some (cell, argument298, argument304, history306) := by
  dsimp only
  let q := app B (app B s)
  let storedCell := app (app s (app B q)) cell
  let tailCell := app (app s (app B q)) storedCell
  let tag := app (app (tower 0) q) tailCell
  let history282 := app storedCell tag :: app (app q tag) (app storedCell tag) ::
    argument :: history
  let argument286 := app (app q (app B q)) tailCell
  let payload288 := app q argument286
  let continuation288 := app storedCell argument286
  let argument288 := app (app q tailCell) argument286
  let payload290 := app (app B s) (app B q)
  let history290 := app payload288 continuation288 :: argument288 :: history282
  let payload292 := app q tailCell
  let continuation292 := app payload290 tailCell
  let history294 := app payload292 continuation292 :: continuation288 :: history290
  let argument294 := app storedCell continuation292
  let history296 := argument294 :: app (app q continuation292) argument294 ::
    history294
  let argument298 := app (app s (app B q)) tailCell
  let argument300 := app (app q tailCell) argument298
  let payload302 := app q argument298
  let continuation302 := app storedCell argument298
  let argument304 := app tailCell continuation302
  let history304 := app payload302 continuation302 :: argument300 :: history296
  let history306 := app (app q continuation302) argument304 :: history304
  have h₁ := b06NestedTaggedDispatch_step278_to_step304
    storedCell argument history
  have h₂ := b06NestedTaggedDispatch_S_tag_stored_cell_tail_two_contractions
    q cell argument298 q argument304 history304
  constructor
  · simpa [q, storedCell, tailCell, tag, history282, argument286,
      payload288, continuation288, argument288, payload290, history290,
      payload292, continuation292, history294, argument294, history296,
      argument298, argument300, payload302, continuation302, argument304,
      history304, history306, tower, A, B, b06TaggedCallInput,
      applyLOArguments, List.append_assoc] using loStepsExact_trans h₁.1 h₂.1
  · simpa [q, storedCell, tailCell, tag, history282, argument286,
      payload288, continuation288, argument288, payload290, history290,
      payload292, continuation292, history294, argument294, history296,
      argument298, argument300, payload302, continuation302, argument304,
      history304, history306, tower, A, B, b06TaggedCallInput]
      using h₂.2

/-- The step-306 state returns through the Bq tag and stored S(Bq) tail
to a step-310 S-tagged call. Together with the 28-step route, this proves
an exact 32-contraction path uniformly in the stored payload, caller
argument, and initial history. No invariant beyond this endpoint is claimed. -/
theorem b06NestedTaggedDispatch_step278_to_step310
    (cell argument : Tpl) (history : List Tpl) :
    let q := app B (app B s)
    let storedCell := app (app s (app B q)) cell
    let tailCell := app (app s (app B q)) storedCell
    let tag := app (app (tower 0) q) tailCell
    let history282 := app storedCell tag :: app (app q tag) (app storedCell tag) ::
      argument :: history
    let argument286 := app (app q (app B q)) tailCell
    let payload288 := app q argument286
    let continuation288 := app storedCell argument286
    let argument288 := app (app q tailCell) argument286
    let payload290 := app (app B s) (app B q)
    let history290 := app payload288 continuation288 :: argument288 :: history282
    let payload292 := app q tailCell
    let continuation292 := app payload290 tailCell
    let history294 := app payload292 continuation292 :: continuation288 :: history290
    let argument294 := app storedCell continuation292
    let history296 := argument294 :: app (app q continuation292) argument294 ::
      history294
    let argument298 := app (app s (app B q)) tailCell
    let argument300 := app (app q tailCell) argument298
    let payload302 := app q argument298
    let continuation302 := app storedCell argument298
    let argument304 := app tailCell continuation302
    let history304 := app payload302 continuation302 :: argument300 :: history296
    let history306 := app (app q continuation302) argument304 :: history304
    let history310 := app (app q argument298) (app cell argument298) ::
      argument304 :: history306
    LOStepsExact 32
      (b06TaggedCallInput (app B q) storedCell tag argument history)
      (b06TaggedCallInput s q (app cell argument298)
        (app tailCell (app cell argument298)) history310) ∧
    decodeB06TaggedCallInput
      (b06TaggedCallInput s q (app cell argument298)
        (app tailCell (app cell argument298)) history310) =
      some (q, app cell argument298,
        app tailCell (app cell argument298), history310) := by
  dsimp only
  let q := app B (app B s)
  let storedCell := app (app s (app B q)) cell
  let tailCell := app (app s (app B q)) storedCell
  let tag := app (app (tower 0) q) tailCell
  let history282 := app storedCell tag :: app (app q tag) (app storedCell tag) ::
    argument :: history
  let argument286 := app (app q (app B q)) tailCell
  let payload288 := app q argument286
  let continuation288 := app storedCell argument286
  let argument288 := app (app q tailCell) argument286
  let payload290 := app (app B s) (app B q)
  let history290 := app payload288 continuation288 :: argument288 :: history282
  let payload292 := app q tailCell
  let continuation292 := app payload290 tailCell
  let history294 := app payload292 continuation292 :: continuation288 :: history290
  let argument294 := app storedCell continuation292
  let history296 := argument294 :: app (app q continuation292) argument294 ::
    history294
  let argument298 := app (app s (app B q)) tailCell
  let argument300 := app (app q tailCell) argument298
  let payload302 := app q argument298
  let continuation302 := app storedCell argument298
  let argument304 := app tailCell continuation302
  let history304 := app payload302 continuation302 :: argument300 :: history296
  let history306 := app (app q continuation302) argument304 :: history304
  let history310 := app (app q argument298) (app cell argument298) ::
    argument304 :: history306
  have h₁ := b06NestedTaggedDispatch_step278_to_step306 cell argument history
  have h₂ := b06NestedTaggedDispatch_Bq_tag_two_contractions
    q cell argument298 argument304 history306
  have h₃ := b06NestedTaggedDispatch_S_Bq_tag_two_contractions
    q tailCell (app q argument298) (app cell argument298) argument304 history306
  constructor
  · simpa [q, storedCell, tailCell, tag, history282, argument286,
      payload288, continuation288, argument288, payload290, history290,
      payload292, continuation292, history294, argument294, history296,
      argument298, argument300, payload302, continuation302, argument304,
      history304, history306, history310, tower, A, B, b06TaggedCallInput,
      applyLOArguments, List.append_assoc]
      using loStepsExact_trans (loStepsExact_trans h₁.1 h₂.1) h₃.1
  · simpa [q, storedCell, tailCell, tag, history282, argument286,
      payload288, continuation288, argument288, payload290, history290,
      payload292, continuation292, history294, argument294, history296,
      argument298, argument300, payload302, continuation302, argument304,
      history304, history306, history310, tower, A, B, b06TaggedCallInput]
      using h₃.2

/-- Compose the exact step-278 readback with an arbitrary-depth stored-cell
return. This proves one finite path to the step-234 frame for each depth; it
does not assert that the returned frame regenerates the starting state. -/
def b06NestedTaggedDispatch_base_to_step234_generated_prefix
    (argument q seed base : Tpl) (depth : Nat) : List Tpl :=
  let storedCell := app (app s (app B q)) base
  let routeTail := app (app s (app B q)) storedCell
  let tag := app (app (tower 0) q) routeTail
  let argument286 := app (app q (app B q)) routeTail
  let payload288 := app q argument286
  let continuation288 := app storedCell argument286
  let argument288 := app (app q routeTail) argument286
  let payload290 := app (app B s) (app B q)
  let payload292 := app q routeTail
  let continuation292 := app payload290 routeTail
  let argument294 := app storedCell continuation292
  let argument298 := app (app s (app B q)) routeTail
  let argument300 := app (app q routeTail) argument298
  let payload302 := app q argument298
  let continuation302 := app storedCell argument298
  let argument304 := app routeTail continuation302
  let argument310 := app routeTail (app base argument298)
  let inner := app (app s (app B q)) routeTail
  let continuation := app seed inner
  let computed := app (app (tower 0) q) inner
  let argument218 := app (app (app B s) inner) computed
  let payload218 := app q computed
  let continuation218 := app routeTail computed
  let argument222 := app (app q (app B q)) inner
  let argument224 := app (app q inner) argument222
  let p := app (app B s) (app B q)
  let argument228 := app routeTail argument222
  let argument234 := app routeTail (app p inner)
  let runEmpty :=
    b06CellLadderRunData q seed routeTail depth argument310 []
  let prefixReturn : List Tpl :=
    [argument234, app (app q (app p inner)) argument234,
      app (app q inner) (app p inner), argument228,
      app (app q argument222) argument228, argument224,
      continuation218, app payload218 continuation218, argument218,
      runEmpty.1, app (app q continuation) runEmpty.1]
  let prefix310 : List Tpl :=
    [app (app q argument298) (app base argument298), argument304,
      app (app q continuation302) argument304,
      app payload302 continuation302, argument300, argument294,
      app (app q continuation292) argument294,
      app payload292 continuation292, continuation288,
      app payload288 continuation288, argument288, app storedCell tag,
      app (app q tag) (app storedCell tag), argument]
  prefixReturn ++
    b06CellLadderRunData_generated_prefix q seed routeTail depth argument310 ++
    prefix310

def b06NestedTaggedDispatch_step278_to_step234_generated_prefix
    (argument : Tpl) (depth : Nat) : List Tpl :=
  let q := app B (app B s)
  let seed := app (app B (tower 0)) q
  let base := b06CellNest q depth seed
  b06NestedTaggedDispatch_base_to_step234_generated_prefix
    argument q seed base depth

theorem b06NestedTaggedDispatch_step278_then_cell_ladder_n_to_step234
    (argument : Tpl) (history : List Tpl) (depth : Nat) :
    let q := app B (app B s)
    let seed := app (app B (tower 0)) q
    let base := b06CellNest q depth seed
    let storedCell := app (app s (app B q)) base
    let routeTail := app (app s (app B q)) storedCell
    let tag := app (app (tower 0) q) routeTail
    let history282 := app storedCell tag :: app (app q tag) (app storedCell tag) ::
      argument :: history
    let argument286 := app (app q (app B q)) routeTail
    let payload288 := app q argument286
    let continuation288 := app storedCell argument286
    let argument288 := app (app q routeTail) argument286
    let payload290 := app (app B s) (app B q)
    let history290 := app payload288 continuation288 :: argument288 :: history282
    let payload292 := app q routeTail
    let continuation292 := app payload290 routeTail
    let history294 := app payload292 continuation292 :: continuation288 :: history290
    let argument294 := app storedCell continuation292
    let history296 := argument294 :: app (app q continuation292) argument294 :: history294
    let argument298 := app (app s (app B q)) routeTail
    let argument300 := app (app q routeTail) argument298
    let payload302 := app q argument298
    let continuation302 := app storedCell argument298
    let argument304 := app routeTail continuation302
    let history304 := app payload302 continuation302 :: argument300 :: history296
    let history306 := app (app q continuation302) argument304 :: history304
    let history310 := app (app q argument298) (app base argument298) ::
      argument304 :: history306
    let argument310 := app routeTail (app base argument298)
    let run := b06CellLadderRunData q seed routeTail depth argument310 history310
    let inner := app (app s (app B q)) routeTail
    let continuation := app seed inner
    let computed := app (app (tower 0) q) inner
    let argument218 := app (app (app B s) inner) computed
    let history218 := run.1 :: app (app q continuation) run.1 :: run.2
    let payload218 := app q computed
    let continuation218 := app routeTail computed
    let history220 := continuation218 :: app payload218 continuation218 ::
      argument218 :: history218
    let argument222 := app (app q (app B q)) inner
    let argument224 := app (app q inner) argument222
    let p := app (app B s) (app B q)
    let argument228 := app routeTail argument222
    let history228 := app (app q argument222) argument228 ::
      argument224 :: history220
    let history232 := app (app q inner) (app p inner) ::
      argument228 :: history228
    let argument234 := app routeTail (app p inner)
    let history234 := argument234 :: app (app q (app p inner)) argument234 :: history232
    ∃ historyOut,
      LOStepsExact (6 * depth + 56)
        (b06TaggedCallInput (app B q) storedCell tag argument history)
        (b06Step234Frame depth historyOut) ∧
      historyOut.length = history.length + 3 * depth + 25 ∧
      historyOut =
        b06NestedTaggedDispatch_base_to_step234_generated_prefix
          argument q seed base depth ++ history := by
  dsimp only
  let q := app B (app B s)
  let seed := app (app B (tower 0)) q
  let base := b06CellNest q depth seed
  let storedCell := app (app s (app B q)) base
  let routeTail := app (app s (app B q)) storedCell
  let tag := app (app (tower 0) q) routeTail
  let history282 := app storedCell tag :: app (app q tag) (app storedCell tag) ::
    argument :: history
  let argument286 := app (app q (app B q)) routeTail
  let payload288 := app q argument286
  let continuation288 := app storedCell argument286
  let argument288 := app (app q routeTail) argument286
  let payload290 := app (app B s) (app B q)
  let history290 := app payload288 continuation288 :: argument288 :: history282
  let payload292 := app q routeTail
  let continuation292 := app payload290 routeTail
  let history294 := app payload292 continuation292 :: continuation288 :: history290
  let argument294 := app storedCell continuation292
  let history296 := argument294 :: app (app q continuation292) argument294 :: history294
  let argument298 := app (app s (app B q)) routeTail
  let argument300 := app (app q routeTail) argument298
  let payload302 := app q argument298
  let continuation302 := app storedCell argument298
  let argument304 := app routeTail continuation302
  let history304 := app payload302 continuation302 :: argument300 :: history296
  let history306 := app (app q continuation302) argument304 :: history304
  let history310 := app (app q argument298) (app base argument298) ::
    argument304 :: history306
  let argument310 := app routeTail (app base argument298)
  let run := b06CellLadderRunData q seed routeTail depth argument310 history310
  let runEmpty := b06CellLadderRunData q seed routeTail depth argument310 []
  let runGeneratedPrefix :=
    b06CellLadderRunData_generated_prefix q seed routeTail depth argument310
  let inner := app (app s (app B q)) routeTail
  let continuation := app seed inner
  let computed := app (app (tower 0) q) inner
  let argument218 := app (app (app B s) inner) computed
  let history218 := run.1 :: app (app q continuation) run.1 :: run.2
  let payload218 := app q computed
  let continuation218 := app routeTail computed
  let history220 := continuation218 :: app payload218 continuation218 ::
    argument218 :: history218
  let argument222 := app (app q (app B q)) inner
  let argument224 := app (app q inner) argument222
  let p := app (app B s) (app B q)
  let argument228 := app routeTail argument222
  let history228 := app (app q argument222) argument228 ::
    argument224 :: history220
  let history232 := app (app q inner) (app p inner) ::
    argument228 :: history228
  let argument234 := app routeTail (app p inner)
  let history234 := argument234 :: app (app q (app p inner)) argument234 :: history232
  let prefix310 : List Tpl :=
    [app (app q argument298) (app base argument298), argument304,
      app (app q continuation302) argument304,
      app payload302 continuation302, argument300, argument294,
      app (app q continuation292) argument294,
      app payload292 continuation292, continuation288,
      app payload288 continuation288, argument288, app storedCell tag,
      app (app q tag) (app storedCell tag), argument]
  let prefixReturn : List Tpl :=
    [argument234, app (app q (app p inner)) argument234,
      app (app q inner) (app p inner), argument228,
      app (app q argument222) argument228, argument224,
      continuation218, app payload218 continuation218, argument218,
      runEmpty.1, app (app q continuation) runEmpty.1]
  have hRunArgument : run.1 = runEmpty.1 := by
    exact b06CellLadderRunData_argument_independent q seed routeTail depth
      argument310 history310 []
  have hRunSuffix : run.2 = runGeneratedPrefix ++ history310 := by
    exact b06CellLadderRunData_eq_generated_prefix_append_history
      q seed routeTail depth argument310 history310
  have hHistory310 : history310 = prefix310 ++ history := by
    simp [prefix310, history310, history306, history304, history296,
      history294, history290, history282, List.append_assoc]
  have hRunSuffix' : run.2 = runGeneratedPrefix ++ prefix310 ++ history := by
    rw [hRunSuffix, hHistory310]
    simp [List.append_assoc]
  have hHistoryOut : history234 =
      prefixReturn ++ runGeneratedPrefix ++ prefix310 ++ history := by
    simp [prefixReturn, history234, history232, history228, history220,
      history218, run, hRunArgument, hRunSuffix', List.append_assoc]
  have hCanonicalPrefix :
      b06NestedTaggedDispatch_base_to_step234_generated_prefix
        argument q seed base depth =
          prefixReturn ++ runGeneratedPrefix ++ prefix310 := by
    rfl
  have hRoute := b06NestedTaggedDispatch_step278_to_step310
    base argument history
  have hReturn := b06NestedTaggedDispatch_cell_ladder_n_to_step234
    routeTail argument310 history310 depth
  have hpath := loStepsExact_trans hRoute.1 hReturn.1
  refine ⟨history234, ?_, ?_, ?_⟩
  · simpa [q, seed, base, storedCell, routeTail, tag, history282,
      argument286, payload288, continuation288, argument288, payload290,
      history290, payload292, continuation292, history294, argument294,
      history296, argument298, argument300, payload302, continuation302,
      argument304, history304, history306, history310, argument310, run,
      inner, continuation, computed, argument218, history218, payload218,
      continuation218, history220, argument222, argument224, p, argument228,
      history228, history232, argument234, history234, b06CellNest,
      b06CellLadderRunData, b06Step234Frame, tower, B, A,
      b06TaggedCallInput, applyLOArguments, List.append_assoc,
      Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hpath
  · simp [history234, history232, history228, history220, history218,
      run, history310, history306, history304, history296, history294,
      history290, history282, b06CellLadderRunData_history_length,
      b06CellLadderRunData, Nat.mul_add, Nat.add_assoc, Nat.add_comm,
      Nat.add_left_comm] <;> omega
  · calc
      history234 = prefixReturn ++ runGeneratedPrefix ++ prefix310 ++ history :=
        hHistoryOut
      _ = b06NestedTaggedDispatch_base_to_step234_generated_prefix
          argument q seed base depth ++ history := by rw [← hCanonicalPrefix]

theorem b06NestedTaggedDispatch_step278_to_step234_generated_prefix_length
    (argument : Tpl) (depth : Nat) :
    let q := app B (app B s)
    let seed := app (app B (tower 0)) q
    let base := b06CellNest q depth seed
    (b06NestedTaggedDispatch_base_to_step234_generated_prefix
      argument q seed base depth).length = 3 * depth + 25 := by
  obtain ⟨historyOut, _, hLength, hMap⟩ :=
    b06NestedTaggedDispatch_step278_then_cell_ladder_n_to_step234
      argument [] depth
  rw [hMap] at hLength
  simp at hLength
  omega

def b06Step234Frame_depth_raise_generated_prefix (depth : Nat) : List Tpl :=
  let q := app B (app B s)
  let seed := app (app B (tower 0)) q
  let cell := app (app s (app B q))
  let c0 := b06CellNest q depth seed
  let c2 := cell (cell c0)
  let c3 := cell c2
  let c4 := cell c3
  let argument236 := c4
  let argument238 := app (app q c3) argument236
  let continuation240 := app c2 argument236
  let argument240 := app q argument236
  let argument242 := app c3 continuation240
  let computed244 := app (app q continuation240) argument242
  let runBqEmpty :=
    b06BqCellLadderRunData q c3 seed (depth + 1) argument242 []
  let continuation270 := app seed c4
  let argument272 := app c3 continuation270
  let computed274 := app (app q continuation270) argument272
  let argument276 := app (app (tower 0) q) c4
  let argument278 := app (app (app B s) c4) argument276
  b06NestedTaggedDispatch_base_to_step234_generated_prefix
      argument278 q seed c2 (depth + 2) ++
    [argument272, computed274, app (app q c4) continuation270, runBqEmpty.1] ++
    b06BqCellLadderRunData_generated_prefix q c3 seed (depth + 1)
      argument242 ++
    [computed244, app argument240 continuation240, argument238]

/-- One B06 macro pass raises the stored-cell depth by two. It follows the
step-234 split, peels the Bq-tagged nest to step 278, then uses the verified
step-278/cell-ladder composition. Its history update is the displayed
canonical prefix followed by the unchanged caller history; this is still a
selected LO path, not a machine. -/
theorem b06Step234Frame_depth_raise
    (history : List Tpl) (depth : Nat) :
    ∃ historyNext,
      LOStepsExact (12 * depth + 94)
        (b06Step234Frame depth history)
        (b06Step234Frame (depth + 2) historyNext) ∧
      historyNext.length = history.length + (6 * depth + 41) ∧
      historyNext = b06Step234Frame_depth_raise_generated_prefix depth ++
        history := by
  let q := app B (app B s)
  let seed := app (app B (tower 0)) q
  let cell := app (app s (app B q))
  let c0 := b06CellNest q depth seed
  let c1 := cell c0
  let c2 := cell c1
  let c3 := cell c2
  let c4 := cell c3
  let c5 := cell c4
  let argument236 := c4
  let argument238 := app (app q c3) argument236
  let continuation240 := app c2 argument236
  let argument240 := app q argument236
  let argument242 := app c3 continuation240
  let history242 := app argument240 continuation240 :: argument238 :: history
  let computed244 := app (app q continuation240) argument242
  let history244 := computed244 :: history242
  let runBq := b06BqCellLadderRunData q c3 seed (depth + 1)
    argument242 history244
  let runBqEmpty := b06BqCellLadderRunData q c3 seed (depth + 1)
    argument242 []
  let bqPrefix := b06BqCellLadderRunData_generated_prefix q c3 seed
    (depth + 1) argument242
  let continuation270 := app seed c4
  let argument272 := app c3 continuation270
  let history272 := app (app q c4) continuation270 :: runBq.1 :: runBq.2
  let computed274 := app (app q continuation270) argument272
  let history274 := argument272 :: computed274 :: history272
  let argument276 := app (app (tower 0) q) c4
  let argument278 := app (app (app B s) c4) argument276
  have hBqArgument : runBq.1 = runBqEmpty.1 := by
    exact b06BqCellLadderRunData_argument_independent q c3 seed
      (depth + 1) argument242 history244 []
  have hBqSuffix : runBq.2 = bqPrefix ++ history244 := by
    exact b06BqCellLadderRunData_eq_generated_prefix_append_history
      q c3 seed (depth + 1) argument242 history244
  have hHistory274 : history274 =
      [argument272, computed274, app (app q c4) continuation270, runBqEmpty.1] ++
        bqPrefix ++ [computed244, app argument240 continuation240, argument238] ++ history := by
    simp [history274, history272, runBq, hBqArgument, hBqSuffix,
      history244, history242, List.append_assoc]
  have hStart := b06NestedTaggedDispatch_step234_to_step242 q c2 history
  have hSplit := b06NestedTaggedDispatch_step242_to_step244 q c1 history242
  have hBq := b06NestedTaggedDispatch_bq_cell_ladder_n_to_step278
    c3 argument242 history244 (depth + 1)
  obtain ⟨historyNext, hRoute⟩ :=
    b06NestedTaggedDispatch_step278_then_cell_ladder_n_to_step234
      argument278 history274 (depth + 2)
  have hPath := loStepsExact_trans hStart.1
    (loStepsExact_trans hSplit.1 (loStepsExact_trans hBq.1 hRoute.1))
  have hHistoryNext : historyNext =
      b06Step234Frame_depth_raise_generated_prefix depth ++ history := by
    have hBase : b06CellNest q (depth + 2) seed = c2 := by
      simpa [c2, c1, c0, cell] using b06CellNest_add_two q depth seed
    calc
      historyNext =
          b06NestedTaggedDispatch_base_to_step234_generated_prefix
            argument278 q seed (b06CellNest q (depth + 2) seed)
              (depth + 2) ++ history274 := hRoute.2.2
      _ = b06NestedTaggedDispatch_base_to_step234_generated_prefix
            argument278 q seed c2 (depth + 2) ++ history274 := by
        rw [hBase]
      _ = b06Step234Frame_depth_raise_generated_prefix depth ++ history := by
        rw [hHistory274]
        unfold b06Step234Frame_depth_raise_generated_prefix
        simp [q, seed, cell, c0, c1, c2, c3, c4, bqPrefix,
          hBase, argument236,
          argument238, continuation240, argument240, argument242,
          computed244, runBqEmpty, continuation270, argument272,
          computed274, argument276, argument278, b06CellNest,
          List.append_assoc]
  refine ⟨historyNext, ?_, ?_, hHistoryNext⟩
  · convert hPath using 1 <;> simp [q, seed, cell, c0, c1, c2, c3, c4, c5, argument236,
      argument238, continuation240, argument240, argument242, history242,
      computed244, history244, runBq, continuation270, argument272,
      history272, computed274, history274, argument276, argument278,
      b06Step234Frame, b06CellNest, b06BqCellLadderRunData,
      b06CellLadderRunData, tower, B, A, b06TaggedCallInput,
      applyLOArguments, List.append_assoc, Nat.mul_add, Nat.add_assoc,
      Nat.add_comm, Nat.add_left_comm] <;> omega
  · calc
      historyNext.length = history274.length + (3 * (depth + 2) + 25) := hRoute.2.1
      _ = history.length + (6 * depth + 41) := by
        simp [history274, history272, runBq, history244, history242,
          b06BqCellLadderRunData_history_length, Nat.mul_add,
          Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
        omega

theorem b06Step234Frame_depth_raise_generated_prefix_length (depth : Nat) :
    (b06Step234Frame_depth_raise_generated_prefix depth).length =
      6 * depth + 41 := by
  obtain ⟨historyNext, _, hLength, hMap⟩ :=
    b06Step234Frame_depth_raise [] depth
  rw [hMap] at hLength
  simp at hLength
  omega

def b06Step234Frame_iterated_generated_prefix : Nat → List Tpl
  | 0 => []
  | iterations + 1 =>
      b06Step234Frame_depth_raise_generated_prefix (2 * iterations) ++
        b06Step234Frame_iterated_generated_prefix iterations

theorem b06Step234Frame_iterated_generated_prefix_length (iterations : Nat) :
    (b06Step234Frame_iterated_generated_prefix iterations).length =
      6 * iterations ^ 2 + 35 * iterations := by
  induction iterations with
  | zero => simp [b06Step234Frame_iterated_generated_prefix]
  | succ iterations ih =>
      simp [b06Step234Frame_iterated_generated_prefix,
        b06Step234Frame_depth_raise_generated_prefix_length, ih]
      ring

/-- Iterating the depth-raising macro gives a single finite S term whose
predetermined LO orbit has arbitrarily long exact prefixes. After `k` passes
the depth is `2*k` and the contraction count is `12*k^2+82*k`; the generated
history prefix is the explicit fold of the canonical per-pass maps. -/
theorem b06Step234Frame_iterated_depth_raise
    (history : List Tpl) (iterations : Nat) :
    ∃ historyNext,
      LOStepsExact (12 * iterations ^ 2 + 82 * iterations)
        (b06Step234Frame 0 history)
        (b06Step234Frame (2 * iterations) historyNext) ∧
      historyNext.length = history.length +
        (6 * iterations ^ 2 + 35 * iterations) ∧
      historyNext =
        b06Step234Frame_iterated_generated_prefix iterations ++ history := by
  induction iterations with
  | zero =>
      refine ⟨history, ?_, ?_, ?_⟩
      · change LOStepsExact 0 (b06Step234Frame 0 history)
          (b06Step234Frame 0 history)
        exact LOStepsExact.refl _
      · simp
      · simp [b06Step234Frame_iterated_generated_prefix]
  | succ iterations ih =>
      obtain ⟨historyMid, hPrefix⟩ := ih
      obtain ⟨historyNext, hCycle⟩ :=
        b06Step234Frame_depth_raise historyMid (2 * iterations)
      refine ⟨historyNext, ?_, ?_, ?_⟩
      · have hPath := loStepsExact_trans hPrefix.1 hCycle.1
        convert hPath using 1 <;> simp [Nat.mul_succ, Nat.pow_succ] <;> ring
      · calc
          historyNext.length = historyMid.length + (6 * (2 * iterations) + 41) := hCycle.2.1
          _ = history.length + (6 * iterations ^ 2 + 35 * iterations) +
                (12 * iterations + 41) := by rw [hPrefix.2.1]; ring
          _ = history.length +
                (6 * (iterations + 1) ^ 2 + 35 * (iterations + 1)) := by ring
      · calc
          historyNext =
              b06Step234Frame_depth_raise_generated_prefix (2 * iterations) ++
                historyMid := hCycle.2.2
          _ = b06Step234Frame_depth_raise_generated_prefix (2 * iterations) ++
                (b06Step234Frame_iterated_generated_prefix iterations ++ history) := by
            rw [hPrefix.2.2]
          _ = b06Step234Frame_iterated_generated_prefix (iterations + 1) ++ history := by
            simp [b06Step234Frame_iterated_generated_prefix, List.append_assoc]

/-- The output tree in the wrapped-payload case is syntactically a new B06
call state, before making any reduction claim. -/
theorem archiveActive_zero_endpoint_BP_wrapped_payload_output_is_call
    (x : Tpl) (suffix : List Tpl) :
    let payload := app B x
    let q := app B payload
    let seed := app (tower 1) q
    let middle := app (app (tower 0) q)
      (towerZeroIteratorTail q seed)
    let copiedMiddle := app (app payload (towerZeroIteratorTail q seed)) middle
    let event := app (app q seed) (towerZeroIteratorTail q seed)
    let payloadCall := app (app payload (app B q)) seed
    let payloadArg := app (app (tower 0) q) payloadCall
    let rightCall := app (app q seed) payloadCall
    applyLOArguments
      (app (app payloadCall payloadArg)
        (app (app payload payloadCall) payloadArg))
      (rightCall :: middle :: copiedMiddle :: event :: suffix) =
    b06CallInput x (app B q) seed
      (payloadArg :: app (app payload payloadCall) payloadArg ::
        rightCall :: middle :: copiedMiddle :: event :: suffix) := by
  dsimp only
  rfl

/-- On the B-wrapped payload subfamily, the retained-history payload call
returns to the same call grammar. One outer B layer is peeled from the
payload; the next continuation and argument are exposed, while the old
argument, computed payload result, and entire caller history are appended.
This is a selected two-step closure result for this subfamily, not a complete
machine transition system. -/
theorem archiveActive_zero_endpoint_BP_wrapped_payload_reenters
    (x : Tpl) (suffix : List Tpl) :
    let payload := app B x
    let q := app B payload
    let seed := app (tower 1) q
    let middle := app (app (tower 0) q)
      (towerZeroIteratorTail q seed)
    let copiedMiddle := app (app payload (towerZeroIteratorTail q seed)) middle
    let event := app (app q seed) (towerZeroIteratorTail q seed)
    let payloadCall := app (app payload (app B q)) seed
    let payloadArg := app (app (tower 0) q) payloadCall
    let rightCall := app (app q seed) payloadCall
    LOStepsExact 2
      (applyLOArguments (app (app q payloadCall) payloadArg)
        (rightCall :: middle :: copiedMiddle :: event :: suffix))
      (b06CallInput x (app B q) seed
        (payloadArg :: app (app payload payloadCall) payloadArg ::
          rightCall :: middle :: copiedMiddle :: event :: suffix)) := by
  dsimp only
  let payload := app B x
  let q := app B payload
  let seed := app (tower 1) q
  let tail := towerZeroIteratorTail q seed
  let middle := app (app (tower 0) q) tail
  let copiedMiddle := app (app payload tail) middle
  let event := app (app q seed) tail
  let payloadCall := app (app payload (app B q)) seed
  let payloadArg := app (app (tower 0) q) payloadCall
  let rightCall := app (app q seed) payloadCall
  have h := archiveActive_zero_endpoint_BP_payload_call_exact payload suffix
  simpa [b06CallInput, payload, q, seed, tail, middle, copiedMiddle,
    event, payloadCall, payloadArg, rightCall, B, applyLOArguments,
    List.cons_append, List.append_assoc] using h

/-- The wrapped-payload B06 endpoint re-enters twice more while the exposed
continuation has the B-prefix shape. Together with the initial two-step
payload call, this is a six-contraction, three-state selected-path closure
for every `x`; it still makes no claim about the later arbitrary continuation.
-/
theorem archiveActive_zero_endpoint_BP_wrapped_payload_three_reentries
    (x : Tpl) (suffix : List Tpl) :
    let payload := app B x
    let q := app B payload
    let seed := app (tower 1) q
    let middle := app (app (tower 0) q)
      (towerZeroIteratorTail q seed)
    let copiedMiddle := app (app payload (towerZeroIteratorTail q seed)) middle
    let event := app (app q seed) (towerZeroIteratorTail q seed)
    let payloadCall := app (app payload (app B q)) seed
    let payloadArg := app (app (tower 0) q) payloadCall
    let rightCall := app (app q seed) payloadCall
    let retained := payloadArg :: app (app payload payloadCall) payloadArg ::
      rightCall :: middle :: copiedMiddle :: event :: suffix
    let secondArg := app (app x (app B q)) seed
    LOStepsExact 6
      (applyLOArguments (app (app q payloadCall) payloadArg)
        (rightCall :: middle :: copiedMiddle :: event :: suffix))
      (b06CallInput (tower 0) q secondArg
        (app (app q seed) secondArg :: retained)) := by
  dsimp only
  let payload := app B x
  let q := app B payload
  let seed := app (tower 1) q
  let tail := towerZeroIteratorTail q seed
  let middle := app (app (tower 0) q) tail
  let copiedMiddle := app (app payload tail) middle
  let event := app (app q seed) tail
  let payloadCall := app (app payload (app B q)) seed
  let payloadArg := app (app (tower 0) q) payloadCall
  let rightCall := app (app q seed) payloadCall
  let retained := payloadArg :: app (app payload payloadCall) payloadArg ::
    rightCall :: middle :: copiedMiddle :: event :: suffix
  let secondArg := app (app x (app B q)) seed
  have h₁ := archiveActive_zero_endpoint_BP_wrapped_payload_reenters
    x suffix
  have h₂ := b06CallInput_B_continuation_reenters x q seed retained
  have h₃ := b06CallInput_towerOne_continuation_reenters q q
    secondArg retained
  have h₃' : LOStepsExact 2
      (b06CallInput q seed secondArg retained)
      (b06CallInput (tower 0) q secondArg
        (app (app q seed) secondArg :: retained)) := by
    simpa [seed] using h₃
  have h₁₂ := loStepsExact_trans h₁ h₂
  have h₁₂₃ := loStepsExact_trans h₁₂ h₃'
  exact h₁₂₃

/-- The third re-entered state dispatches once more: its continuation is
`B payload`, so the generic B-continuation equation exposes another decoded
call state. This gives an exact eight-contraction, data-bearing path from the
wrapped-payload endpoint while retaining every older history item. -/
theorem archiveActive_zero_endpoint_BP_wrapped_payload_fourth_reentry
    (x : Tpl) (suffix : List Tpl) :
    let payload := app B x
    let q := app B payload
    let seed := app (tower 1) q
    let middle := app (app (tower 0) q)
      (towerZeroIteratorTail q seed)
    let copiedMiddle := app (app payload (towerZeroIteratorTail q seed)) middle
    let event := app (app q seed) (towerZeroIteratorTail q seed)
    let payloadCall := app (app payload (app B q)) seed
    let payloadArg := app (app (tower 0) q) payloadCall
    let rightCall := app (app q seed) payloadCall
    let retained := payloadArg :: app (app payload payloadCall) payloadArg ::
      rightCall :: middle :: copiedMiddle :: event :: suffix
    let secondArg := app (app x (app B q)) seed
    let fourthArg := app (app (tower 0) q) secondArg
    let callHistory := app (app q seed) secondArg :: retained
    LOStepsExact 8
      (applyLOArguments (app (app q payloadCall) payloadArg)
        (rightCall :: middle :: copiedMiddle :: event :: suffix))
      (b06CallInput payload secondArg fourthArg callHistory) := by
  dsimp only
  let payload := app B x
  let q := app B payload
  let seed := app (tower 1) q
  let tail := towerZeroIteratorTail q seed
  let middle := app (app (tower 0) q) tail
  let copiedMiddle := app (app payload tail) middle
  let event := app (app q seed) tail
  let payloadCall := app (app payload (app B q)) seed
  let payloadArg := app (app (tower 0) q) payloadCall
  let rightCall := app (app q seed) payloadCall
  let retained := payloadArg :: app (app payload payloadCall) payloadArg ::
    rightCall :: middle :: copiedMiddle :: event :: suffix
  let secondArg := app (app x (app B q)) seed
  let fourthArg := app (app (tower 0) q) secondArg
  let callHistory := app (app q seed) secondArg :: retained
  have h₆ := archiveActive_zero_endpoint_BP_wrapped_payload_three_reentries
    x suffix
  have h₂ := b06CallInput_B_continuation_reenters
    (tower 0) payload secondArg callHistory
  have h₂' : LOStepsExact 2
      (b06CallInput (tower 0) q secondArg callHistory)
      (b06CallInput payload secondArg fourthArg callHistory) := by
    simpa [q, fourthArg, B, applyLOArguments, List.cons_append,
      List.append_assoc] using h₂
  have h₈ := loStepsExact_trans h₆ h₂'
  simpa [tail] using h₈

/-- Whenever the payload seed `x` is S-headed, the fourth state's nested
continuation is S-headed. A further two-step dispatch therefore returns to the widened
tagged grammar, giving a fifth decoded state. This is a ten-contraction
selected path; closure remains conditional on the payload's S head and does
not establish an unbounded invariant. -/
theorem archiveActive_zero_endpoint_BP_wrapped_payload_fifth_reentry_tagged
    (x : Tpl) (suffix : List Tpl) (hx : spineHead x = .s) :
    let payload := app B x
    let q := app B payload
    let seed := app (tower 1) q
    let middle := app (app (tower 0) q)
      (towerZeroIteratorTail q seed)
    let copiedMiddle := app (app payload (towerZeroIteratorTail q seed)) middle
    let event := app (app q seed) (towerZeroIteratorTail q seed)
    let payloadCall := app (app payload (app B q)) seed
    let payloadArg := app (app (tower 0) q) payloadCall
    let rightCall := app (app q seed) payloadCall
    let retained := payloadArg :: app (app payload payloadCall) payloadArg ::
      rightCall :: middle :: copiedMiddle :: event :: suffix
    let secondArg := app (app x (app B q)) seed
    let fourthArg := app (app (tower 0) q) secondArg
    let callHistory := app (app q seed) secondArg :: retained
    let fifth := applyLOArguments
      (app (app secondArg fourthArg)
        (app (app payload secondArg) fourthArg)) callHistory
    LOStepsExact 10
      (applyLOArguments (app (app q payloadCall) payloadArg)
        (rightCall :: middle :: copiedMiddle :: event :: suffix)) fifth ∧
      (decodeB06TaggedCallInput fifth).isSome = true ∧
      spineArgs fifth = spineArgs x ++
        [app B q, seed, fourthArg,
          app (app payload secondArg) fourthArg] ++ callHistory := by
  dsimp only
  let payload := app B x
  let q := app B payload
  let seed := app (tower 1) q
  let tail := towerZeroIteratorTail q seed
  let middle := app (app (tower 0) q) tail
  let copiedMiddle := app (app payload tail) middle
  let event := app (app q seed) tail
  let payloadCall := app (app payload (app B q)) seed
  let payloadArg := app (app (tower 0) q) payloadCall
  let rightCall := app (app q seed) payloadCall
  let retained := payloadArg :: app (app payload payloadCall) payloadArg ::
    rightCall :: middle :: copiedMiddle :: event :: suffix
  let secondArg := app (app x (app B q)) seed
  let fourthArg := app (app (tower 0) q) secondArg
  let callHistory := app (app q seed) secondArg :: retained
  let fifth := applyLOArguments
    (app (app secondArg fourthArg)
      (app (app payload secondArg) fourthArg)) callHistory
  have h8 := archiveActive_zero_endpoint_BP_wrapped_payload_fourth_reentry
    x suffix
  have h2 := b06CallInput_two_step payload secondArg fourthArg callHistory
  have h10 := loStepsExact_trans h8 h2
  have hdecode := b06CallInput_nested_control_two_step_tagged_closure
    payload x q seed fourthArg callHistory hx
  constructor
  · simpa [fifth, b06CallInput, List.cons_append,
      List.append_assoc] using h10
  constructor
  · simpa [fifth] using hdecode
  · rw [archiveQueue_spineArgs_applyLOArguments]
    simp [spineArgs, secondArg, List.append_assoc]

theorem archiveActive_zero_endpoint_BP_wrapped_payload_reenters_decodes
    (x : Tpl) (suffix : List Tpl) :
    let payload := app B x
    let q := app B payload
    let seed := app (tower 1) q
    let middle := app (app (tower 0) q)
      (towerZeroIteratorTail q seed)
    let copiedMiddle := app (app payload (towerZeroIteratorTail q seed)) middle
    let event := app (app q seed) (towerZeroIteratorTail q seed)
    let payloadCall := app (app payload (app B q)) seed
    let payloadArg := app (app (tower 0) q) payloadCall
    let rightCall := app (app q seed) payloadCall
    decodeB06CallInput
      (applyLOArguments
        (app (app payloadCall payloadArg)
          (app (app payload payloadCall) payloadArg))
        (rightCall :: middle :: copiedMiddle :: event :: suffix)) =
      some (x, app B q, seed,
        payloadArg :: app (app payload payloadCall) payloadArg ::
          rightCall :: middle :: copiedMiddle :: event :: suffix) := by
  simpa only [archiveActive_zero_endpoint_BP_wrapped_payload_output_is_call,
    decodeB06CallInput_roundtrip]

#print axioms b06CallInput_spineArgs
#print axioms decodeB06CallInput_roundtrip
#print axioms decodeB06CallInput_rejects_application_prefix
#print axioms decodeB06TaggedCallInput_roundtrip
#print axioms b06TaggedCallInput_first_step_lo
#print axioms b06TaggedCallInput_second_step_s_head
#print axioms b06TaggedCallInput_two_step_explicit
#print axioms b06TaggedCallInput_two_step_spine_transition
#print axioms b06TaggedCallInput_two_step_explicit_readback
#print axioms b06TaggedCallInput_s_head_grammar_counterexample
#print axioms b06CallInput_two_step
#print axioms b06CallInput_two_step_tagged_closure
#print axioms archiveActive_zero_endpoint_BP_wrapped_payload_reenters
#print axioms archiveActive_zero_endpoint_BP_wrapped_payload_reenters_decodes
#print axioms b06CallInput_B_continuation_reenters
#print axioms b06CallInput_towerOne_continuation_reenters
#print axioms archiveActive_zero_endpoint_BP_wrapped_payload_three_reentries
#print axioms archiveActive_zero_endpoint_BP_wrapped_payload_fourth_reentry
#print axioms b06CallInput_nested_control_two_step_tagged_closure
#print axioms b06CallInput_two_step_tagged_decode_exact
#print axioms b06NestedTaggedReadback_spine_split
#print axioms b06NestedTaggedReadback_seed_S
#print axioms b06NestedTaggedReadback_seed_B
#print axioms b06NestedTaggedReadback_seed_T0
#print axioms b06NestedTaggedDispatch_seed_S
#print axioms b06NestedTaggedDispatch_seed_B
#print axioms b06NestedTaggedDispatch_seed_T0
#print axioms b06NestedTaggedDispatch_seventh_seed_S
#print axioms b06NestedTaggedDispatch_seventh_seed_B
#print axioms b06NestedTaggedDispatch_seventh_seed_T0
#print axioms b06NestedTaggedDispatch_Bq_spine_recurrence
#print axioms b06NestedTaggedDispatch_Bq_payload_recurrence
#print axioms b06NestedTaggedDispatch_S_Bq_seed_recurrence
#print axioms b06NestedTaggedDispatch_Bq_tag_recurrence
#print axioms b06NestedTaggedDispatch_S_Bq_seed_tag_recurrence
#print axioms b06NestedTaggedDispatch_S_Bq_seed_three_recurrences
#print axioms b06NestedTaggedDispatch_S_Bq_seed_fourth_recurrence
#print axioms b06NestedTaggedDispatch_S_Bq_seed_eight_contractions
#print axioms b06NestedTaggedDispatch_S_Bq_seed_twelve_contractions
#print axioms b06NestedTaggedDispatch_S_Bq_composed_continuation_recurrence
#print axioms b06NestedTaggedDispatch_S_Bq_seed_sixteen_contractions
#print axioms b06NestedTaggedDispatch_S_Bq_seed_argument_update
#print axioms b06NestedTaggedDispatch_tower_seed_next_spine
#print axioms b06NestedTaggedDispatch_S_control_seed_cell_spine
#print axioms b06NestedTaggedDispatch_Bq_tag_two_contractions
#print axioms b06NestedTaggedDispatch_S_Bq_tag_two_contractions
#print axioms b06NestedTaggedDispatch_S_control_seed_recurrence
#print axioms b06NestedTaggedDispatch_A_q_eight_contractions
#print axioms b06NestedTaggedDispatch_S_Bq_seed_twenty_two_contractions
#print axioms b06NestedTaggedDispatch_S_Bq_seed_twenty_four_contractions
#print axioms b06NestedTaggedDispatch_S_Bq_seed_thirty_two_contractions
#print axioms b06NestedTaggedDispatch_archive_spine_two_contractions
#print axioms b06NestedTaggedDispatch_S_Bq_seed_forty_six_contractions
#print axioms b06NestedTaggedDispatch_archived_seed_eight_contractions
#print axioms b06NestedTaggedDispatch_archived_seed_ten_contractions
#print axioms b06NestedTaggedDispatch_archived_seed_twelve_contractions
#print axioms b06NestedTaggedDispatch_archived_seed_fourteen_contractions
#print axioms b06NestedTaggedDispatch_archived_seed_sixteen_contractions
#print axioms b06NestedTaggedDispatch_archived_seed_twenty_four_contractions
#print axioms b06NestedTaggedDispatch_archived_seed_twenty_six_contractions
#print axioms b06NestedTaggedDispatch_S_control_continuation_spine_two_contractions
#print axioms b06NestedTaggedDispatch_S_Bq_cell_tag_two_contractions
#print axioms b06NestedTaggedDispatch_continuation_four_arg_spine_two_contractions
#print axioms b06NestedTaggedDispatch_continuation_three_arg_spine_two_contractions
#print axioms b06NestedTaggedDispatch_S_Bq_stored_spine_eight_contractions
#print axioms b06NestedTaggedDispatch_Bq_S_Bq_cell_four_contractions
#print axioms b06NestedTaggedDispatch_S_Bq_seeded_cell_six_contractions
#print axioms b06NestedTaggedDispatch_archived_seed_forty_six_contractions
#print axioms b06NestedTaggedDispatch_archived_seed_forty_eight_contractions
#print axioms b06NestedTaggedDispatch_archived_seed_fifty_two_contractions
#print axioms b06NestedTaggedDispatch_archived_seed_fifty_eight_contractions
#print axioms b06NestedTaggedDispatch_archived_seed_step104_to_step106
#print axioms b06NestedTaggedDispatch_archived_seed_sixty_contractions
#print axioms b06NestedTaggedDispatch_archived_seed_step106_to_step108
#print axioms b06NestedTaggedDispatch_archived_seed_step108_to_step110
#print axioms b06NestedTaggedDispatch_archived_seed_step108_to_step112
#print axioms b06NestedTaggedDispatch_Aq_cell_tag_two_contractions
#print axioms b06NestedTaggedDispatch_archived_seed_step108_to_step114
#print axioms b06NestedTaggedDispatch_nested_q_cell_two_contractions
#print axioms b06NestedTaggedDispatch_archived_seed_step114_to_step122
#print axioms b06NestedTaggedDispatch_Bq_stored_cell_four_contractions
#print axioms b06NestedTaggedDispatch_Bq_stored_cell_continuation_six_contractions
#print axioms b06NestedTaggedDispatch_archived_seed_step128_to_step136
#print axioms b06NestedTaggedDispatch_step136_to_step138
#print axioms b06NestedTaggedDispatch_step136_to_step140
#print axioms b06NestedTaggedDispatch_S_Bq_seed_continuation_two_contractions
#print axioms b06NestedTaggedDispatch_towerOne_continuation_two_contractions
#print axioms b06NestedTaggedDispatch_B_BS_control_two_contractions
#print axioms b06NestedTaggedDispatch_step140_to_step158
#print axioms b06NestedTaggedDispatch_step158_to_step164
#print axioms b06NestedTaggedDispatch_Bq_cell_return_six_contractions
#print axioms b06NestedTaggedDispatch_step170_to_step186
#print axioms b06NestedTaggedDispatch_S_Bq_cell_ladder_six_contractions
#print axioms b06NestedTaggedDispatch_cell_ladder_n_six_contractions
#print axioms b06NestedTaggedDispatch_cell_ladder_n_then_seed_eight
#print axioms b06NestedTaggedDispatch_cell_ladder_n_to_step234
#print axioms b06NestedTaggedDispatch_step210_to_step218
#print axioms b06NestedTaggedDispatch_step218_to_step234
#print axioms b06NestedTaggedDispatch_step210_to_step234
#print axioms b06NestedTaggedDispatch_step234_to_step242
#print axioms b06NestedTaggedDispatch_step242_to_step244
#print axioms b06NestedTaggedDispatch_step244_to_step250
#print axioms b06NestedTaggedDispatch_bq_cell_ladder_n_six_contractions
#print axioms b06NestedTaggedDispatch_step244_to_step268
#print axioms b06NestedTaggedDispatch_step268_to_step272
#print axioms b06NestedTaggedDispatch_step272_to_step274
#print axioms b06NestedTaggedDispatch_step274_to_step278
#print axioms b06NestedTaggedDispatch_step268_to_step278
#print axioms b06NestedTaggedDispatch_bq_cell_ladder_n_to_step278
#print axioms b06NestedTaggedDispatch_T0_tag_two_contractions
#print axioms b06NestedTaggedDispatch_step278_to_step282
#print axioms b06NestedTaggedDispatch_step278_to_step288
#print axioms b06NestedTaggedDispatch_step288_to_step292
#print axioms b06NestedTaggedDispatch_step278_to_step292
#print axioms b06NestedTaggedDispatch_step292_to_step296
#print axioms b06NestedTaggedDispatch_step278_to_step296
#print axioms b06NestedTaggedDispatch_step296_to_step300
#print axioms b06NestedTaggedDispatch_step278_to_step300
#print axioms b06NestedTaggedDispatch_step300_to_step304
#print axioms b06NestedTaggedDispatch_step278_to_step304
#print axioms b06NestedTaggedDispatch_S_tag_stored_cell_tail_two_contractions
#print axioms b06NestedTaggedDispatch_step278_to_step306
#print axioms b06NestedTaggedDispatch_step278_to_step310
#print axioms b06NestedTaggedDispatch_step278_then_cell_ladder_n_to_step234
#print axioms b06NestedTaggedDispatch_step278_to_step234_generated_prefix_length
#print axioms b06Step234Frame_depth_raise
#print axioms b06Step234Frame_depth_raise_generated_prefix_length
#print axioms b06Step234Frame_iterated_generated_prefix_length
#print axioms b06Step234Frame_iterated_depth_raise
#print axioms b06CellLadderRunData_history_length
#print axioms b06BqCellLadderRunData_history_length
#print axioms b06CellLadderRunData_appends_history
#print axioms b06BqCellLadderRunData_appends_history
#print axioms b06CellLadderRunData_prefix_independent
#print axioms b06BqCellLadderRunData_prefix_independent
#print axioms b06CellLadderRunData_eq_generated_prefix_append_history
#print axioms b06BqCellLadderRunData_eq_generated_prefix_append_history
#print axioms b06CellLadderRunData_argument_independent
#print axioms b06BqCellLadderRunData_argument_independent
#print axioms b06NestedTaggedDispatch_archived_seed_twenty_eight_contractions
#print axioms b06NestedTaggedDispatch_archived_seed_thirty_contractions
#print axioms b06NestedTaggedDispatch_qBq_seeded_tag_two_contractions
#print axioms b06NestedTaggedDispatch_archived_seed_thirty_two_contractions
#print axioms b06NestedTaggedDispatch_archived_seed_thirty_six_contractions
#print axioms archiveActive_zero_endpoint_BP_wrapped_payload_fifth_reentry_tagged

/-! ### Concrete retained-history fork from the level-zero endpoint

The Rust bounded search found two arbitrary contractions in the first of the
eight saved history arguments. The definitions below isolate that exact
closed pure-S core and its passive hole, then prove both contextual forks.
They do not claim that the resulting configurations are machine states or
that an observer detects a false event. -/

def b06ProbePayload : Tpl := app (tower 2) (archiveFrame 0)

def b06ProbeFirstArg : Tpl := app B b06ProbePayload

def b06ProbeFirstArgEscaped : Tpl :=
  app B (app (app s (archiveFrame 0)) (app (tower 1) (archiveFrame 0)))

def b06ProbeHistory0 : Tpl :=
  app (app (tower 1) (archiveFrame 0)) b06ProbeFirstArg

def b06ProbeHistory0EscapeLeft : Tpl :=
  app (app (app s (archiveFrame 0)) (app (tower 0) (archiveFrame 0)))
    b06ProbeFirstArg

def b06ProbeHistory0EscapeRight : Tpl :=
  app (app (tower 1) (archiveFrame 0)) b06ProbeFirstArgEscaped

def b06ProbeTail1 : Tpl :=
  towerZeroIteratorTail b06ProbePayload
    (app (tower 1) b06ProbePayload)

def b06ProbeSeed1 : Tpl := app (tower 1) b06ProbePayload

def b06ProbeEvent1 : Tpl :=
  app (app b06ProbePayload b06ProbeSeed1) b06ProbeTail1

def b06ProbePredecessor1 : Tpl :=
  app (app (tower 1) (archiveFrame 0)) b06ProbeTail1

def b06ProbeIntermediate1 : Tpl :=
  app (app (tower 0) b06ProbePayload) b06ProbeTail1

def b06ProbeNestedTail : Tpl :=
  towerZeroIteratorTail b06ProbeTail1 (app (tower 1) b06ProbeTail1)

def b06ProbeNestedEvent : Tpl :=
  app (app b06ProbeTail1 (app (tower 1) b06ProbeTail1))
    b06ProbeNestedTail

def b06ProbeNestedMiddle : Tpl :=
  app (app (tower 0) b06ProbeTail1) b06ProbeNestedTail

def b06ProbeRest : List Tpl :=
  [ b06ProbeSeed1
  , b06ProbeNestedTail
  , b06ProbeNestedMiddle
  , b06ProbeNestedEvent
  , b06ProbePredecessor1
  , b06ProbeIntermediate1
  , b06ProbeEvent1
  , hole 1
  ]

/-- A passive, closed, normal-form suffix term for the closed-instance replay.
`S S S` is a partial S application with fewer than three arguments. -/
def b06ProbeClosedMarker : Tpl := app (app s s) s

def b06ProbeClosedRest : List Tpl :=
  b06ProbeRest.dropLast ++ [b06ProbeClosedMarker]

/-- Closedness is syntactic absence of the template hole constructor. -/
def b06ProbeClosed : Tpl → Prop
  | .s => True
  | .hole _ => False
  | .app l r => b06ProbeClosed l ∧ b06ProbeClosed r

def b06ProbeListClosed (terms : List Tpl) : Prop :=
  ∀ term, term ∈ terms → b06ProbeClosed term

theorem b06Probe_closed_marker_normal : NoRedex b06ProbeClosedMarker := by
  simp [b06ProbeClosedMarker, NoRedex]

theorem b06Probe_closed_rest_closed : b06ProbeListClosed b06ProbeClosedRest := by
  simp [b06ProbeListClosed, b06ProbeClosedRest, b06ProbeRest,
    b06ProbeClosed, b06ProbeSeed1, b06ProbeNestedTail,
    b06ProbeNestedMiddle, b06ProbeNestedEvent, b06ProbePredecessor1,
    b06ProbeIntermediate1, b06ProbeEvent1, b06ProbeTail1,
    b06ProbePayload, b06ProbeFirstArg, archiveFrame,
    towerZeroIteratorTail, tower, A, B, b06ProbeClosedMarker]

def b06ProbeActiveSeed : Tpl := app (tower 1) b06ProbeFirstArg

def b06ProbeActiveTail : Tpl :=
  towerZeroIteratorTail b06ProbeFirstArg b06ProbeActiveSeed

def b06ProbeActiveEvent : Tpl :=
  app (app b06ProbeFirstArg b06ProbeActiveSeed) b06ProbeActiveTail

def b06ProbeActiveMiddle : Tpl :=
  app (app (tower 0) b06ProbeFirstArg) b06ProbeActiveTail

def b06ProbeActiveCopiedMiddle : Tpl :=
  app (app b06ProbePayload b06ProbeActiveTail) b06ProbeActiveMiddle

def b06ProbeCore : Tpl :=
  app (app (app b06ProbeActiveTail b06ProbeActiveMiddle)
    b06ProbeActiveCopiedMiddle) b06ProbeActiveEvent

def b06ProbeActiveTailAfterFirst : Tpl :=
  let next := app B b06ProbeFirstArg
  app (app (app s next) (app b06ProbePayload next)) b06ProbeActiveSeed

/-- The first selected LO contraction rewrites the active tail's
`b06ProbeFirstArg (B b06ProbeFirstArg)` redex. The copies already stored in
the middle, event, and history arguments remain untouched by this one step. -/
def b06ProbeCoreAfterFirst : Tpl :=
  app (app (app b06ProbeActiveTailAfterFirst b06ProbeActiveMiddle)
    b06ProbeActiveCopiedMiddle) b06ProbeActiveEvent

def b06ProbeActiveTailAfterSecond : Tpl :=
  let next := app B b06ProbeFirstArg
  app (app next b06ProbeActiveSeed)
    (app (app b06ProbePayload next) b06ProbeActiveSeed)

def b06ProbeActiveTailAfterThird : Tpl :=
  let next := app B b06ProbeFirstArg
  let right := app (app b06ProbePayload next) b06ProbeActiveSeed
  app (app (app s b06ProbeActiveSeed)
    (app b06ProbeFirstArg b06ProbeActiveSeed)) right

def b06ProbeActiveTailAfterFourth : Tpl :=
  let next := app B b06ProbeFirstArg
  let right := app (app b06ProbePayload next) b06ProbeActiveSeed
  app (app b06ProbeActiveSeed right)
    (app (app b06ProbeFirstArg b06ProbeActiveSeed) right)

def b06ProbeActiveRight : Tpl :=
  app (app b06ProbePayload (app B b06ProbeFirstArg)) b06ProbeActiveSeed

def b06ProbeActiveRight2 : Tpl :=
  app (app b06ProbeFirstArg b06ProbeActiveSeed) b06ProbeActiveRight

def b06ProbeActiveTailAfterFifth : Tpl :=
  app (app
    (app (app s b06ProbeFirstArg)
      (app (tower 0) b06ProbeFirstArg)) b06ProbeActiveRight)
    b06ProbeActiveRight2

def b06ProbeActiveTailAfterSixth : Tpl :=
  app
    (app (app b06ProbeFirstArg b06ProbeActiveRight)
      (app (app (tower 0) b06ProbeFirstArg) b06ProbeActiveRight))
    b06ProbeActiveRight2

def b06ProbeActiveX : Tpl :=
  app (app (tower 0) b06ProbeFirstArg) b06ProbeActiveRight

def b06ProbeActiveTailAfterSeventh : Tpl :=
  app (app
    (app (app s b06ProbeActiveRight)
      (app b06ProbePayload b06ProbeActiveRight)) b06ProbeActiveX)
    b06ProbeActiveRight2

def b06ProbeActiveTailAfterEighth : Tpl :=
  app
    (app (app b06ProbeActiveRight b06ProbeActiveX)
      (app (app b06ProbePayload b06ProbeActiveRight) b06ProbeActiveX))
    b06ProbeActiveRight2

def b06ProbeCoreAfterSixth : Tpl :=
  app (app (app b06ProbeActiveTailAfterSixth b06ProbeActiveMiddle)
    b06ProbeActiveCopiedMiddle) b06ProbeActiveEvent

def b06ProbeCoreAfterSeventh : Tpl :=
  app (app (app b06ProbeActiveTailAfterSeventh b06ProbeActiveMiddle)
    b06ProbeActiveCopiedMiddle) b06ProbeActiveEvent

def b06ProbeCoreAfterEighth : Tpl :=
  app (app (app b06ProbeActiveTailAfterEighth b06ProbeActiveMiddle)
    b06ProbeActiveCopiedMiddle) b06ProbeActiveEvent

def b06ProbePayloadAfterFirst : Tpl :=
  app (app s (archiveFrame 0)) (app (tower 1) (archiveFrame 0))

def b06ProbeActiveRightAfterNinth : Tpl :=
  app (app b06ProbePayloadAfterFirst (app B b06ProbeFirstArg))
    b06ProbeActiveSeed

def b06ProbeActiveTailAfterNinth : Tpl :=
  app
    (app (app b06ProbeActiveRightAfterNinth b06ProbeActiveX)
      (app (app b06ProbePayload b06ProbeActiveRight) b06ProbeActiveX))
    b06ProbeActiveRight2

def b06ProbeCoreAfterNinth : Tpl :=
  app (app (app b06ProbeActiveTailAfterNinth b06ProbeActiveMiddle)
    b06ProbeActiveCopiedMiddle) b06ProbeActiveEvent

def b06ProbeActivePayloadAfterSecond : Tpl :=
  app (app (archiveFrame 0) (app B b06ProbeFirstArg))
    (app (app (tower 1) (archiveFrame 0)) (app B b06ProbeFirstArg))

def b06ProbeActiveRightAfterTenth : Tpl :=
  app b06ProbeActivePayloadAfterSecond b06ProbeActiveSeed

def b06ProbeActiveTailAfterTenth : Tpl :=
  app
    (app (app b06ProbeActiveRightAfterTenth b06ProbeActiveX)
      (app (app b06ProbePayload b06ProbeActiveRight) b06ProbeActiveX))
    b06ProbeActiveRight2

def b06ProbeCoreAfterTenth : Tpl :=
  app (app (app b06ProbeActiveTailAfterTenth b06ProbeActiveMiddle)
    b06ProbeActiveCopiedMiddle) b06ProbeActiveEvent

def b06ProbeActiveFrameCallOutput : Tpl :=
  app (app (tower 0) (app B b06ProbeFirstArg))
    (app (tower 1) (app B b06ProbeFirstArg))

def b06ProbeActiveRightAfterEleventh : Tpl :=
  app
    (app b06ProbeActiveFrameCallOutput
      (app (app (tower 1) (archiveFrame 0))
        (app B b06ProbeFirstArg)))
    b06ProbeActiveSeed

def b06ProbeActiveTailAfterEleventh : Tpl :=
  app
    (app (app b06ProbeActiveRightAfterEleventh b06ProbeActiveX)
      (app (app b06ProbePayload b06ProbeActiveRight) b06ProbeActiveX))
    b06ProbeActiveRight2

def b06ProbeCoreAfterEleventh : Tpl :=
  app (app (app b06ProbeActiveTailAfterEleventh b06ProbeActiveMiddle)
    b06ProbeActiveCopiedMiddle) b06ProbeActiveEvent

def b06ProbeActiveFrameCallAfterTwelfth : Tpl :=
  app
    (app (app B (app B b06ProbeFirstArg))
      (app B (app B b06ProbeFirstArg)))
    (app (tower 1) (app B b06ProbeFirstArg))

def b06ProbeActiveRightAfterTwelfth : Tpl :=
  app
    (app b06ProbeActiveFrameCallAfterTwelfth
      (app (app (tower 1) (archiveFrame 0))
        (app B b06ProbeFirstArg)))
    b06ProbeActiveSeed

def b06ProbeActiveTailAfterTwelfth : Tpl :=
  app
    (app (app b06ProbeActiveRightAfterTwelfth b06ProbeActiveX)
      (app (app b06ProbePayload b06ProbeActiveRight) b06ProbeActiveX))
    b06ProbeActiveRight2

def b06ProbeCoreAfterTwelfth : Tpl :=
  app (app (app b06ProbeActiveTailAfterTwelfth b06ProbeActiveMiddle)
    b06ProbeActiveCopiedMiddle) b06ProbeActiveEvent

def b06ProbeActiveFrameCallAfterThirteenth : Tpl :=
  app
    (app (app s (app B (app B b06ProbeFirstArg)))
      (app (app B b06ProbeFirstArg)
        (app B (app B b06ProbeFirstArg))))
    (app (tower 1) (app B b06ProbeFirstArg))

def b06ProbeActiveRightAfterThirteenth : Tpl :=
  app
    (app b06ProbeActiveFrameCallAfterThirteenth
      (app (app (tower 1) (archiveFrame 0))
        (app B b06ProbeFirstArg)))
    b06ProbeActiveSeed

def b06ProbeActiveTailAfterThirteenth : Tpl :=
  app
    (app (app b06ProbeActiveRightAfterThirteenth b06ProbeActiveX)
      (app (app b06ProbePayload b06ProbeActiveRight) b06ProbeActiveX))
    b06ProbeActiveRight2

def b06ProbeCoreAfterThirteenth : Tpl :=
  app (app (app b06ProbeActiveTailAfterThirteenth b06ProbeActiveMiddle)
    b06ProbeActiveCopiedMiddle) b06ProbeActiveEvent

def b06ProbeActiveFrameCallAfterFourteenth : Tpl :=
  app
    (app (app B (app B b06ProbeFirstArg))
      (app (tower 1) (app B b06ProbeFirstArg)))
    (app
      (app (app B b06ProbeFirstArg)
        (app B (app B b06ProbeFirstArg)))
      (app (tower 1) (app B b06ProbeFirstArg)))

def b06ProbeActiveRightAfterFourteenth : Tpl :=
  app
    (app b06ProbeActiveFrameCallAfterFourteenth
      (app (app (tower 1) (archiveFrame 0))
        (app B b06ProbeFirstArg)))
    b06ProbeActiveSeed

def b06ProbeActiveTailAfterFourteenth : Tpl :=
  app
    (app (app b06ProbeActiveRightAfterFourteenth b06ProbeActiveX)
      (app (app b06ProbePayload b06ProbeActiveRight) b06ProbeActiveX))
    b06ProbeActiveRight2

def b06ProbeCoreAfterFourteenth : Tpl :=
  app (app (app b06ProbeActiveTailAfterFourteenth b06ProbeActiveMiddle)
    b06ProbeActiveCopiedMiddle) b06ProbeActiveEvent

def b06ProbeActiveFrameCallAfterFifteenth : Tpl :=
  app
    (app (app s (app (tower 1) (app B b06ProbeFirstArg)))
      (app (app B b06ProbeFirstArg)
        (app (tower 1) (app B b06ProbeFirstArg))))
    (app
      (app (app B b06ProbeFirstArg)
        (app B (app B b06ProbeFirstArg)))
      (app (tower 1) (app B b06ProbeFirstArg)))

def b06ProbeActiveRightAfterFifteenth : Tpl :=
  app
    (app b06ProbeActiveFrameCallAfterFifteenth
      (app (app (tower 1) (archiveFrame 0))
        (app B b06ProbeFirstArg)))
    b06ProbeActiveSeed

def b06ProbeActiveTailAfterFifteenth : Tpl :=
  app
    (app (app b06ProbeActiveRightAfterFifteenth b06ProbeActiveX)
      (app (app b06ProbePayload b06ProbeActiveRight) b06ProbeActiveX))
    b06ProbeActiveRight2

def b06ProbeCoreAfterFifteenth : Tpl :=
  app (app (app b06ProbeActiveTailAfterFifteenth b06ProbeActiveMiddle)
    b06ProbeActiveCopiedMiddle) b06ProbeActiveEvent

def b06ProbeActiveFrameCallAfterSixteenth : Tpl :=
  let n := app B b06ProbeFirstArg
  let y := app n (app (tower 1) n)
  let z := app (app n (app B n)) (app (tower 1) n)
  app (app (app (tower 1) n) z) (app y z)

def b06ProbeActiveRightAfterSixteenth : Tpl :=
  app
    (app b06ProbeActiveFrameCallAfterSixteenth
      (app (app (tower 1) (archiveFrame 0))
        (app B b06ProbeFirstArg)))
    b06ProbeActiveSeed

def b06ProbeActiveTailAfterSixteenth : Tpl :=
  app
    (app (app b06ProbeActiveRightAfterSixteenth b06ProbeActiveX)
      (app (app b06ProbePayload b06ProbeActiveRight) b06ProbeActiveX))
    b06ProbeActiveRight2

def b06ProbeCoreAfterSixteenth : Tpl :=
  app (app (app b06ProbeActiveTailAfterSixteenth b06ProbeActiveMiddle)
    b06ProbeActiveCopiedMiddle) b06ProbeActiveEvent

def b06ProbeCoreAfterSecond : Tpl :=
  app (app (app b06ProbeActiveTailAfterSecond b06ProbeActiveMiddle)
    b06ProbeActiveCopiedMiddle) b06ProbeActiveEvent

theorem b06Probe_first_resumed_lo (history : Tpl) (callerSuffix : List Tpl := b06ProbeRest) :
    LOStep
      (applyLOArguments b06ProbeCore (history :: callerSuffix))
      (applyLOArguments b06ProbeCoreAfterFirst (history :: callerSuffix)) := by
  have hredex :
      LOStep
        (app b06ProbeFirstArg (app B b06ProbeFirstArg))
        (app (app s (app B b06ProbeFirstArg))
          (app b06ProbePayload (app B b06ProbeFirstArg))) := by
    change LOStep
      (app (app (app s s) b06ProbePayload) (app B b06ProbeFirstArg)) _
    exact LOStep.root s b06ProbePayload (app B b06ProbeFirstArg)
  have htail : LOStep b06ProbeActiveTail b06ProbeActiveTailAfterFirst := by
    change LOStep
      (app (app b06ProbeFirstArg (app B b06ProbeFirstArg))
        b06ProbeActiveSeed) _
    apply LOStep.left b06ProbeActiveSeed
    · exact appended_term_not_root_redex (by
        simp [spineArgs, B, b06ProbeFirstArg, b06ProbePayload,
          archiveFrame, tower, A])
    · simpa [b06ProbeActiveTailAfterFirst] using hredex
  have hargs : 3 ≤ (spineArgs b06ProbeActiveTail).length := by
    simp [b06ProbeActiveTail, b06ProbeActiveSeed, towerZeroIteratorTail,
      spineArgs, B, b06ProbeFirstArg, b06ProbePayload, archiveFrame, tower, A]
  have hlift := loStep_lift_over_argument_suffix htail hargs
    ([b06ProbeActiveMiddle, b06ProbeActiveCopiedMiddle,
      b06ProbeActiveEvent] ++ history :: callerSuffix)
  simpa [b06ProbeCore, b06ProbeCoreAfterFirst, applyLOArguments,
    List.append_assoc] using hlift

theorem b06Probe_history0_escape_left_resumed_lo :
    LOStep
      (applyLOArguments b06ProbeCore
        (b06ProbeHistory0EscapeLeft :: b06ProbeRest))
      (applyLOArguments b06ProbeCoreAfterFirst
        (b06ProbeHistory0EscapeLeft :: b06ProbeRest)) :=
  b06Probe_first_resumed_lo b06ProbeHistory0EscapeLeft

theorem b06Probe_history0_escape_right_resumed_lo :
    LOStep
      (applyLOArguments b06ProbeCore
        (b06ProbeHistory0EscapeRight :: b06ProbeRest))
      (applyLOArguments b06ProbeCoreAfterFirst
        (b06ProbeHistory0EscapeRight :: b06ProbeRest)) :=
  b06Probe_first_resumed_lo b06ProbeHistory0EscapeRight

theorem b06Probe_second_resumed_lo (history : Tpl) (callerSuffix : List Tpl := b06ProbeRest) :
    LOStep
      (applyLOArguments b06ProbeCoreAfterFirst
        (history :: callerSuffix))
      (applyLOArguments b06ProbeCoreAfterSecond
        (history :: callerSuffix)) := by
  have hroot :
      LOStep b06ProbeActiveTailAfterFirst b06ProbeActiveTailAfterSecond := by
    change LOStep
      (app (app (app s (app B b06ProbeFirstArg))
        (app b06ProbePayload (app B b06ProbeFirstArg)))
        b06ProbeActiveSeed) _
    exact LOStep.root (app B b06ProbeFirstArg)
      (app b06ProbePayload (app B b06ProbeFirstArg)) b06ProbeActiveSeed
  have hargs : 3 ≤ (spineArgs b06ProbeActiveTailAfterFirst).length := by
    simp [b06ProbeActiveTailAfterFirst, b06ProbeActiveSeed, spineArgs,
      B, b06ProbeFirstArg, b06ProbePayload, archiveFrame, tower, A]
  have hlift := loStep_lift_over_argument_suffix hroot hargs
    ([b06ProbeActiveMiddle, b06ProbeActiveCopiedMiddle,
      b06ProbeActiveEvent] ++ history :: callerSuffix)
  simpa [b06ProbeCoreAfterFirst, b06ProbeCoreAfterSecond,
    b06ProbeActiveTailAfterSecond, applyLOArguments, List.append_assoc] using hlift

theorem b06Probe_history0_escape_left_second_resumed_lo :
    LOStep
      (applyLOArguments b06ProbeCoreAfterFirst
        (b06ProbeHistory0EscapeLeft :: b06ProbeRest))
      (applyLOArguments b06ProbeCoreAfterSecond
        (b06ProbeHistory0EscapeLeft :: b06ProbeRest)) :=
  b06Probe_second_resumed_lo b06ProbeHistory0EscapeLeft

theorem b06Probe_history0_escape_right_second_resumed_lo :
    LOStep
      (applyLOArguments b06ProbeCoreAfterFirst
        (b06ProbeHistory0EscapeRight :: b06ProbeRest))
      (applyLOArguments b06ProbeCoreAfterSecond
        (b06ProbeHistory0EscapeRight :: b06ProbeRest)) :=
  b06Probe_second_resumed_lo b06ProbeHistory0EscapeRight

theorem b06Probe_third_resumed_lo (history : Tpl) (callerSuffix : List Tpl := b06ProbeRest) :
    LOStep
      (applyLOArguments b06ProbeCoreAfterSecond
        (history :: callerSuffix))
      (applyLOArguments
        (app (app (app b06ProbeActiveTailAfterThird b06ProbeActiveMiddle)
          b06ProbeActiveCopiedMiddle) b06ProbeActiveEvent)
        (history :: callerSuffix)) := by
  let next := app B b06ProbeFirstArg
  let right := app (app b06ProbePayload next) b06ProbeActiveSeed
  have hroot :
      LOStep (app (app next b06ProbeActiveSeed) right)
        (app (app (app s b06ProbeActiveSeed)
          (app b06ProbeFirstArg b06ProbeActiveSeed)) right) := by
    apply LOStep.left right
    · exact appended_term_not_root_redex (by
        simp [spineArgs, next, B, b06ProbeFirstArg, b06ProbePayload,
          b06ProbeActiveSeed, archiveFrame, tower, A])
    · change LOStep
        (app (app (app s s) b06ProbeFirstArg) b06ProbeActiveSeed) _
      exact LOStep.root s b06ProbeFirstArg b06ProbeActiveSeed
  have hargs :
      3 ≤ (spineArgs b06ProbeActiveTailAfterSecond).length := by
    simp [b06ProbeActiveTailAfterSecond, b06ProbeActiveSeed, spineArgs,
      B, b06ProbeFirstArg, b06ProbePayload, archiveFrame, tower, A]
  have hlift := loStep_lift_over_argument_suffix hroot hargs
    ([b06ProbeActiveMiddle, b06ProbeActiveCopiedMiddle,
      b06ProbeActiveEvent] ++ history :: callerSuffix)
  simpa [b06ProbeCoreAfterSecond, b06ProbeActiveTailAfterThird,
    b06ProbeActiveTailAfterSecond, b06ProbeActiveSeed, applyLOArguments,
    List.append_assoc, next, right] using hlift

theorem b06Probe_history0_escape_left_third_resumed_lo :
    LOStep
      (applyLOArguments b06ProbeCoreAfterSecond
        (b06ProbeHistory0EscapeLeft :: b06ProbeRest))
      (applyLOArguments
        (app (app (app b06ProbeActiveTailAfterThird b06ProbeActiveMiddle)
          b06ProbeActiveCopiedMiddle) b06ProbeActiveEvent)
        (b06ProbeHistory0EscapeLeft :: b06ProbeRest)) :=
  b06Probe_third_resumed_lo b06ProbeHistory0EscapeLeft

theorem b06Probe_history0_escape_right_third_resumed_lo :
    LOStep
      (applyLOArguments b06ProbeCoreAfterSecond
        (b06ProbeHistory0EscapeRight :: b06ProbeRest))
      (applyLOArguments
        (app (app (app b06ProbeActiveTailAfterThird b06ProbeActiveMiddle)
          b06ProbeActiveCopiedMiddle) b06ProbeActiveEvent)
        (b06ProbeHistory0EscapeRight :: b06ProbeRest)) :=
  b06Probe_third_resumed_lo b06ProbeHistory0EscapeRight

theorem b06Probe_fourth_resumed_lo (history : Tpl) (callerSuffix : List Tpl := b06ProbeRest) :
    LOStep
      (applyLOArguments
        (app (app (app b06ProbeActiveTailAfterThird b06ProbeActiveMiddle)
          b06ProbeActiveCopiedMiddle) b06ProbeActiveEvent)
        (history :: callerSuffix))
      (applyLOArguments
        (app (app (app b06ProbeActiveTailAfterFourth b06ProbeActiveMiddle)
          b06ProbeActiveCopiedMiddle) b06ProbeActiveEvent)
        (history :: callerSuffix)) := by
  have hroot : LOStep b06ProbeActiveTailAfterThird
      b06ProbeActiveTailAfterFourth := by
    change LOStep
      (app (app (app s b06ProbeActiveSeed)
        (app b06ProbeFirstArg b06ProbeActiveSeed))
        (app (app b06ProbePayload (app B b06ProbeFirstArg))
          b06ProbeActiveSeed)) _
    exact LOStep.root b06ProbeActiveSeed
      (app b06ProbeFirstArg b06ProbeActiveSeed)
      (app (app b06ProbePayload (app B b06ProbeFirstArg))
        b06ProbeActiveSeed)
  have hargs : 3 ≤ (spineArgs b06ProbeActiveTailAfterThird).length := by
    simp [b06ProbeActiveTailAfterThird, b06ProbeActiveSeed,
      towerZeroIteratorTail, spineArgs, B, b06ProbeFirstArg,
      b06ProbePayload, archiveFrame, tower, A]
  have hlift := loStep_lift_over_argument_suffix hroot hargs
    ([b06ProbeActiveMiddle, b06ProbeActiveCopiedMiddle,
      b06ProbeActiveEvent] ++ history :: callerSuffix)
  simpa [b06ProbeActiveTailAfterThird, b06ProbeActiveTailAfterFourth,
    b06ProbeActiveSeed, applyLOArguments, List.append_assoc] using hlift

theorem b06Probe_history0_escape_left_fourth_resumed_lo :
    LOStep
      (applyLOArguments
        (app (app (app b06ProbeActiveTailAfterThird b06ProbeActiveMiddle)
          b06ProbeActiveCopiedMiddle) b06ProbeActiveEvent)
        (b06ProbeHistory0EscapeLeft :: b06ProbeRest))
      (applyLOArguments
        (app (app (app b06ProbeActiveTailAfterFourth b06ProbeActiveMiddle)
          b06ProbeActiveCopiedMiddle) b06ProbeActiveEvent)
        (b06ProbeHistory0EscapeLeft :: b06ProbeRest)) :=
  b06Probe_fourth_resumed_lo b06ProbeHistory0EscapeLeft

theorem b06Probe_history0_escape_right_fourth_resumed_lo :
    LOStep
      (applyLOArguments
        (app (app (app b06ProbeActiveTailAfterThird b06ProbeActiveMiddle)
          b06ProbeActiveCopiedMiddle) b06ProbeActiveEvent)
        (b06ProbeHistory0EscapeRight :: b06ProbeRest))
      (applyLOArguments
        (app (app (app b06ProbeActiveTailAfterFourth b06ProbeActiveMiddle)
          b06ProbeActiveCopiedMiddle) b06ProbeActiveEvent)
        (b06ProbeHistory0EscapeRight :: b06ProbeRest)) :=
  b06Probe_fourth_resumed_lo b06ProbeHistory0EscapeRight

theorem b06Probe_fifth_resumed_lo (history : Tpl) (callerSuffix : List Tpl := b06ProbeRest) :
    LOStep
      (applyLOArguments
        (app (app (app b06ProbeActiveTailAfterFourth b06ProbeActiveMiddle)
          b06ProbeActiveCopiedMiddle) b06ProbeActiveEvent)
        (history :: callerSuffix))
      (applyLOArguments
        (app (app (app b06ProbeActiveTailAfterFifth b06ProbeActiveMiddle)
          b06ProbeActiveCopiedMiddle) b06ProbeActiveEvent)
        (history :: callerSuffix)) := by
  have hseed :
      LOStep b06ProbeActiveSeed
        (app (app s b06ProbeFirstArg) (app (tower 0) b06ProbeFirstArg)) := by
    change LOStep
      (app (app (app s s) (tower 0)) b06ProbeFirstArg) _
    exact LOStep.root s (tower 0) b06ProbeFirstArg
  have hfirst :
      LOStep (app b06ProbeActiveSeed b06ProbeActiveRight)
        (app (app (app s b06ProbeFirstArg)
          (app (tower 0) b06ProbeFirstArg)) b06ProbeActiveRight) := by
    apply LOStep.left b06ProbeActiveRight
    · exact appended_term_not_root_redex (by
        simp [spineArgs, b06ProbeActiveSeed, B, b06ProbeFirstArg,
          b06ProbePayload, archiveFrame, tower, A])
    · exact hseed
  have hroot :
      LOStep b06ProbeActiveTailAfterFourth b06ProbeActiveTailAfterFifth := by
    change LOStep
      (app (app b06ProbeActiveSeed b06ProbeActiveRight)
        b06ProbeActiveRight2) _
    apply LOStep.left b06ProbeActiveRight2
    · exact appended_term_not_root_redex (by
        simp [spineArgs, b06ProbeActiveSeed, B, b06ProbeFirstArg,
          b06ProbePayload, archiveFrame, tower, A])
    · exact hfirst
  have hargs : 3 ≤ (spineArgs b06ProbeActiveTailAfterFourth).length := by
    simp [b06ProbeActiveTailAfterFourth, b06ProbeActiveSeed,
      b06ProbeActiveRight, b06ProbeActiveRight2, spineArgs, B,
      b06ProbeFirstArg, b06ProbePayload, archiveFrame, tower, A]
  have hlift := loStep_lift_over_argument_suffix hroot hargs
    ([b06ProbeActiveMiddle, b06ProbeActiveCopiedMiddle,
      b06ProbeActiveEvent] ++ history :: callerSuffix)
  simpa [b06ProbeCoreAfterSecond, b06ProbeActiveTailAfterFourth,
    b06ProbeActiveTailAfterFifth, b06ProbeActiveSeed,
    b06ProbeActiveRight, b06ProbeActiveRight2, applyLOArguments,
    List.append_assoc] using hlift

theorem b06Probe_sixth_resumed_lo (history : Tpl) (callerSuffix : List Tpl := b06ProbeRest) :
    LOStep
      (applyLOArguments
        (app (app (app b06ProbeActiveTailAfterFifth b06ProbeActiveMiddle)
          b06ProbeActiveCopiedMiddle) b06ProbeActiveEvent)
        (history :: callerSuffix))
      (applyLOArguments
        (app (app (app b06ProbeActiveTailAfterSixth b06ProbeActiveMiddle)
          b06ProbeActiveCopiedMiddle) b06ProbeActiveEvent)
        (history :: callerSuffix)) := by
  have hroot : LOStep b06ProbeActiveTailAfterFifth
      b06ProbeActiveTailAfterSixth := by
    change LOStep
      (app
        (app (app (app s b06ProbeFirstArg)
          (app (tower 0) b06ProbeFirstArg)) b06ProbeActiveRight)
        b06ProbeActiveRight2) _
    apply LOStep.left b06ProbeActiveRight2
    · exact appended_term_not_root_redex (by
        simp [spineArgs, B, b06ProbeFirstArg, b06ProbeActiveRight,
          b06ProbePayload, b06ProbeActiveSeed, archiveFrame, tower, A])
    · exact LOStep.root b06ProbeFirstArg
        (app (tower 0) b06ProbeFirstArg) b06ProbeActiveRight
  have hargs : 3 ≤ (spineArgs b06ProbeActiveTailAfterFifth).length := by
    simp [b06ProbeActiveTailAfterFifth, b06ProbeActiveRight,
      b06ProbeActiveRight2, spineArgs, B, b06ProbeFirstArg,
      b06ProbePayload, b06ProbeActiveSeed, archiveFrame, tower, A]
  have hlift := loStep_lift_over_argument_suffix hroot hargs
    ([b06ProbeActiveMiddle, b06ProbeActiveCopiedMiddle,
      b06ProbeActiveEvent] ++ history :: callerSuffix)
  simpa [b06ProbeActiveTailAfterFifth, b06ProbeActiveTailAfterSixth,
    b06ProbeActiveRight, b06ProbeActiveRight2, b06ProbeActiveSeed,
    applyLOArguments, List.append_assoc] using hlift

theorem b06Probe_history0_escape_left_sixth_resumed_lo :
    LOStep
      (applyLOArguments
        (app (app (app b06ProbeActiveTailAfterFifth b06ProbeActiveMiddle)
          b06ProbeActiveCopiedMiddle) b06ProbeActiveEvent)
        (b06ProbeHistory0EscapeLeft :: b06ProbeRest))
      (applyLOArguments
        (app (app (app b06ProbeActiveTailAfterSixth b06ProbeActiveMiddle)
          b06ProbeActiveCopiedMiddle) b06ProbeActiveEvent)
        (b06ProbeHistory0EscapeLeft :: b06ProbeRest)) :=
  b06Probe_sixth_resumed_lo b06ProbeHistory0EscapeLeft

theorem b06Probe_history0_escape_right_sixth_resumed_lo :
    LOStep
      (applyLOArguments
        (app (app (app b06ProbeActiveTailAfterFifth b06ProbeActiveMiddle)
          b06ProbeActiveCopiedMiddle) b06ProbeActiveEvent)
        (b06ProbeHistory0EscapeRight :: b06ProbeRest))
      (applyLOArguments
        (app (app (app b06ProbeActiveTailAfterSixth b06ProbeActiveMiddle)
          b06ProbeActiveCopiedMiddle) b06ProbeActiveEvent)
        (b06ProbeHistory0EscapeRight :: b06ProbeRest)) :=
  b06Probe_sixth_resumed_lo b06ProbeHistory0EscapeRight

theorem b06Probe_seventh_resumed_lo (history : Tpl) (callerSuffix : List Tpl := b06ProbeRest) :
    LOStep
      (applyLOArguments b06ProbeCoreAfterSixth (history :: callerSuffix))
      (applyLOArguments b06ProbeCoreAfterSeventh (history :: callerSuffix)) := by
  have hredex :
      LOStep (app b06ProbeFirstArg b06ProbeActiveRight)
        (app (app s b06ProbeActiveRight)
          (app b06ProbePayload b06ProbeActiveRight)) := by
    change LOStep
      (app (app (app s s) b06ProbePayload) b06ProbeActiveRight) _
    exact LOStep.root s b06ProbePayload b06ProbeActiveRight
  have hargs :
      3 ≤ (spineArgs (app b06ProbeFirstArg b06ProbeActiveRight)).length := by
    simp [spineArgs, B, b06ProbeFirstArg]
  have hlift := loStep_lift_over_argument_suffix hredex hargs
    ([b06ProbeActiveX, b06ProbeActiveRight2, b06ProbeActiveMiddle,
      b06ProbeActiveCopiedMiddle, b06ProbeActiveEvent] ++
        history :: callerSuffix)
  simpa [b06ProbeCoreAfterSixth, b06ProbeCoreAfterSeventh,
    b06ProbeActiveTailAfterSixth, b06ProbeActiveTailAfterSeventh,
    b06ProbeActiveX, applyLOArguments, List.append_assoc] using hlift

theorem b06Probe_history0_escape_left_seventh_resumed_lo :
    LOStep
      (applyLOArguments b06ProbeCoreAfterSixth
        (b06ProbeHistory0EscapeLeft :: b06ProbeRest))
      (applyLOArguments b06ProbeCoreAfterSeventh
        (b06ProbeHistory0EscapeLeft :: b06ProbeRest)) :=
  b06Probe_seventh_resumed_lo b06ProbeHistory0EscapeLeft

theorem b06Probe_history0_escape_right_seventh_resumed_lo :
    LOStep
      (applyLOArguments b06ProbeCoreAfterSixth
        (b06ProbeHistory0EscapeRight :: b06ProbeRest))
      (applyLOArguments b06ProbeCoreAfterSeventh
        (b06ProbeHistory0EscapeRight :: b06ProbeRest)) :=
  b06Probe_seventh_resumed_lo b06ProbeHistory0EscapeRight

theorem b06Probe_eighth_resumed_lo (history : Tpl) (callerSuffix : List Tpl := b06ProbeRest) :
    LOStep
      (applyLOArguments b06ProbeCoreAfterSeventh (history :: callerSuffix))
      (applyLOArguments b06ProbeCoreAfterEighth (history :: callerSuffix)) := by
  have hroot :
      LOStep
        (app (app (app s b06ProbeActiveRight)
          (app b06ProbePayload b06ProbeActiveRight)) b06ProbeActiveX)
        (app (app b06ProbeActiveRight b06ProbeActiveX)
          (app (app b06ProbePayload b06ProbeActiveRight) b06ProbeActiveX)) := by
    exact LOStep.root b06ProbeActiveRight
      (app b06ProbePayload b06ProbeActiveRight) b06ProbeActiveX
  have hargs :
      3 ≤ (spineArgs
        (app (app (app s b06ProbeActiveRight)
          (app b06ProbePayload b06ProbeActiveRight)) b06ProbeActiveX)).length := by
    simp [spineArgs]
  have hlift := loStep_lift_over_argument_suffix hroot hargs
    ([b06ProbeActiveRight2, b06ProbeActiveMiddle,
      b06ProbeActiveCopiedMiddle, b06ProbeActiveEvent] ++
        history :: callerSuffix)
  simpa [b06ProbeCoreAfterSeventh, b06ProbeCoreAfterEighth,
    b06ProbeActiveTailAfterSeventh, b06ProbeActiveTailAfterEighth,
    b06ProbeActiveX, applyLOArguments, List.append_assoc] using hlift

theorem b06Probe_history0_escape_left_eighth_resumed_lo :
    LOStep
      (applyLOArguments b06ProbeCoreAfterSeventh
        (b06ProbeHistory0EscapeLeft :: b06ProbeRest))
      (applyLOArguments b06ProbeCoreAfterEighth
        (b06ProbeHistory0EscapeLeft :: b06ProbeRest)) :=
  b06Probe_eighth_resumed_lo b06ProbeHistory0EscapeLeft

theorem b06Probe_history0_escape_right_eighth_resumed_lo :
    LOStep
      (applyLOArguments b06ProbeCoreAfterSeventh
        (b06ProbeHistory0EscapeRight :: b06ProbeRest))
      (applyLOArguments b06ProbeCoreAfterEighth
        (b06ProbeHistory0EscapeRight :: b06ProbeRest)) :=
  b06Probe_eighth_resumed_lo b06ProbeHistory0EscapeRight

theorem b06Probe_ninth_resumed_lo (history : Tpl) (callerSuffix : List Tpl := b06ProbeRest) :
    LOStep
      (applyLOArguments b06ProbeCoreAfterEighth (history :: callerSuffix))
      (applyLOArguments b06ProbeCoreAfterNinth (history :: callerSuffix)) := by
  have hroot :
      LOStep b06ProbePayload b06ProbePayloadAfterFirst := by
    change LOStep
      (app (app (app s s) (tower 1)) (archiveFrame 0)) _
    exact LOStep.root s (tower 1) (archiveFrame 0)
  have hargs : 3 ≤ (spineArgs b06ProbePayload).length := by
    simp [b06ProbePayload, spineArgs, B, archiveFrame, tower, A]
  have hlift := loStep_lift_over_argument_suffix hroot hargs
    ([app B b06ProbeFirstArg, b06ProbeActiveSeed, b06ProbeActiveX,
      app (app b06ProbePayload b06ProbeActiveRight) b06ProbeActiveX,
      b06ProbeActiveRight2, b06ProbeActiveMiddle,
      b06ProbeActiveCopiedMiddle, b06ProbeActiveEvent] ++
        history :: callerSuffix)
  simpa [b06ProbeCoreAfterEighth, b06ProbeCoreAfterNinth,
    b06ProbeActiveTailAfterEighth, b06ProbeActiveTailAfterNinth,
    b06ProbeActiveRight, b06ProbeActiveRightAfterNinth,
    b06ProbePayload, b06ProbePayloadAfterFirst, b06ProbeActiveSeed,
    b06ProbeActiveX, b06ProbeActiveRight2, applyLOArguments,
    List.append_assoc] using hlift

theorem b06Probe_history0_escape_left_ninth_resumed_lo :
    LOStep
      (applyLOArguments b06ProbeCoreAfterEighth
        (b06ProbeHistory0EscapeLeft :: b06ProbeRest))
      (applyLOArguments b06ProbeCoreAfterNinth
        (b06ProbeHistory0EscapeLeft :: b06ProbeRest)) :=
  b06Probe_ninth_resumed_lo b06ProbeHistory0EscapeLeft

theorem b06Probe_history0_escape_right_ninth_resumed_lo :
    LOStep
      (applyLOArguments b06ProbeCoreAfterEighth
        (b06ProbeHistory0EscapeRight :: b06ProbeRest))
      (applyLOArguments b06ProbeCoreAfterNinth
        (b06ProbeHistory0EscapeRight :: b06ProbeRest)) :=
  b06Probe_ninth_resumed_lo b06ProbeHistory0EscapeRight

theorem b06Probe_tenth_resumed_lo (history : Tpl) (callerSuffix : List Tpl := b06ProbeRest) :
    LOStep
      (applyLOArguments b06ProbeCoreAfterNinth (history :: callerSuffix))
      (applyLOArguments b06ProbeCoreAfterTenth (history :: callerSuffix)) := by
  have hroot :
      LOStep (app b06ProbePayloadAfterFirst (app B b06ProbeFirstArg))
        b06ProbeActivePayloadAfterSecond := by
    change LOStep
      (app (app (app s (archiveFrame 0))
        (app (tower 1) (archiveFrame 0))) (app B b06ProbeFirstArg))
      (app (app (archiveFrame 0) (app B b06ProbeFirstArg))
        (app (app (tower 1) (archiveFrame 0)) (app B b06ProbeFirstArg)))
    exact LOStep.root (archiveFrame 0)
      (app (tower 1) (archiveFrame 0)) (app B b06ProbeFirstArg)
  have hargs :
      3 ≤ (spineArgs
        (app b06ProbePayloadAfterFirst (app B b06ProbeFirstArg))).length := by
    simp [spineArgs, b06ProbePayloadAfterFirst, archiveFrame, B, tower, A]
  have hlift := loStep_lift_over_argument_suffix hroot hargs
    ([b06ProbeActiveSeed, b06ProbeActiveX,
      app (app b06ProbePayload b06ProbeActiveRight) b06ProbeActiveX,
      b06ProbeActiveRight2, b06ProbeActiveMiddle,
      b06ProbeActiveCopiedMiddle, b06ProbeActiveEvent] ++
        history :: callerSuffix)
  simpa [b06ProbeCoreAfterNinth, b06ProbeCoreAfterTenth,
    b06ProbeActiveTailAfterNinth, b06ProbeActiveTailAfterTenth,
    b06ProbeActiveRightAfterNinth, b06ProbeActiveRightAfterTenth,
    b06ProbeActivePayloadAfterSecond, b06ProbePayloadAfterFirst,
    b06ProbeActiveSeed, b06ProbeActiveX, b06ProbeActiveRight,
    b06ProbeActiveRight2, b06ProbePayload, archiveFrame, applyLOArguments,
    List.append_assoc] using hlift

theorem b06Probe_history0_escape_left_tenth_resumed_lo :
    LOStep
      (applyLOArguments b06ProbeCoreAfterNinth
        (b06ProbeHistory0EscapeLeft :: b06ProbeRest))
      (applyLOArguments b06ProbeCoreAfterTenth
        (b06ProbeHistory0EscapeLeft :: b06ProbeRest)) :=
  b06Probe_tenth_resumed_lo b06ProbeHistory0EscapeLeft

theorem b06Probe_history0_escape_right_tenth_resumed_lo :
    LOStep
      (applyLOArguments b06ProbeCoreAfterNinth
        (b06ProbeHistory0EscapeRight :: b06ProbeRest))
      (applyLOArguments b06ProbeCoreAfterTenth
        (b06ProbeHistory0EscapeRight :: b06ProbeRest)) :=
  b06Probe_tenth_resumed_lo b06ProbeHistory0EscapeRight

theorem b06Probe_eleventh_resumed_lo (history : Tpl) (callerSuffix : List Tpl := b06ProbeRest) :
    LOStep
      (applyLOArguments b06ProbeCoreAfterTenth (history :: callerSuffix))
      (applyLOArguments b06ProbeCoreAfterEleventh (history :: callerSuffix)) := by
  have hroot :
      LOStep (app (archiveFrame 0) (app B b06ProbeFirstArg))
        b06ProbeActiveFrameCallOutput := by
    change LOStep
      (app (app (app s (tower 0)) (tower 1))
        (app B b06ProbeFirstArg))
      (app (app (tower 0) (app B b06ProbeFirstArg))
        (app (tower 1) (app B b06ProbeFirstArg)))
    exact LOStep.root (tower 0) (tower 1) (app B b06ProbeFirstArg)
  have hargs :
      3 ≤ (spineArgs
        (app (archiveFrame 0) (app B b06ProbeFirstArg))).length := by
    simp [spineArgs, archiveFrame, B, tower, A]
  have hlift := loStep_lift_over_argument_suffix hroot hargs
    ([app (app (tower 1) (archiveFrame 0)) (app B b06ProbeFirstArg),
      b06ProbeActiveSeed, b06ProbeActiveX,
      app (app b06ProbePayload b06ProbeActiveRight) b06ProbeActiveX,
      b06ProbeActiveRight2, b06ProbeActiveMiddle,
      b06ProbeActiveCopiedMiddle, b06ProbeActiveEvent] ++
        history :: callerSuffix)
  simpa [b06ProbeCoreAfterTenth, b06ProbeCoreAfterEleventh,
    b06ProbeActiveTailAfterTenth, b06ProbeActiveTailAfterEleventh,
    b06ProbeActiveRightAfterTenth, b06ProbeActiveRightAfterEleventh,
    b06ProbeActivePayloadAfterSecond, b06ProbeActiveFrameCallOutput,
    b06ProbePayloadAfterFirst, b06ProbePayload, b06ProbeActiveSeed,
    b06ProbeActiveX, b06ProbeActiveRight, b06ProbeActiveRight2,
    archiveFrame, applyLOArguments, List.append_assoc] using hlift

theorem b06Probe_history0_escape_left_eleventh_resumed_lo :
    LOStep
      (applyLOArguments b06ProbeCoreAfterTenth
        (b06ProbeHistory0EscapeLeft :: b06ProbeRest))
      (applyLOArguments b06ProbeCoreAfterEleventh
        (b06ProbeHistory0EscapeLeft :: b06ProbeRest)) :=
  b06Probe_eleventh_resumed_lo b06ProbeHistory0EscapeLeft

theorem b06Probe_history0_escape_right_eleventh_resumed_lo :
    LOStep
      (applyLOArguments b06ProbeCoreAfterTenth
        (b06ProbeHistory0EscapeRight :: b06ProbeRest))
      (applyLOArguments b06ProbeCoreAfterEleventh
        (b06ProbeHistory0EscapeRight :: b06ProbeRest)) :=
  b06Probe_eleventh_resumed_lo b06ProbeHistory0EscapeRight

theorem b06Probe_twelfth_resumed_lo (history : Tpl) (callerSuffix : List Tpl := b06ProbeRest) :
    LOStep
      (applyLOArguments b06ProbeCoreAfterEleventh
        (history :: callerSuffix))
      (applyLOArguments b06ProbeCoreAfterTwelfth
        (history :: callerSuffix)) := by
  have hcontract :
      LOStep (app (tower 0) (app B b06ProbeFirstArg))
        (app (app B (app B b06ProbeFirstArg))
          (app B (app B b06ProbeFirstArg))) := by
    change LOStep
      (app (app (app s B) B) (app B b06ProbeFirstArg)) _
    exact LOStep.root B B (app B b06ProbeFirstArg)
  have hroot :
      LOStep b06ProbeActiveFrameCallOutput
        b06ProbeActiveFrameCallAfterTwelfth := by
    change LOStep
      (app (app (tower 0) (app B b06ProbeFirstArg))
        (app (tower 1) (app B b06ProbeFirstArg))) _
    apply LOStep.left (app (tower 1) (app B b06ProbeFirstArg))
    · exact appended_term_not_root_redex (by
        simp [spineArgs, archiveFrame, B, tower, A])
    · exact hcontract
  have hargs :
      3 ≤ (spineArgs b06ProbeActiveFrameCallOutput).length := by
    simp [b06ProbeActiveFrameCallOutput, spineArgs, archiveFrame, B,
      tower, A]
  have hlift := loStep_lift_over_argument_suffix hroot hargs
    ([app (app (tower 1) (archiveFrame 0)) (app B b06ProbeFirstArg),
      b06ProbeActiveSeed, b06ProbeActiveX,
      app (app b06ProbePayload b06ProbeActiveRight) b06ProbeActiveX,
      b06ProbeActiveRight2, b06ProbeActiveMiddle,
      b06ProbeActiveCopiedMiddle, b06ProbeActiveEvent] ++
        history :: callerSuffix)
  simpa [b06ProbeCoreAfterEleventh, b06ProbeCoreAfterTwelfth,
    b06ProbeActiveTailAfterEleventh, b06ProbeActiveTailAfterTwelfth,
    b06ProbeActiveRightAfterEleventh, b06ProbeActiveRightAfterTwelfth,
    b06ProbeActiveFrameCallOutput, b06ProbeActiveFrameCallAfterTwelfth,
    b06ProbeActiveSeed, b06ProbeActiveX, b06ProbeActiveRight,
    b06ProbeActiveRight2, b06ProbePayload, archiveFrame, applyLOArguments,
    List.append_assoc] using hlift

theorem b06Probe_history0_escape_left_twelfth_resumed_lo :
    LOStep
      (applyLOArguments b06ProbeCoreAfterEleventh
        (b06ProbeHistory0EscapeLeft :: b06ProbeRest))
      (applyLOArguments b06ProbeCoreAfterTwelfth
        (b06ProbeHistory0EscapeLeft :: b06ProbeRest)) :=
  b06Probe_twelfth_resumed_lo b06ProbeHistory0EscapeLeft

theorem b06Probe_history0_escape_right_twelfth_resumed_lo :
    LOStep
      (applyLOArguments b06ProbeCoreAfterEleventh
        (b06ProbeHistory0EscapeRight :: b06ProbeRest))
      (applyLOArguments b06ProbeCoreAfterTwelfth
        (b06ProbeHistory0EscapeRight :: b06ProbeRest)) :=
  b06Probe_twelfth_resumed_lo b06ProbeHistory0EscapeRight

theorem b06Probe_history0_twelfth_outputs_distinct :
    applyLOArguments b06ProbeCoreAfterTwelfth
      (b06ProbeHistory0EscapeLeft :: b06ProbeRest) ≠
    applyLOArguments b06ProbeCoreAfterTwelfth
      (b06ProbeHistory0EscapeRight :: b06ProbeRest) := by
  decide

theorem b06Probe_thirteenth_resumed_lo (history : Tpl) (callerSuffix : List Tpl := b06ProbeRest) :
    LOStep
      (applyLOArguments b06ProbeCoreAfterTwelfth
        (history :: callerSuffix))
      (applyLOArguments b06ProbeCoreAfterThirteenth
        (history :: callerSuffix)) := by
  have hcontract :
      LOStep
        (app (app (app s s) (app B b06ProbeFirstArg))
          (app B (app B b06ProbeFirstArg)))
        (app (app s (app B (app B b06ProbeFirstArg)))
          (app (app B b06ProbeFirstArg)
            (app B (app B b06ProbeFirstArg)))) := by
    exact LOStep.root s (app B b06ProbeFirstArg)
      (app B (app B b06ProbeFirstArg))
  have hroot :
      LOStep b06ProbeActiveFrameCallAfterTwelfth
        b06ProbeActiveFrameCallAfterThirteenth := by
    change LOStep
      (app
        (app (app (app s s) (app B b06ProbeFirstArg))
          (app B (app B b06ProbeFirstArg)))
        (app (tower 1) (app B b06ProbeFirstArg))) _
    apply LOStep.left (app (tower 1) (app B b06ProbeFirstArg))
    · exact appended_term_not_root_redex (by
        simp [spineArgs, B, tower, A])
    · exact hcontract
  have hargs :
      3 ≤ (spineArgs b06ProbeActiveFrameCallAfterTwelfth).length := by
    simp [b06ProbeActiveFrameCallAfterTwelfth, spineArgs, B, tower, A]
  have hlift := loStep_lift_over_argument_suffix hroot hargs
    ([app (app (tower 1) (archiveFrame 0)) (app B b06ProbeFirstArg),
      b06ProbeActiveSeed, b06ProbeActiveX,
      app (app b06ProbePayload b06ProbeActiveRight) b06ProbeActiveX,
      b06ProbeActiveRight2, b06ProbeActiveMiddle,
      b06ProbeActiveCopiedMiddle, b06ProbeActiveEvent] ++
        history :: callerSuffix)
  simpa [b06ProbeCoreAfterTwelfth, b06ProbeCoreAfterThirteenth,
    b06ProbeActiveTailAfterTwelfth, b06ProbeActiveTailAfterThirteenth,
    b06ProbeActiveRightAfterTwelfth, b06ProbeActiveRightAfterThirteenth,
    b06ProbeActiveFrameCallAfterTwelfth,
    b06ProbeActiveFrameCallAfterThirteenth, b06ProbeActiveSeed,
    b06ProbeActiveX, b06ProbeActiveRight, b06ProbeActiveRight2,
    b06ProbePayload, archiveFrame, applyLOArguments, List.append_assoc]
    using hlift

theorem b06Probe_history0_escape_left_thirteenth_resumed_lo :
    LOStep
      (applyLOArguments b06ProbeCoreAfterTwelfth
        (b06ProbeHistory0EscapeLeft :: b06ProbeRest))
      (applyLOArguments b06ProbeCoreAfterThirteenth
        (b06ProbeHistory0EscapeLeft :: b06ProbeRest)) :=
  b06Probe_thirteenth_resumed_lo b06ProbeHistory0EscapeLeft

theorem b06Probe_history0_escape_right_thirteenth_resumed_lo :
    LOStep
      (applyLOArguments b06ProbeCoreAfterTwelfth
        (b06ProbeHistory0EscapeRight :: b06ProbeRest))
      (applyLOArguments b06ProbeCoreAfterThirteenth
        (b06ProbeHistory0EscapeRight :: b06ProbeRest)) :=
  b06Probe_thirteenth_resumed_lo b06ProbeHistory0EscapeRight

theorem b06Probe_fourteenth_resumed_lo (history : Tpl) (callerSuffix : List Tpl := b06ProbeRest) :
    LOStep
      (applyLOArguments b06ProbeCoreAfterThirteenth
        (history :: callerSuffix))
      (applyLOArguments b06ProbeCoreAfterFourteenth
        (history :: callerSuffix)) := by
  have hroot :
      LOStep b06ProbeActiveFrameCallAfterThirteenth
        b06ProbeActiveFrameCallAfterFourteenth := by
    change LOStep
      (app (app (app s (app B (app B b06ProbeFirstArg)))
        (app (app B b06ProbeFirstArg)
          (app B (app B b06ProbeFirstArg))))
        (app (tower 1) (app B b06ProbeFirstArg))) _
    exact LOStep.root (app B (app B b06ProbeFirstArg))
      (app (app B b06ProbeFirstArg)
        (app B (app B b06ProbeFirstArg)))
      (app (tower 1) (app B b06ProbeFirstArg))
  have hargs :
      3 ≤ (spineArgs b06ProbeActiveFrameCallAfterThirteenth).length := by
    simp [b06ProbeActiveFrameCallAfterThirteenth, spineArgs, B, tower, A]
  have hlift := loStep_lift_over_argument_suffix hroot hargs
    ([app (app (tower 1) (archiveFrame 0)) (app B b06ProbeFirstArg),
      b06ProbeActiveSeed, b06ProbeActiveX,
      app (app b06ProbePayload b06ProbeActiveRight) b06ProbeActiveX,
      b06ProbeActiveRight2, b06ProbeActiveMiddle,
      b06ProbeActiveCopiedMiddle, b06ProbeActiveEvent] ++
        history :: callerSuffix)
  simpa [b06ProbeCoreAfterThirteenth, b06ProbeCoreAfterFourteenth,
    b06ProbeActiveTailAfterThirteenth, b06ProbeActiveTailAfterFourteenth,
    b06ProbeActiveRightAfterThirteenth, b06ProbeActiveRightAfterFourteenth,
    b06ProbeActiveFrameCallAfterThirteenth,
    b06ProbeActiveFrameCallAfterFourteenth, b06ProbeActiveSeed,
    b06ProbeActiveX, b06ProbeActiveRight, b06ProbeActiveRight2,
    b06ProbePayload, archiveFrame, applyLOArguments, List.append_assoc]
    using hlift

theorem b06Probe_history0_escape_left_fourteenth_resumed_lo :
    LOStep
      (applyLOArguments b06ProbeCoreAfterThirteenth
        (b06ProbeHistory0EscapeLeft :: b06ProbeRest))
      (applyLOArguments b06ProbeCoreAfterFourteenth
        (b06ProbeHistory0EscapeLeft :: b06ProbeRest)) :=
  b06Probe_fourteenth_resumed_lo b06ProbeHistory0EscapeLeft

theorem b06Probe_history0_escape_right_fourteenth_resumed_lo :
    LOStep
      (applyLOArguments b06ProbeCoreAfterThirteenth
        (b06ProbeHistory0EscapeRight :: b06ProbeRest))
      (applyLOArguments b06ProbeCoreAfterFourteenth
        (b06ProbeHistory0EscapeRight :: b06ProbeRest)) :=
  b06Probe_fourteenth_resumed_lo b06ProbeHistory0EscapeRight

theorem b06Probe_history0_fourteenth_outputs_distinct :
    applyLOArguments b06ProbeCoreAfterFourteenth
      (b06ProbeHistory0EscapeLeft :: b06ProbeRest) ≠
    applyLOArguments b06ProbeCoreAfterFourteenth
      (b06ProbeHistory0EscapeRight :: b06ProbeRest) := by
  decide

theorem b06Probe_fifteenth_resumed_lo (history : Tpl) (callerSuffix : List Tpl := b06ProbeRest) :
    LOStep
      (applyLOArguments b06ProbeCoreAfterFourteenth
        (history :: callerSuffix))
      (applyLOArguments b06ProbeCoreAfterFifteenth
        (history :: callerSuffix)) := by
  have hcontract :
      LOStep
        (app (app (app s s) (app B b06ProbeFirstArg))
          (app (tower 1) (app B b06ProbeFirstArg)))
        (app (app s (app (tower 1) (app B b06ProbeFirstArg)))
          (app (app B b06ProbeFirstArg)
            (app (tower 1) (app B b06ProbeFirstArg)))) := by
    exact LOStep.root s (app B b06ProbeFirstArg)
      (app (tower 1) (app B b06ProbeFirstArg))
  have hroot :
      LOStep b06ProbeActiveFrameCallAfterFourteenth
        b06ProbeActiveFrameCallAfterFifteenth := by
    change LOStep
      (app
        (app (app (app s s) (app B b06ProbeFirstArg))
          (app (tower 1) (app B b06ProbeFirstArg)))
        (app (app (app B b06ProbeFirstArg)
          (app B (app B b06ProbeFirstArg)))
          (app (tower 1) (app B b06ProbeFirstArg)))) _
    apply LOStep.left
      (app (app (app B b06ProbeFirstArg)
        (app B (app B b06ProbeFirstArg)))
        (app (tower 1) (app B b06ProbeFirstArg)))
    · exact appended_term_not_root_redex (by
        simp [spineArgs, B, tower, A])
    · exact hcontract
  have hargs :
      3 ≤ (spineArgs b06ProbeActiveFrameCallAfterFourteenth).length := by
    simp [b06ProbeActiveFrameCallAfterFourteenth, spineArgs, B, tower, A]
  have hlift := loStep_lift_over_argument_suffix hroot hargs
    ([app (app (tower 1) (archiveFrame 0)) (app B b06ProbeFirstArg),
      b06ProbeActiveSeed, b06ProbeActiveX,
      app (app b06ProbePayload b06ProbeActiveRight) b06ProbeActiveX,
      b06ProbeActiveRight2, b06ProbeActiveMiddle,
      b06ProbeActiveCopiedMiddle, b06ProbeActiveEvent] ++
        history :: callerSuffix)
  simpa [b06ProbeCoreAfterFourteenth, b06ProbeCoreAfterFifteenth,
    b06ProbeActiveTailAfterFourteenth, b06ProbeActiveTailAfterFifteenth,
    b06ProbeActiveRightAfterFourteenth, b06ProbeActiveRightAfterFifteenth,
    b06ProbeActiveFrameCallAfterFourteenth,
    b06ProbeActiveFrameCallAfterFifteenth, b06ProbeActiveSeed,
    b06ProbeActiveX, b06ProbeActiveRight, b06ProbeActiveRight2,
    b06ProbePayload, archiveFrame, applyLOArguments, List.append_assoc]
    using hlift

theorem b06Probe_history0_escape_left_fifteenth_resumed_lo :
    LOStep
      (applyLOArguments b06ProbeCoreAfterFourteenth
        (b06ProbeHistory0EscapeLeft :: b06ProbeRest))
      (applyLOArguments b06ProbeCoreAfterFifteenth
        (b06ProbeHistory0EscapeLeft :: b06ProbeRest)) :=
  b06Probe_fifteenth_resumed_lo b06ProbeHistory0EscapeLeft

theorem b06Probe_history0_escape_right_fifteenth_resumed_lo :
    LOStep
      (applyLOArguments b06ProbeCoreAfterFourteenth
        (b06ProbeHistory0EscapeRight :: b06ProbeRest))
      (applyLOArguments b06ProbeCoreAfterFifteenth
        (b06ProbeHistory0EscapeRight :: b06ProbeRest)) :=
  b06Probe_fifteenth_resumed_lo b06ProbeHistory0EscapeRight

theorem b06Probe_sixteenth_resumed_lo (history : Tpl) (callerSuffix : List Tpl := b06ProbeRest) :
    LOStep
      (applyLOArguments b06ProbeCoreAfterFifteenth
        (history :: callerSuffix))
      (applyLOArguments b06ProbeCoreAfterSixteenth
        (history :: callerSuffix)) := by
  have hroot :
      LOStep b06ProbeActiveFrameCallAfterFifteenth
        b06ProbeActiveFrameCallAfterSixteenth := by
    change LOStep
      (app
        (app (app s (app (tower 1) (app B b06ProbeFirstArg)))
          (app (app B b06ProbeFirstArg)
            (app (tower 1) (app B b06ProbeFirstArg))))
        (app (app (app B b06ProbeFirstArg)
          (app B (app B b06ProbeFirstArg)))
          (app (tower 1) (app B b06ProbeFirstArg)))) _
    exact LOStep.root (app (tower 1) (app B b06ProbeFirstArg))
      (app (app B b06ProbeFirstArg)
        (app (tower 1) (app B b06ProbeFirstArg)))
      (app (app (app B b06ProbeFirstArg)
        (app B (app B b06ProbeFirstArg)))
        (app (tower 1) (app B b06ProbeFirstArg)))
  have hargs :
      3 ≤ (spineArgs b06ProbeActiveFrameCallAfterFifteenth).length := by
    simp [b06ProbeActiveFrameCallAfterFifteenth, spineArgs, B, tower, A]
  have hlift := loStep_lift_over_argument_suffix hroot hargs
    ([app (app (tower 1) (archiveFrame 0)) (app B b06ProbeFirstArg),
      b06ProbeActiveSeed, b06ProbeActiveX,
      app (app b06ProbePayload b06ProbeActiveRight) b06ProbeActiveX,
      b06ProbeActiveRight2, b06ProbeActiveMiddle,
      b06ProbeActiveCopiedMiddle, b06ProbeActiveEvent] ++
        history :: callerSuffix)
  simpa [b06ProbeCoreAfterFifteenth, b06ProbeCoreAfterSixteenth,
    b06ProbeActiveTailAfterFifteenth, b06ProbeActiveTailAfterSixteenth,
    b06ProbeActiveRightAfterFifteenth, b06ProbeActiveRightAfterSixteenth,
    b06ProbeActiveFrameCallAfterFifteenth,
    b06ProbeActiveFrameCallAfterSixteenth, b06ProbeActiveSeed,
    b06ProbeActiveX, b06ProbeActiveRight, b06ProbeActiveRight2,
    b06ProbePayload, archiveFrame, applyLOArguments, List.append_assoc]
    using hlift

theorem b06Probe_history0_escape_left_sixteenth_resumed_lo :
    LOStep
      (applyLOArguments b06ProbeCoreAfterFifteenth
        (b06ProbeHistory0EscapeLeft :: b06ProbeRest))
      (applyLOArguments b06ProbeCoreAfterSixteenth
        (b06ProbeHistory0EscapeLeft :: b06ProbeRest)) :=
  b06Probe_sixteenth_resumed_lo b06ProbeHistory0EscapeLeft

theorem b06Probe_history0_escape_right_sixteenth_resumed_lo :
    LOStep
      (applyLOArguments b06ProbeCoreAfterFifteenth
        (b06ProbeHistory0EscapeRight :: b06ProbeRest))
      (applyLOArguments b06ProbeCoreAfterSixteenth
        (b06ProbeHistory0EscapeRight :: b06ProbeRest)) :=
  b06Probe_sixteenth_resumed_lo b06ProbeHistory0EscapeRight

theorem b06Probe_history0_sixteenth_outputs_distinct :
    applyLOArguments b06ProbeCoreAfterSixteenth
      (b06ProbeHistory0EscapeLeft :: b06ProbeRest) ≠
    applyLOArguments b06ProbeCoreAfterSixteenth
      (b06ProbeHistory0EscapeRight :: b06ProbeRest) := by
  decide

theorem b06Probe_history0_eleventh_outputs_distinct :
    applyLOArguments b06ProbeCoreAfterEleventh
      (b06ProbeHistory0EscapeLeft :: b06ProbeRest) ≠
    applyLOArguments b06ProbeCoreAfterEleventh
      (b06ProbeHistory0EscapeRight :: b06ProbeRest) := by
  decide

theorem b06Probe_history0_eighth_outputs_distinct :
    applyLOArguments b06ProbeCoreAfterEighth
      (b06ProbeHistory0EscapeLeft :: b06ProbeRest) ≠
    applyLOArguments b06ProbeCoreAfterEighth
      (b06ProbeHistory0EscapeRight :: b06ProbeRest) := by
  decide

theorem b06Probe_history0_sixth_outputs_distinct :
    applyLOArguments
        (app (app (app b06ProbeActiveTailAfterSixth b06ProbeActiveMiddle)
          b06ProbeActiveCopiedMiddle) b06ProbeActiveEvent)
        (b06ProbeHistory0EscapeLeft :: b06ProbeRest) ≠
      applyLOArguments
        (app (app (app b06ProbeActiveTailAfterSixth b06ProbeActiveMiddle)
          b06ProbeActiveCopiedMiddle) b06ProbeActiveEvent)
        (b06ProbeHistory0EscapeRight :: b06ProbeRest) := by
  decide

theorem b06Probe_history0_fourth_outputs_distinct :
    applyLOArguments
        (app (app (app b06ProbeActiveTailAfterFourth b06ProbeActiveMiddle)
          b06ProbeActiveCopiedMiddle) b06ProbeActiveEvent)
        (b06ProbeHistory0EscapeLeft :: b06ProbeRest) ≠
      applyLOArguments
        (app (app (app b06ProbeActiveTailAfterFourth b06ProbeActiveMiddle)
          b06ProbeActiveCopiedMiddle) b06ProbeActiveEvent)
        (b06ProbeHistory0EscapeRight :: b06ProbeRest) := by
  decide

theorem b06Probe_history0_second_outputs_distinct :
    applyLOArguments b06ProbeCoreAfterSecond
        (b06ProbeHistory0EscapeLeft :: b06ProbeRest) ≠
      applyLOArguments b06ProbeCoreAfterSecond
        (b06ProbeHistory0EscapeRight :: b06ProbeRest) := by
  decide

theorem b06Probe_history0_resumed_outputs_distinct :
    applyLOArguments b06ProbeCoreAfterFirst
        (b06ProbeHistory0EscapeLeft :: b06ProbeRest) ≠
      applyLOArguments b06ProbeCoreAfterFirst
        (b06ProbeHistory0EscapeRight :: b06ProbeRest) := by
  decide

def b06ProbeLeaves : Tpl → Nat
  | .s => 1
  | .hole _ => 1
  | .app l r => b06ProbeLeaves l + b06ProbeLeaves r

def b06ProbeResumedSpineComponent6 (history : Tpl) : Tpl :=
  ((spineArgs (applyLOArguments b06ProbeCoreAfterFirst
      (history :: b06ProbeRest))).getD 6 (hole 999))

theorem b06Probe_resumed_component6_leaf_counts :
    b06ProbeLeaves (b06ProbeResumedSpineComponent6 b06ProbeHistory0) = 44 ∧
    b06ProbeLeaves
        (b06ProbeResumedSpineComponent6 b06ProbeHistory0EscapeLeft) = 56 ∧
    b06ProbeLeaves
        (b06ProbeResumedSpineComponent6 b06ProbeHistory0EscapeRight) = 56 := by
  decide

def b06ProbeEndpoint : Tpl :=
  applyLOArguments b06ProbeCore (b06ProbeHistory0 :: b06ProbeRest)

theorem b06Probe_endpoint_selected_path :
    LOSteps
      (applyLOArguments
        (let payload := b06ProbePayload
         let seed := app (tower 1) payload
         let tail := towerZeroIteratorTail payload seed
         let event := app (app payload seed) tail
         app (app seed tail) event)
        [hole 1])
      b06ProbeEndpoint := by
  let history := b06ProbeHistory0 :: b06ProbeRest
  have hshift := archiveActive_positive_frame_two_endpoint_shifts_lo 0 [hole 1]
  have hzero := archiveActive_zero_endpoint_BP_four_lo b06ProbePayload history
  change LOSteps
    (applyLOArguments
      (let payload := b06ProbePayload
       let seed := app (tower 1) payload
       let tail := towerZeroIteratorTail payload seed
       let event := app (app payload seed) tail
       app (app seed tail) event)
      [hole 1])
    (applyLOArguments b06ProbeCore history)
  dsimp only at hshift hzero
  simp only [b06ProbePayload, b06ProbeFirstArg, b06ProbeSeed1,
    b06ProbeTail1, b06ProbeEvent1, b06ProbePredecessor1,
    b06ProbeIntermediate1, b06ProbeNestedTail, b06ProbeNestedEvent,
    b06ProbeNestedMiddle, b06ProbeRest, b06ProbeHistory0,
    b06ProbeCore, archiveFrame, archiveActive, towerZeroIteratorTail,
    applyLOArguments, List.cons_append, List.append_assoc] at hshift hzero ⊢
  exact loSteps_trans hshift hzero

theorem b06Probe_history0_escape_left_step :
    Step b06ProbeEndpoint
      (applyLOArguments b06ProbeCore
        (b06ProbeHistory0EscapeLeft :: b06ProbeRest)) := by
  have hHistory : Step b06ProbeHistory0 b06ProbeHistory0EscapeLeft := by
    change Step
      (app (app (app (app s s) (tower 0)) (archiveFrame 0))
        b06ProbeFirstArg)
      (app (app (app s (archiveFrame 0))
        (app (tower 0) (archiveFrame 0))) b06ProbeFirstArg)
    exact Step.left b06ProbeFirstArg (Step.root s (tower 0) (archiveFrame 0))
  have hFirst := Step.right b06ProbeCore hHistory
  have hAll := sStep_lift_over_apply_args hFirst b06ProbeRest
  simpa [b06ProbeEndpoint, applyLOArguments] using hAll

theorem b06Probe_history0_escape_right_step :
    Step b06ProbeEndpoint
      (applyLOArguments b06ProbeCore
        (b06ProbeHistory0EscapeRight :: b06ProbeRest)) := by
  have hPayload :
      Step b06ProbePayload
        (app (app s (archiveFrame 0)) (app (tower 1) (archiveFrame 0))) := by
    change Step (app (app (app s s) (tower 1)) (archiveFrame 0)) _
    exact Step.root s (tower 1) (archiveFrame 0)
  have hFirstArg :
      Step b06ProbeFirstArg b06ProbeFirstArgEscaped := by
    exact Step.right B hPayload
  have hHistory : Step b06ProbeHistory0 b06ProbeHistory0EscapeRight := by
    exact Step.right (app (tower 1) (archiveFrame 0)) hFirstArg
  have hFirst := Step.right b06ProbeCore hHistory
  have hAll := sStep_lift_over_apply_args hFirst b06ProbeRest
  simpa [b06ProbeEndpoint, applyLOArguments] using hAll

theorem b06Probe_history0_forks_distinct :
    b06ProbeHistory0EscapeLeft ≠ b06ProbeHistory0EscapeRight := by
  decide

theorem b06Probe_sixteen_resumed_lo (history : Tpl)
    (callerSuffix : List Tpl) :
    LOSteps
      (applyLOArguments b06ProbeCore (history :: callerSuffix))
      (applyLOArguments b06ProbeCoreAfterSixteenth (history :: callerSuffix)) := by
  exact LOSteps.next (b06Probe_first_resumed_lo history callerSuffix)
    (LOSteps.next (b06Probe_second_resumed_lo history callerSuffix)
    (LOSteps.next (b06Probe_third_resumed_lo history callerSuffix)
    (LOSteps.next (b06Probe_fourth_resumed_lo history callerSuffix)
    (LOSteps.next (b06Probe_fifth_resumed_lo history callerSuffix)
    (LOSteps.next (b06Probe_sixth_resumed_lo history callerSuffix)
    (LOSteps.next (b06Probe_seventh_resumed_lo history callerSuffix)
    (LOSteps.next (b06Probe_eighth_resumed_lo history callerSuffix)
    (LOSteps.next (b06Probe_ninth_resumed_lo history callerSuffix)
    (LOSteps.next (b06Probe_tenth_resumed_lo history callerSuffix)
    (LOSteps.next (b06Probe_eleventh_resumed_lo history callerSuffix)
    (LOSteps.next (b06Probe_twelfth_resumed_lo history callerSuffix)
    (LOSteps.next (b06Probe_thirteenth_resumed_lo history callerSuffix)
    (LOSteps.next (b06Probe_fourteenth_resumed_lo history callerSuffix)
    (LOSteps.next (b06Probe_fifteenth_resumed_lo history callerSuffix)
      (LOSteps.next (b06Probe_sixteenth_resumed_lo history callerSuffix)
        (LOSteps.refl _))))))))))))))))

theorem b06Probe_closed_applyLOArguments (term : Tpl) (args : List Tpl)
    (hterm : b06ProbeClosed term) (hargs : b06ProbeListClosed args) :
    b06ProbeClosed (applyLOArguments term args) := by
  induction args generalizing term with
  | nil => simpa [applyLOArguments] using hterm
  | cons arg args ih =>
      apply ih
      · exact ⟨hterm, hargs arg (by simp)⟩
      · intro member hmember
        exact hargs member (by simp [hmember])

theorem b06Probe_closed_losStep {a b : Tpl} (h : LOStep a b)
    (ha : b06ProbeClosed a) : b06ProbeClosed b := by
  induction h with
  | root x y z =>
      change b06ProbeClosed (app (app (app s x) y) z) at ha
      rcases ha with ⟨⟨⟨_, hx⟩, hy⟩, hz⟩
      exact ⟨⟨hx, hz⟩, ⟨hy, hz⟩⟩
  | @left a b r _ _ ih =>
      change b06ProbeClosed (app a r) at ha
      rcases ha with ⟨ha, hr⟩
      exact ⟨ih ha, hr⟩
  | @right l a b _ _ _ ih =>
      change b06ProbeClosed (app l a) at ha
      rcases ha with ⟨hl, ha⟩
      exact ⟨hl, ih ha⟩

theorem b06Probe_closed_loSteps {a b : Tpl} (h : LOSteps a b)
    (ha : b06ProbeClosed a) : b06ProbeClosed b := by
  induction h with
  | refl _ => exact ha
  | next hstep _ ih => exact ih (b06Probe_closed_losStep hstep ha)

def b06ProbeClosedForkLeftStart : Tpl :=
  applyLOArguments b06ProbeCore
    (b06ProbeHistory0EscapeLeft :: b06ProbeClosedRest)

def b06ProbeClosedForkRightStart : Tpl :=
  applyLOArguments b06ProbeCore
    (b06ProbeHistory0EscapeRight :: b06ProbeClosedRest)

def b06ProbeClosedForkLeftAfterSixteenth : Tpl :=
  applyLOArguments b06ProbeCoreAfterSixteenth
    (b06ProbeHistory0EscapeLeft :: b06ProbeClosedRest)

def b06ProbeClosedForkRightAfterSixteenth : Tpl :=
  applyLOArguments b06ProbeCoreAfterSixteenth
    (b06ProbeHistory0EscapeRight :: b06ProbeClosedRest)

def b06ProbeClosedBaseline : Tpl :=
  applyLOArguments b06ProbeCore
    (b06ProbeHistory0 :: b06ProbeClosedRest)

theorem b06Probe_closed_fork_left_sixteen_resumed_lo :
    LOSteps b06ProbeClosedForkLeftStart
      b06ProbeClosedForkLeftAfterSixteenth := by
  simpa [b06ProbeClosedForkLeftStart,
    b06ProbeClosedForkLeftAfterSixteenth] using
      b06Probe_sixteen_resumed_lo b06ProbeHistory0EscapeLeft
        b06ProbeClosedRest

theorem b06Probe_closed_fork_right_sixteen_resumed_lo :
    LOSteps b06ProbeClosedForkRightStart
      b06ProbeClosedForkRightAfterSixteenth := by
  simpa [b06ProbeClosedForkRightStart,
    b06ProbeClosedForkRightAfterSixteenth] using
      b06Probe_sixteen_resumed_lo b06ProbeHistory0EscapeRight
        b06ProbeClosedRest

theorem b06Probe_closed_fork_starts_closed :
    b06ProbeClosed b06ProbeClosedForkLeftStart ∧
    b06ProbeClosed b06ProbeClosedForkRightStart := by
  have hcore : b06ProbeClosed b06ProbeCore := by
    simp [b06ProbeClosed, b06ProbeCore, b06ProbeActiveTail,
      b06ProbeActiveMiddle, b06ProbeActiveCopiedMiddle,
      b06ProbeActiveEvent, b06ProbeActiveSeed, b06ProbeFirstArg,
      b06ProbePayload, archiveFrame, towerZeroIteratorTail,
      tower, A, B]
  have hleft : b06ProbeClosed b06ProbeHistory0EscapeLeft := by
    simp [b06ProbeClosed, b06ProbeHistory0EscapeLeft,
      b06ProbeFirstArg, b06ProbePayload, archiveFrame, tower, A, B]
  have hright : b06ProbeClosed b06ProbeHistory0EscapeRight := by
    simp [b06ProbeClosed, b06ProbeHistory0EscapeRight,
      b06ProbeFirstArgEscaped, b06ProbeFirstArg, b06ProbePayload,
      archiveFrame, tower, A, B]
  exact ⟨
    b06Probe_closed_applyLOArguments b06ProbeCore
      (b06ProbeHistory0EscapeLeft :: b06ProbeClosedRest) hcore
      (fun member hmember => by
        simp only [List.mem_cons] at hmember
        rcases hmember with heq | hmem
        · simpa [heq] using hleft
        · exact b06Probe_closed_rest_closed member hmem),
    b06Probe_closed_applyLOArguments b06ProbeCore
      (b06ProbeHistory0EscapeRight :: b06ProbeClosedRest) hcore
      (fun member hmember => by
        simp only [List.mem_cons] at hmember
        rcases hmember with heq | hmem
        · simpa [heq] using hright
        · exact b06Probe_closed_rest_closed member hmem)⟩

theorem b06Probe_closed_fork_outputs_closed :
    b06ProbeClosed b06ProbeClosedForkLeftAfterSixteenth ∧
    b06ProbeClosed b06ProbeClosedForkRightAfterSixteenth := by
  have hstarts := b06Probe_closed_fork_starts_closed
  exact ⟨
    b06Probe_closed_loSteps b06Probe_closed_fork_left_sixteen_resumed_lo
      hstarts.1,
    b06Probe_closed_loSteps b06Probe_closed_fork_right_sixteen_resumed_lo
      hstarts.2⟩

theorem b06Probe_closed_baseline_closed :
    b06ProbeClosed b06ProbeClosedBaseline := by
  have hcore : b06ProbeClosed b06ProbeCore := by
    simp [b06ProbeClosed, b06ProbeCore, b06ProbeActiveTail,
      b06ProbeActiveMiddle, b06ProbeActiveCopiedMiddle,
      b06ProbeActiveEvent, b06ProbeActiveSeed, b06ProbeFirstArg,
      b06ProbePayload, archiveFrame, towerZeroIteratorTail,
      tower, A, B]
  have hhistory : b06ProbeClosed b06ProbeHistory0 := by
    simp [b06ProbeClosed, b06ProbeHistory0, b06ProbeFirstArg,
      b06ProbePayload, archiveFrame, tower, A, B]
  exact b06Probe_closed_applyLOArguments b06ProbeCore
    (b06ProbeHistory0 :: b06ProbeClosedRest) hcore
    (fun member hmember => by
      simp only [List.mem_cons] at hmember
      rcases hmember with heq | hmem
      · simpa [heq] using hhistory
      · exact b06Probe_closed_rest_closed member hmem)

theorem b06Probe_closed_fork_outputs_distinct :
    b06ProbeClosedForkLeftAfterSixteenth ≠
      b06ProbeClosedForkRightAfterSixteenth := by
  decide

theorem b06Probe_closed_baseline_reaches_left_fork :
    Step b06ProbeClosedBaseline b06ProbeClosedForkLeftStart := by
  have hHistory : Step b06ProbeHistory0 b06ProbeHistory0EscapeLeft := by
    change Step
      (app (app (app (app s s) (tower 0)) (archiveFrame 0))
        b06ProbeFirstArg)
      (app (app (app s (archiveFrame 0))
        (app (tower 0) (archiveFrame 0))) b06ProbeFirstArg)
    exact Step.left b06ProbeFirstArg (Step.root s (tower 0) (archiveFrame 0))
  have hFirst := Step.right b06ProbeCore hHistory
  have hAll := sStep_lift_over_apply_args hFirst b06ProbeClosedRest
  simpa [b06ProbeClosedBaseline, b06ProbeClosedForkLeftStart,
    applyLOArguments] using hAll

theorem b06Probe_closed_baseline_reaches_right_fork :
    Step b06ProbeClosedBaseline b06ProbeClosedForkRightStart := by
  have hPayload :
      Step b06ProbePayload
        (app (app s (archiveFrame 0)) (app (tower 1) (archiveFrame 0))) := by
    change Step (app (app (app s s) (tower 1)) (archiveFrame 0)) _
    exact Step.root s (tower 1) (archiveFrame 0)
  have hFirstArg :
      Step b06ProbeFirstArg b06ProbeFirstArgEscaped := by
    exact Step.right B hPayload
  have hHistory : Step b06ProbeHistory0 b06ProbeHistory0EscapeRight := by
    exact Step.right (app (tower 1) (archiveFrame 0)) hFirstArg
  have hFirst := Step.right b06ProbeCore hHistory
  have hAll := sStep_lift_over_apply_args hFirst b06ProbeClosedRest
  simpa [b06ProbeClosedBaseline, b06ProbeClosedForkRightStart,
    applyLOArguments] using hAll

theorem b06Probe_closed_baseline_and_left_output_reachable :
    Step b06ProbeClosedBaseline b06ProbeClosedForkLeftStart ∧
    LOSteps b06ProbeClosedForkLeftStart
      b06ProbeClosedForkLeftAfterSixteenth := by
  exact ⟨b06Probe_closed_baseline_reaches_left_fork,
    b06Probe_closed_fork_left_sixteen_resumed_lo⟩

theorem b06Probe_closed_baseline_and_right_output_reachable :
    Step b06ProbeClosedBaseline b06ProbeClosedForkRightStart ∧
    LOSteps b06ProbeClosedForkRightStart
      b06ProbeClosedForkRightAfterSixteenth := by
  exact ⟨b06Probe_closed_baseline_reaches_right_fork,
    b06Probe_closed_fork_right_sixteen_resumed_lo⟩

/-- Two-state bottom-up tree automaton for odd leaf count: S and each hole
start in the odd state, and application combines child states by XOR. -/
def b06ProbeLeafOdd : Tpl → Bool
  | .s => true
  | .hole _ => true
  | .app left right => decide (b06ProbeLeafOdd left ≠ b06ProbeLeafOdd right)

/-- Two-state regular root-spine observer: each application toggles the parity
of the left branch's application depth; the right child is irrelevant. -/
def b06ProbeRootSpineOdd : Tpl → Bool
  | .s => false
  | .hole _ => false
  | .app left _ => !b06ProbeRootSpineOdd left

theorem b06Probe_closed_regular_observer_values :
    b06ProbeLeafOdd b06ProbeClosedBaseline = false ∧
    b06ProbeLeafOdd b06ProbeClosedForkLeftAfterSixteenth = true ∧
    b06ProbeLeafOdd b06ProbeClosedForkRightAfterSixteenth = true ∧
    b06ProbeRootSpineOdd b06ProbeClosedBaseline = false ∧
    b06ProbeRootSpineOdd b06ProbeClosedForkLeftAfterSixteenth = false ∧
    b06ProbeRootSpineOdd b06ProbeClosedForkRightAfterSixteenth = false := by
  decide

/-- A closed two-state bottom-up tree observer, parametrized by the state of
`S` and the four-entry truth table for application. The hole case is
irrelevant on the closed probe terms. -/
def b06ProbeTwoStateObserver (sState : Bool) (table : Fin 16) : Tpl → Bool
  | .s => sState
  | .hole _ => false
  | .app left right =>
      let leftState := b06ProbeTwoStateObserver sState table left
      let rightState := b06ProbeTwoStateObserver sState table right
      let index := (if leftState then 2 else 0) + (if rightState then 1 else 0)
      Nat.testBit table.val index

set_option maxRecDepth 10000

/-- Exhaustive finite classification: no deterministic two-state bottom-up
observer on the closed signature `{S, app}` distinguishes these two endpoints.
This is a restricted statement about this pair, not about larger automata or
other reduction paths. -/
theorem b06Probe_no_two_state_observer_separates_fork_outputs :
    ∀ (sState : Bool) (table : Fin 16),
      b06ProbeTwoStateObserver sState table b06ProbeClosedForkLeftAfterSixteenth =
        b06ProbeTwoStateObserver sState table b06ProbeClosedForkRightAfterSixteenth := by
  decide

/-- A three-state bottom-up observer found by minimizing early acceptance
over the 1,590 tables that separate the two outputs. Its transition table,
indexed by `3 * leftState + rightState`, is
`[1,0,2,2,1,1,2,0,2]`; `S` starts in state zero. -/
def b06ProbeThreeStateApply (leftState rightState : Fin 3) : Fin 3 :=
  if leftState.val == 0 then
    if rightState.val == 0 then 1
    else if rightState.val == 1 then 0
    else 2
  else if leftState.val == 1 then
    if rightState.val == 0 then 2 else 1
  else if rightState.val == 1 then 0 else 2

def b06ProbeThreeStateObserver : Tpl → Fin 3
  | .s => 0
  | .hole _ => 0
  | .app left right =>
      b06ProbeThreeStateApply
        (b06ProbeThreeStateObserver left)
        (b06ProbeThreeStateObserver right)

theorem b06Probe_three_state_observer_separates_fork_outputs :
    b06ProbeThreeStateObserver b06ProbeClosedForkLeftAfterSixteenth = 1 ∧
    b06ProbeThreeStateObserver b06ProbeClosedForkRightAfterSixteenth = 2 := by
  decide

/-- The fork observer does not transfer as a zero/nonzero decoder for the
archive dispatcher: at continuation `F_0`, both the zero callback and the
level-zero positive residual evaluate to state 2. Appending `F_0` as a
passive argument sends both to state 0. -/
theorem b06Probe_three_state_observer_archive_dispatch_collision :
    b06ProbeThreeStateObserver (archiveZeroCallbackResidual (archiveFrame 0)) = 2 ∧
    b06ProbeThreeStateObserver (archivePositiveResidual 0 (archiveFrame 0)) = 2 ∧
    b06ProbeThreeStateObserver
      (app (archiveZeroCallbackResidual (archiveFrame 0)) (archiveFrame 0)) = 0 ∧
    b06ProbeThreeStateObserver
      (app (archivePositiveResidual 0 (archiveFrame 0)) (archiveFrame 0)) = 0 := by
  decide

/-- A second three-state algebra synthesized specifically for the finite
archive-dispatch sample. The table is `[2,1,1,1,0,0,0,0,0]`, indexed by
`3 * leftState + rightState`, with S and holes in state zero. -/
def b06DispatchObserverApply (leftState rightState : Fin 3) : Fin 3 :=
  if leftState.val == 0 then
    if rightState.val == 0 then 2 else 1
  else if leftState.val == 1 && rightState.val == 0 then 1 else 0

def b06DispatchObserver : Tpl → Fin 3
  | .s => 0
  | .hole _ => 0
  | .app left right =>
      b06DispatchObserverApply
        (b06DispatchObserver left)
        (b06DispatchObserver right)

/-- Three-state table `[2,0,1,1,0,1,0,0,0]`, synthesized to remain
constant on the two selected 32-step dispatcher traces. -/
def b06StableDispatchObserverApply (leftState rightState : Fin 3) : Fin 3 :=
  if leftState.val == 0 then
    if rightState.val == 0 then 2
    else if rightState.val == 1 then 0 else 1
  else if leftState.val == 1 then
    if rightState.val == 1 then 0 else 1
  else 0

def b06StableDispatchObserver : Tpl → Fin 3
  | .s => 0
  | .hole _ => 0
  | .app left right =>
      b06StableDispatchObserverApply
        (b06StableDispatchObserver left)
        (b06StableDispatchObserver right)

private theorem b06StableObserver_tower (n : Nat) :
    b06StableDispatchObserver (tower n) = if n = 0 then 1 else 0 := by
  cases n <;> simp [tower, B, b06StableDispatchObserver,
    b06StableDispatchObserverApply, A]

private theorem b06StableObserver_frame_zero :
    b06StableDispatchObserver (archiveFrame 0) = 2 := by
  decide

private theorem b06StableObserver_frame_succ (n : Nat) :
    b06StableDispatchObserver (archiveFrame (n + 1)) = 0 := by
  simp [archiveFrame, b06StableObserver_tower, b06StableDispatchObserver,
    b06StableDispatchObserverApply]

/-- The synthesized three-state table collides on the zero and every
positive dispatcher branch when the caller supplies suffix `A = S B B`.
This exactly refutes suffix-uniform separation for this observer/context. -/
theorem b06StableObserver_A_suffix_collision (k : Nat) :
    b06StableDispatchObserver
        (applyLOArguments (archiveZeroCallbackResidual (archiveFrame 0)) [A]) = 0 ∧
      b06StableDispatchObserver
        (applyLOArguments (archivePositiveResidual k (archiveFrame 0)) [A]) = 0 := by
  constructor
  · decide
  · simp [applyLOArguments, archivePositiveResidual, archiveSeed,
      b06StableObserver_tower, b06StableObserver_frame_zero,
      b06StableDispatchObserver, b06StableDispatchObserverApply, A, B]

/-- Finite formal check of the synthesized readout at the dispatcher boundary
for positive levels 0 through 128 and five explicit suffix lists. It says
nothing about arbitrary contexts or all subsequent reductions. -/
theorem b06StableDispatchObserver_boundary_samples :
    ∀ k : Fin 129,
      b06StableDispatchObserver
        (archiveZeroCallbackResidual (archiveFrame 0)) = 2 ∧
      b06StableDispatchObserver
        (archivePositiveResidual k.val (archiveFrame 0)) = 0 ∧
      b06StableDispatchObserver
        (applyLOArguments (archiveZeroCallbackResidual (archiveFrame 0))
          [archiveFrame 0]) = 0 ∧
      b06StableDispatchObserver
        (applyLOArguments (archivePositiveResidual k.val (archiveFrame 0))
          [archiveFrame 0]) = 1 ∧
      b06StableDispatchObserver
        (applyLOArguments (archiveZeroCallbackResidual (archiveFrame 0))
          [archiveFrame 1]) = 0 ∧
      b06StableDispatchObserver
        (applyLOArguments (archivePositiveResidual k.val (archiveFrame 0))
          [archiveFrame 1]) = 2 ∧
      b06StableDispatchObserver
        (applyLOArguments (archiveZeroCallbackResidual (archiveFrame 0))
          [s]) = 0 ∧
      b06StableDispatchObserver
        (applyLOArguments (archivePositiveResidual k.val (archiveFrame 0))
          [s]) = 2 ∧
      b06StableDispatchObserver
        (applyLOArguments (archiveZeroCallbackResidual (archiveFrame 0))
          [archiveFrame 0, archiveFrame 1]) = 2 ∧
      b06StableDispatchObserver
        (applyLOArguments (archivePositiveResidual k.val (archiveFrame 0))
          [archiveFrame 0, archiveFrame 1]) = 1 := by
  intro k
  fin_cases k <;> decide

def b06DispatchZeroResumeStart : Tpl :=
  app (archiveZeroCallbackResidual (archiveFrame 0)) (archiveFrame 0)

def b06StableZeroResumeNext : Tpl :=
  let x := archiveFrame 0
  let step := app s x
  let seed := archiveSeed 0 x
  let tail := towerZeroIteratorTail step seed
  let copiedTail := app (app step seed) tail
  let predecessor := app (app (tower 0) step) tail
  let tailPredecessor := app tail predecessor
  let reducedFrame := app (app (tower 0) predecessor)
    (app (tower 1) predecessor)
  app (app reducedFrame tailPredecessor) copiedTail

def b06DispatchZeroResumeNext : Tpl :=
  let x := archiveFrame 0
  let step := app s x
  let seed := archiveSeed 0 x
  let tail := towerZeroIteratorTail step seed
  let copiedTail := app (app step seed) tail
  let predecessor := app (app (tower 0) step) tail
  let tailPredecessor := app tail predecessor
  let reducedFrame := app (app (tower 0) predecessor)
    (app (tower 1) predecessor)
  app (app (app reducedFrame tailPredecessor) copiedTail) (archiveFrame 0)

def b06DispatchPositiveResumeStart : Tpl :=
  app (archivePositiveResidual 0 (archiveFrame 0)) (archiveFrame 0)

def b06DispatchPositiveResumeNext : Tpl :=
  let x := archiveFrame 0
  let step := app s x
  let seed := archiveSeed 1 x
  let predecessor := app (app (tower 0) step) seed
  let reducedFrame := app (app (tower 0) predecessor)
    (app (tower 1) predecessor)
  let seedPredecessor := app seed predecessor
  app (app reducedFrame seedPredecessor) (archiveFrame 0)

def b06StablePositiveResumeNext (k : Nat) : Tpl :=
  let x := archiveFrame 0
  let step := app s x
  let seed := archiveSeed (k + 1) x
  let predecessor := app (app (tower k) step) seed
  let reducedFrame := app (app (tower 0) predecessor)
    (app (tower 1) predecessor)
  app reducedFrame (app seed predecessor)

/-- The first resumed leftmost-outermost contraction of the zero callback
reduces the embedded `F₀` head, while retaining the surrounding callback and
suffix. -/
theorem b06Dispatch_zero_resume_first_lo :
    LOStep b06DispatchZeroResumeStart b06DispatchZeroResumeNext := by
  unfold b06DispatchZeroResumeStart b06DispatchZeroResumeNext
  apply LOStep.left
  · intro a b c h
    simp [archiveFrame, archiveZeroCallbackResidual, archiveSeed,
      towerZeroIteratorTail] at h
  · apply LOStep.left
    · intro a b c h
      simp [archiveFrame, archiveZeroCallbackResidual, archiveSeed,
        towerZeroIteratorTail] at h
    · apply LOStep.left
      · intro a b c h
        simp [archiveFrame, archiveZeroCallbackResidual, archiveSeed,
          towerZeroIteratorTail] at h
      · exact LOStep.root (tower 0) (tower 1)
          (app (app (tower 0) (app s (archiveFrame 0)))
            (towerZeroIteratorTail (app s (archiveFrame 0))
              (archiveSeed 0 (archiveFrame 0))))
/-
The positive zero-level residual has the same embedded `F₀` head reduction,
with its distinct seed/predecessor arrangement retained around it.
-/
theorem b06Dispatch_positive_resume_first_lo :
    LOStep b06DispatchPositiveResumeStart b06DispatchPositiveResumeNext := by
  unfold b06DispatchPositiveResumeStart b06DispatchPositiveResumeNext
  apply LOStep.left
  · intro a b c h
    simp [archiveFrame, archivePositiveResidual, archiveSeed] at h
  · apply LOStep.left
    · intro a b c h
      simp [archiveFrame, archivePositiveResidual, archiveSeed] at h
    · exact LOStep.root (tower 0) (tower 1)
        (app (app (tower 0) (app s (archiveFrame 0)))
          (archiveSeed 1 (archiveFrame 0)))

/-- For every counter payload level, the first resumed contraction of the
positive callback reduces the same embedded `F₀` redex, leaving the level-
indexed predecessor and seed in the surrounding term. -/
theorem b06StablePositiveResume_first_lo (k : Nat) :
    LOStep (archivePositiveResidual k (archiveFrame 0))
      (b06StablePositiveResumeNext k) := by
  unfold archivePositiveResidual b06StablePositiveResumeNext
  apply LOStep.left
  · intro a b c h
    simp [archiveFrame, archiveSeed] at h
  · exact LOStep.root (tower 0) (tower 1)
      (app (app (tower k) (app s (archiveFrame 0)))
        (archiveSeed (k + 1) (archiveFrame 0)))

/-- The zero callback performs the same first embedded-frame contraction
before any finite caller suffix. -/
theorem b06StableZeroResume_first_lo :
    LOStep (archiveZeroCallbackResidual (archiveFrame 0))
      b06StableZeroResumeNext := by
  unfold archiveZeroCallbackResidual b06StableZeroResumeNext
  apply LOStep.left
  · intro a b c h
    simp [archiveFrame, archiveSeed, towerZeroIteratorTail] at h
  · apply LOStep.left
    · intro a b c h
      simp [archiveFrame, archiveSeed, towerZeroIteratorTail] at h
    · exact LOStep.root (tower 0) (tower 1)
        (app (app (tower 0) (app s (archiveFrame 0)))
          (towerZeroIteratorTail (app s (archiveFrame 0))
            (archiveSeed 0 (archiveFrame 0))))

/-- Both first dispatcher contractions lift over every finite caller suffix. -/
theorem b06StablePositiveResume_first_lo_suffix (k : Nat)
    (suffix : List Tpl) :
    LOStep
      (applyLOArguments (archivePositiveResidual k (archiveFrame 0)) suffix)
      (applyLOArguments (b06StablePositiveResumeNext k) suffix) := by
  apply loStep_lift_over_argument_suffix
  · exact b06StablePositiveResume_first_lo k
  · simp [archivePositiveResidual, archiveFrame, spineArgs]

theorem b06StableZeroResume_first_lo_suffix (suffix : List Tpl) :
    LOStep
      (applyLOArguments (archiveZeroCallbackResidual (archiveFrame 0)) suffix)
      (applyLOArguments b06StableZeroResumeNext suffix) := by
  apply loStep_lift_over_argument_suffix
  · exact b06StableZeroResume_first_lo
  · simp [archiveZeroCallbackResidual, archiveFrame, spineArgs]

/-- The synthesized observer's positive state is preserved by that first
contraction for every tested payload level 0 through 128. -/
theorem b06StablePositiveResume_observer_first_step_samples :
    ∀ k : Fin 129,
      b06StableDispatchObserver
        (archivePositiveResidual k.val (archiveFrame 0)) = 0 ∧
      b06StableDispatchObserver (b06StablePositiveResumeNext k.val) = 0 := by
  intro k
  fin_cases k <;> decide

/-- Exact observer values after the proved first LO contraction, for the same
five suffix lists used in the Rust stability experiment. -/
theorem b06StableDispatchObserver_first_step_suffix_samples :
    (∀ k : Fin 129,
      b06StableDispatchObserver
        (b06StablePositiveResumeNext k.val) = 0 ∧
      b06StableDispatchObserver
        (applyLOArguments (b06StablePositiveResumeNext k.val)
          [archiveFrame 0]) = 1 ∧
      b06StableDispatchObserver
        (applyLOArguments (b06StablePositiveResumeNext k.val)
          [archiveFrame 1]) = 2 ∧
      b06StableDispatchObserver
        (applyLOArguments (b06StablePositiveResumeNext k.val) [s]) = 2 ∧
      b06StableDispatchObserver
        (applyLOArguments (b06StablePositiveResumeNext k.val)
          [archiveFrame 0, archiveFrame 1]) = 1) ∧
    b06StableDispatchObserver b06StableZeroResumeNext = 2 ∧
    b06StableDispatchObserver
      (applyLOArguments b06StableZeroResumeNext [archiveFrame 0]) = 0 ∧
    b06StableDispatchObserver
      (applyLOArguments b06StableZeroResumeNext [archiveFrame 1]) = 0 ∧
    b06StableDispatchObserver
      (applyLOArguments b06StableZeroResumeNext [s]) = 0 ∧
    b06StableDispatchObserver
      (applyLOArguments b06StableZeroResumeNext
        [archiveFrame 0, archiveFrame 1]) = 2 := by
  constructor
  · intro k
    fin_cases k <;> decide
  · decide

/-- The selected finite observer is not preserved by either first resumed
contraction in this concrete zero/positive pair. -/
theorem b06Dispatch_resumed_observer_changes :
    b06DispatchObserver b06DispatchZeroResumeStart = 1 ∧
    b06DispatchObserver b06DispatchZeroResumeNext = 2 ∧
    b06DispatchObserver b06DispatchPositiveResumeStart = 2 ∧
    b06DispatchObserver b06DispatchPositiveResumeNext = 1 := by
  decide

/-- Exact bounded transfer table on the two simple continuations. This is a
finite sample theorem, not a universal zero test. -/
theorem b06DispatchObserver_small_continuations :
    (∀ k : Fin 33,
      b06DispatchObserver (archiveZeroCallbackResidual s) = 1 ∧
      b06DispatchObserver (archivePositiveResidual k.val s) = 0 ∧
      b06DispatchObserver
        (app (archiveZeroCallbackResidual s) (archiveFrame 0)) = 1 ∧
      b06DispatchObserver
        (app (archivePositiveResidual k.val s) (archiveFrame 0)) = 2 ∧
      b06DispatchObserver
        (app (archiveZeroCallbackResidual s) (archiveFrame 1)) = 1 ∧
      b06DispatchObserver
        (app (archivePositiveResidual k.val s) (archiveFrame 1)) = 2) ∧
    (∀ k : Fin 33,
      b06DispatchObserver (archiveZeroCallbackResidual B) = 0 ∧
      b06DispatchObserver (archivePositiveResidual k.val B) = 1 ∧
      b06DispatchObserver
        (app (archiveZeroCallbackResidual B) (archiveFrame 0)) = 2 ∧
      b06DispatchObserver
        (app (archivePositiveResidual k.val B) (archiveFrame 0)) = 1 ∧
      b06DispatchObserver
        (app (archiveZeroCallbackResidual B) (archiveFrame 1)) = 2 ∧
      b06DispatchObserver
        (app (archivePositiveResidual k.val B) (archiveFrame 1)) = 1) := by
  constructor <;> intro k <;> fin_cases k <;> decide

/-- Exact bounded transfer table for continuations `F₀` through `F₈`, tested
at all positive payload levels through 32 and with each of the three suffix
choices. The zero output is context-dependent; the theorem asserts only these
enumerated contexts. -/
theorem b06DispatchObserver_archive_frame_samples :
    ∀ (n : Fin 9) (k : Fin 33),
      b06DispatchObserver
        (archiveZeroCallbackResidual (archiveFrame n.val)) = 1 ∧
      b06DispatchObserver
        (archivePositiveResidual k.val (archiveFrame n.val)) = 0 ∧
      b06DispatchObserver
        (app (archiveZeroCallbackResidual (archiveFrame n.val))
          (archiveFrame 0)) = 1 ∧
      b06DispatchObserver
        (app (archivePositiveResidual k.val (archiveFrame n.val))
          (archiveFrame 0)) = 2 ∧
      b06DispatchObserver
        (app (archiveZeroCallbackResidual (archiveFrame n.val))
          (archiveFrame 1)) = 1 ∧
      b06DispatchObserver
        (app (archivePositiveResidual k.val (archiveFrame n.val))
          (archiveFrame 1)) = 2 := by
  intro n k
  fin_cases n <;> fin_cases k <;> decide

#print axioms b06Probe_history0_escape_left_step
#print axioms b06Probe_history0_escape_right_step
#print axioms b06Probe_history0_forks_distinct
#print axioms b06Probe_sixteen_resumed_lo
#print axioms b06Probe_closed_fork_left_sixteen_resumed_lo
#print axioms b06Probe_closed_fork_right_sixteen_resumed_lo
#print axioms b06Probe_closed_fork_starts_closed
#print axioms b06Probe_closed_fork_outputs_closed
#print axioms b06Probe_closed_baseline_closed
#print axioms b06Probe_closed_fork_outputs_distinct
#print axioms b06Probe_closed_baseline_reaches_left_fork
#print axioms b06Probe_closed_baseline_reaches_right_fork
#print axioms b06Probe_closed_baseline_and_left_output_reachable
#print axioms b06Probe_closed_baseline_and_right_output_reachable
#print axioms b06Probe_closed_regular_observer_values
#print axioms b06Probe_no_two_state_observer_separates_fork_outputs
#print axioms b06Probe_three_state_observer_separates_fork_outputs
#print axioms b06Probe_three_state_observer_archive_dispatch_collision
#print axioms b06DispatchObserver_small_continuations
#print axioms b06DispatchObserver_archive_frame_samples
#print axioms b06StableDispatchObserver_boundary_samples
#print axioms b06StableObserver_A_suffix_collision
#print axioms b06Dispatch_zero_resume_first_lo
#print axioms b06Dispatch_positive_resume_first_lo
#print axioms b06StablePositiveResume_first_lo
#print axioms b06StableZeroResume_first_lo
#print axioms b06StablePositiveResume_first_lo_suffix
#print axioms b06StableZeroResume_first_lo_suffix
#print axioms b06StablePositiveResume_observer_first_step_samples
#print axioms b06StableDispatchObserver_first_step_suffix_samples
#print axioms b06Dispatch_resumed_observer_changes
#print axioms b06Probe_endpoint_selected_path
#print axioms b06Probe_first_resumed_lo
#print axioms b06Probe_history0_escape_left_resumed_lo
#print axioms b06Probe_history0_escape_right_resumed_lo
#print axioms b06Probe_second_resumed_lo
#print axioms b06Probe_history0_escape_left_second_resumed_lo
#print axioms b06Probe_history0_escape_right_second_resumed_lo
#print axioms b06Probe_third_resumed_lo
#print axioms b06Probe_history0_escape_left_third_resumed_lo
#print axioms b06Probe_history0_escape_right_third_resumed_lo
#print axioms b06Probe_fourth_resumed_lo
#print axioms b06Probe_history0_escape_left_fourth_resumed_lo
#print axioms b06Probe_history0_escape_right_fourth_resumed_lo
#print axioms b06Probe_history0_fourth_outputs_distinct
#print axioms b06Probe_fifth_resumed_lo
#print axioms b06Probe_sixth_resumed_lo
#print axioms b06Probe_history0_escape_left_sixth_resumed_lo
#print axioms b06Probe_history0_escape_right_sixth_resumed_lo
#print axioms b06Probe_history0_sixth_outputs_distinct
#print axioms b06Probe_seventh_resumed_lo
#print axioms b06Probe_history0_escape_left_seventh_resumed_lo
#print axioms b06Probe_history0_escape_right_seventh_resumed_lo
#print axioms b06Probe_eighth_resumed_lo
#print axioms b06Probe_history0_escape_left_eighth_resumed_lo
#print axioms b06Probe_history0_escape_right_eighth_resumed_lo
#print axioms b06Probe_history0_eighth_outputs_distinct
#print axioms b06Probe_ninth_resumed_lo
#print axioms b06Probe_history0_escape_left_ninth_resumed_lo
#print axioms b06Probe_history0_escape_right_ninth_resumed_lo
#print axioms b06Probe_tenth_resumed_lo
#print axioms b06Probe_history0_escape_left_tenth_resumed_lo
#print axioms b06Probe_history0_escape_right_tenth_resumed_lo
#print axioms b06Probe_eleventh_resumed_lo
#print axioms b06Probe_history0_escape_left_eleventh_resumed_lo
#print axioms b06Probe_history0_escape_right_eleventh_resumed_lo
#print axioms b06Probe_history0_eleventh_outputs_distinct
#print axioms b06Probe_twelfth_resumed_lo
#print axioms b06Probe_history0_escape_left_twelfth_resumed_lo
#print axioms b06Probe_history0_escape_right_twelfth_resumed_lo
#print axioms b06Probe_history0_twelfth_outputs_distinct
#print axioms b06Probe_thirteenth_resumed_lo
#print axioms b06Probe_history0_escape_left_thirteenth_resumed_lo
#print axioms b06Probe_history0_escape_right_thirteenth_resumed_lo
#print axioms b06Probe_fourteenth_resumed_lo
#print axioms b06Probe_history0_escape_left_fourteenth_resumed_lo
#print axioms b06Probe_history0_escape_right_fourteenth_resumed_lo
#print axioms b06Probe_history0_fourteenth_outputs_distinct
#print axioms b06Probe_fifteenth_resumed_lo
#print axioms b06Probe_history0_escape_left_fifteenth_resumed_lo
#print axioms b06Probe_history0_escape_right_fifteenth_resumed_lo
#print axioms b06Probe_sixteenth_resumed_lo
#print axioms b06Probe_history0_escape_left_sixteenth_resumed_lo
#print axioms b06Probe_history0_escape_right_sixteenth_resumed_lo
#print axioms b06Probe_history0_sixteenth_outputs_distinct
#print axioms b06Probe_history0_second_outputs_distinct
#print axioms b06Probe_history0_resumed_outputs_distinct
#print axioms b06Probe_resumed_component6_leaf_counts

/-- A positive payload counter decreases by one under the active archive
dispatcher. The fixed continuation is re-entered, the same active counter
pair is rebuilt, and three data-bearing arguments are appended to history. -/
theorem archiveActive_positive_payload_decrement_lo (m k : Nat)
    (seed : Tpl) (suffix : List Tpl) :
    LOSteps
      (applyLOArguments
        (archiveActive (m + 1) (archivePayload (k + 1) (m + 1) seed))
        suffix)
      (applyLOArguments
        (archiveActive (m + 1) (archivePayload k (m + 1) seed))
        (archivePositivePayloadHistory m k seed ++ suffix)) := by
  let frame := archiveFrame (m + 1)
  let current := archivePayload (k + 1) (m + 1) seed
  let predecessor := archivePayload k (m + 1) seed
  let outerSeed := app (tower (m + 2)) current
  let outerPredecessor := app (app (tower m) current) outerSeed
  let retained := [outerSeed, outerPredecessor] ++ suffix
  have hiterate := archiveActive_positive_iterator_suffix_lo m current suffix
  have hdispatch :
      LOSteps
        (applyLOArguments current retained)
        (applyLOArguments
          (app (app frame predecessor) (app seed predecessor)) retained) := by
    simpa [archivePayload, frame, current, predecessor,
      applyLOArguments_append, List.cons_append,
      List.append_assoc, tower, B] using
      tower_positive_s_dispatch_suffix_lo k frame seed retained
  have hactivate := archiveFrame_activate_suffix_lo (m + 1) predecessor
    (app seed predecessor) retained
  have hresult :
      LOSteps
        (applyLOArguments
          (app (app frame predecessor) (app seed predecessor)) retained)
        (applyLOArguments (archiveActive (m + 1) predecessor)
          (app seed predecessor :: retained)) := by
    simpa [frame, applyLOArguments_append, applyLOArguments] using hactivate
  simpa [archivePayload, archivePositivePayloadHistory, frame, current,
    predecessor, outerSeed, outerPredecessor, retained, archiveActive,
    applyLOArguments, List.append_assoc] using
    loSteps_trans hiterate (loSteps_trans hdispatch hresult)

/-- At the payload-zero boundary, the nested zero iterator hands control to
the original seed with its tail and the pending frame callback as arguments.
The outer positive iterator contributes two further retained arguments. This
is an exact selected-path residual, not yet a closed state transition. -/
theorem archiveActive_positive_zero_payload_unfold_lo (m frameLevel : Nat)
    (seed : Tpl) (suffix : List Tpl) :
    let payload := archivePayload 0 frameLevel seed
    let outerSeed := app (tower (m + 2)) payload
    let outerPredecessor := app (app (tower m) payload) outerSeed
    let step := app s (archiveFrame frameLevel)
    let tail := towerZeroIteratorTail step seed
    LOSteps
      (applyLOArguments (archiveActive (m + 1) payload) suffix)
      (applyLOArguments
        (app (app seed tail) (app (app step seed) tail))
        ([outerSeed, outerPredecessor] ++ suffix)) := by
  dsimp only
  let payload := archivePayload 0 frameLevel seed
  let outerSeed := app (tower (m + 2)) payload
  let outerPredecessor := app (app (tower m) payload) outerSeed
  let step := app s (archiveFrame frameLevel)
  let tail := towerZeroIteratorTail step seed
  have houter := archiveActive_positive_iterator_suffix_lo m payload suffix
  have hzero := tower_zero_iterator_suffix_lo step seed
    (outerSeed :: outerPredecessor :: suffix)
  have hzero' :
      LOSteps
        (applyLOArguments
          (app (app payload outerSeed) outerPredecessor) suffix)
        (applyLOArguments
          (app (app seed tail) (app (app step seed) tail))
          ([outerSeed, outerPredecessor] ++ suffix)) := by
    simpa [archivePayload, payload, step, tail, applyLOArguments_append,
      applyLOArguments, tower, B, List.cons_append, List.append_assoc] using hzero
  simpa [archiveActive, payload, outerSeed, outerPredecessor,
    applyLOArguments, List.append_assoc] using loSteps_trans houter hzero'

/-- One stored positive payload unit decrements to zero, then immediately
hands control to the stored seed with the zero-iterator tail and callback.
The positive decrement history and both outer iterator records are retained.
This exposes the branch boundary without claiming that the returned residual
belongs to the same payload grammar. -/
theorem archiveActive_positive_payload_decrement_to_zero_handoff_lo
    (m : Nat) (seed : Tpl) (suffix : List Tpl) :
    let payload := archivePayload 1 (m + 1) seed
    let zeroPayload := archivePayload 0 (m + 1) seed
    let outerSeed := app (tower (m + 2)) zeroPayload
    let outerPredecessor := app (app (tower m) zeroPayload) outerSeed
    let step := app s (archiveFrame (m + 1))
    let tail := towerZeroIteratorTail step seed
    LOSteps
      (applyLOArguments (archiveActive (m + 1) payload) suffix)
      (applyLOArguments
        (app (app seed tail) (app (app step seed) tail))
        ([outerSeed, outerPredecessor] ++
          archivePositivePayloadHistory m 0 seed ++ suffix)) := by
  dsimp only
  let payload := archivePayload 1 (m + 1) seed
  let zeroPayload := archivePayload 0 (m + 1) seed
  let priorHistory := archivePositivePayloadHistory m 0 seed
  let outerSeed := app (tower (m + 2)) zeroPayload
  let outerPredecessor := app (app (tower m) zeroPayload) outerSeed
  let step := app s (archiveFrame (m + 1))
  let tail := towerZeroIteratorTail step seed
  have hdec := archiveActive_positive_payload_decrement_lo m 0 seed suffix
  have hunfold := archiveActive_positive_zero_payload_unfold_lo m (m + 1)
    seed (priorHistory ++ suffix)
  simpa [payload, zeroPayload, priorHistory, outerSeed, outerPredecessor,
    step, tail, archivePayload, archiveFrame, archivePositivePayloadHistory,
    applyLOArguments, List.append_assoc] using loSteps_trans hdec hunfold

#print axioms archiveActive_positive_payload_decrement_to_zero_handoff_lo

/-- If the zero payload's seed is an archived frame, the handed-off tail
becomes the next active payload and that frame's level becomes the new active
level. The pending callback and outer history remain as arguments. -/
theorem archiveActive_positive_zero_frame_handoff_lo
    (m frameLevel nextLevel : Nat) (suffix : List Tpl) :
    let seed := archiveFrame nextLevel
    let payload := archivePayload 0 frameLevel seed
    let outerSeed := app (tower (m + 2)) payload
    let outerPredecessor := app (app (tower m) payload) outerSeed
    let step := app s (archiveFrame frameLevel)
    let tail := towerZeroIteratorTail step seed
    let pending := app (app step seed) tail
    LOSteps
      (applyLOArguments (archiveActive (m + 1) payload) suffix)
      (applyLOArguments (archiveActive nextLevel tail)
        (pending :: outerSeed :: outerPredecessor :: suffix)) := by
  dsimp only
  let seed := archiveFrame nextLevel
  let payload := archivePayload 0 frameLevel seed
  let outerSeed := app (tower (m + 2)) payload
  let outerPredecessor := app (app (tower m) payload) outerSeed
  let step := app s (archiveFrame frameLevel)
  let tail := towerZeroIteratorTail step seed
  let pending := app (app step seed) tail
  have hunfold := archiveActive_positive_zero_payload_unfold_lo
    m frameLevel seed suffix
  have hactivate := archiveFrame_activate_suffix_lo nextLevel tail pending
    (outerSeed :: outerPredecessor :: suffix)
  have hunfold' :
      LOSteps
        (applyLOArguments (archiveActive (m + 1) payload) suffix)
        (applyLOArguments (app (app seed tail) pending)
          ([outerSeed, outerPredecessor] ++ suffix)) := by
    simpa [payload, seed, outerSeed, outerPredecessor, step, tail,
      applyLOArguments, List.append_assoc] using hunfold
  simpa [seed, pending, outerSeed, outerPredecessor, applyLOArguments,
    List.append_assoc] using loSteps_trans hunfold' hactivate

/-- A zero-handoff tail re-enters the frame level stored in its left copy.
For a positive active level, one iterator and two native contractions route
`archiveActive (m+1) tail` to `archiveActive frameLevel (archiveFrame nextLevel)`;
the duplicated tail and iterator history remain in the suffix. -/
theorem archiveActive_handoff_tail_relay_lo
    (m frameLevel nextLevel : Nat) (suffix : List Tpl) :
    let step := app s (archiveFrame frameLevel)
    let tail := app (app step (app B step)) (archiveFrame nextLevel)
    let outerSeed := app (tower (m + 2)) tail
    let outerPredecessor := app (app (tower m) tail) outerSeed
    let copiedTail := app (app B step) (archiveFrame nextLevel)
    LOSteps
      (applyLOArguments (archiveActive (m + 1) tail) suffix)
      (applyLOArguments
        (archiveActive frameLevel (archiveFrame nextLevel))
        (copiedTail :: outerSeed :: outerPredecessor :: suffix)) := by
  dsimp only
  let step := app s (archiveFrame frameLevel)
  let tail := app (app step (app B step)) (archiveFrame nextLevel)
  let outerSeed := app (tower (m + 2)) tail
  let outerPredecessor := app (app (tower m) tail) outerSeed
  let copiedTail := app (app B step) (archiveFrame nextLevel)
  let retained := [outerSeed, outerPredecessor] ++ suffix
  have hiterate := archiveActive_positive_iterator_suffix_lo m tail suffix
  have hcopy := s_continuation_push_suffix_lo
    (archiveFrame frameLevel) (app B step) (archiveFrame nextLevel) retained
  have hframe := s_continuation_push_suffix_lo
    (tower frameLevel) (tower (frameLevel + 1)) (archiveFrame nextLevel)
    (copiedTail :: retained)
  simpa [archiveActive, archiveFrame, step, tail, outerSeed,
    outerPredecessor, copiedTail, retained, applyLOArguments_append,
    applyLOArguments, List.cons_append, List.append_assoc] using
    loSteps_trans hiterate (loSteps_trans hcopy hframe)

/-- The zero active-level follow-up also returns a handoff tail to its prior
frame. Its extra zero-iterator tail and event remain in the retained suffix. -/
theorem archiveActive_zero_handoff_tail_relay_lo
    (frameLevel : Nat) (suffix : List Tpl) :
    let step := app s (archiveFrame frameLevel)
    let tail := app (app step (app B step)) (archiveFrame 0)
    let outerSeed := app (tower 1) tail
    let outerTail := towerZeroIteratorTail tail outerSeed
    let outerEvent := app (app tail outerSeed) outerTail
    let outerPredecessor := app (app (tower 0) tail) outerTail
    let copiedTail := app (app B step) (archiveFrame 0)
    LOSteps
      (applyLOArguments (archiveActive 0 tail) suffix)
      (applyLOArguments (archiveActive frameLevel (archiveFrame 0))
        (copiedTail :: outerTail :: outerPredecessor :: outerEvent :: suffix)) := by
  dsimp only
  let step := app s (archiveFrame frameLevel)
  let tail := app (app step (app B step)) (archiveFrame 0)
  let outerSeed := app (tower 1) tail
  let outerTail := towerZeroIteratorTail tail outerSeed
  let outerEvent := app (app tail outerSeed) outerTail
  let outerPredecessor := app (app (tower 0) tail) outerTail
  let copiedTail := app (app B step) (archiveFrame 0)
  have hzero := archiveActive_zero_iterator_suffix_lo tail suffix
  have hpositive := archiveTower_positive_iterator_suffix_lo 0 tail outerTail
    (outerEvent :: suffix)
  have hcopy := s_continuation_push_suffix_lo
    (archiveFrame frameLevel) (app B step) (archiveFrame 0)
    (outerTail :: outerPredecessor :: outerEvent :: suffix)
  have hframe := s_continuation_push_suffix_lo
    (tower frameLevel) (tower (frameLevel + 1)) (archiveFrame 0)
    (copiedTail :: outerTail :: outerPredecessor :: outerEvent :: suffix)
  simpa [archiveActive, archiveFrame, step, tail, outerSeed, outerTail,
    outerEvent, outerPredecessor, copiedTail, applyLOArguments_append,
    applyLOArguments, List.cons_append, List.append_assoc] using
    loSteps_trans hzero (loSteps_trans hpositive (loSteps_trans hcopy hframe))

/-- A positive two-frame configuration completes one zero-payload handoff and
one return relay in twelve selected LO contractions, ending at the previous
frame level with the next frame as active payload. All generated history is
retained in the explicit suffix. -/
theorem archiveActive_positive_zero_two_frame_cycle_lo
    (m frameLevel nextLevel : Nat) (suffix : List Tpl) :
    let seed := archiveFrame (nextLevel + 1)
    let payload := archivePayload 0 frameLevel seed
    let outerSeed := app (tower (m + 2)) payload
    let outerPredecessor := app (app (tower m) payload) outerSeed
    let step := app s (archiveFrame frameLevel)
    let tail := towerZeroIteratorTail step seed
    let pending := app (app step seed) tail
    let copiedTail := app (app B step) seed
    let returnSeed := app (tower (nextLevel + 2)) tail
    let returnPredecessor := app (app (tower nextLevel) tail) returnSeed
    LOSteps
      (applyLOArguments (archiveActive (m + 1) payload) suffix)
      (applyLOArguments
        (archiveActive frameLevel seed)
        (copiedTail :: returnSeed :: returnPredecessor :: pending ::
          outerSeed :: outerPredecessor :: suffix)) := by
  dsimp only
  let seed := archiveFrame (nextLevel + 1)
  let payload := archivePayload 0 frameLevel seed
  let outerSeed := app (tower (m + 2)) payload
  let outerPredecessor := app (app (tower m) payload) outerSeed
  let step := app s (archiveFrame frameLevel)
  let tail := towerZeroIteratorTail step seed
  let pending := app (app step seed) tail
  let copiedTail := app (app B step) seed
  let returnSeed := app (tower (nextLevel + 2)) tail
  let returnPredecessor :=
    app (app (tower nextLevel) tail) returnSeed
  have hhandoff := archiveActive_positive_zero_frame_handoff_lo
    m frameLevel (nextLevel + 1) suffix
  have hrelay := archiveActive_handoff_tail_relay_lo nextLevel frameLevel
    (nextLevel + 1) (pending :: outerSeed :: outerPredecessor :: suffix)
  have hhandoff' :
      LOSteps
        (applyLOArguments (archiveActive (m + 1) payload) suffix)
        (applyLOArguments (archiveActive (nextLevel + 1) tail)
          (pending :: outerSeed :: outerPredecessor :: suffix)) := by
    simpa [seed, payload, outerSeed, outerPredecessor, step, tail, pending] using
      hhandoff
  have hrelay' :
      LOSteps
        (applyLOArguments (archiveActive (nextLevel + 1) tail)
          (pending :: outerSeed :: outerPredecessor :: suffix))
        (applyLOArguments (archiveActive frameLevel seed)
          (copiedTail :: returnSeed :: returnPredecessor :: pending ::
            outerSeed :: outerPredecessor :: suffix)) := by
    simpa [seed, step, tail, towerZeroIteratorTail, copiedTail,
      returnSeed, returnPredecessor] using
      hrelay
  exact loSteps_trans hhandoff' hrelay'

/-- The exact retained data generated by the two-frame zero handoff. -/
def archiveTwoFrameCycleHistory (m frameLevel nextLevel : Nat) : List Tpl :=
  let seed := archiveFrame (nextLevel + 1)
  let payload := archivePayload 0 frameLevel seed
  let outerSeed := app (tower (m + 2)) payload
  let outerPredecessor := app (app (tower m) payload) outerSeed
  let step := app s (archiveFrame frameLevel)
  let tail := towerZeroIteratorTail step seed
  let pending := app (app step seed) tail
  let copiedTail := app (app B step) seed
  let returnSeed := app (tower (nextLevel + 2)) tail
  let returnPredecessor := app (app (tower nextLevel) tail) returnSeed
  [copiedTail, returnSeed, returnPredecessor, pending,
    outerSeed, outerPredecessor]

/-- Equality of active archive configurations recovers both the active tower
level and the payload. This makes the output of a frame handoff a genuine
syntactic configuration, rather than only an informal parser convention. -/
theorem archiveActive_injective {n m : Nat} {payload other : Tpl}
    (h : archiveActive n payload = archiveActive m other) :
    n = m ∧ payload = other := by
  have houter := Tpl.app.inj h
  have hcore := Tpl.app.inj houter.1
  have hn : n = m := by
    have hleaves := congrArg tplLeaves hcore.1
    rw [tower_tpl_leaves, tower_tpl_leaves] at hleaves
    omega
  exact ⟨hn, hcore.2⟩

/-- Archive frames retain their numerical label injectively. -/
theorem archiveFrame_injective {n m : Nat}
    (h : archiveFrame n = archiveFrame m) : n = m := by
  have houter := Tpl.app.inj h
  have hinner := Tpl.app.inj houter.1
  have hleaves := congrArg tplLeaves hinner.2
  rw [tower_tpl_leaves, tower_tpl_leaves] at hleaves
  omega

/-- The zero iterator's full result syntactically preserves the archived
frame label, even after any common caller suffix is applied. -/
theorem archiveActiveZeroIteratorNext_frame_injective (suffix : List Tpl)
    {left right : Nat}
    (h : applyLOArguments
          (archiveActiveZeroIteratorNext (archiveFrame left)) suffix =
        applyLOArguments
          (archiveActiveZeroIteratorNext (archiveFrame right)) suffix) :
    left = right := by
  apply archiveFrame_injective
  apply archiveActiveZeroIteratorNext_injective
  exact applyLOArguments_suffix_left_injective _ _ suffix h

/-- A raw zero-active state carrying an archived frame returns to the active
grammar at that frame's label after the zero iterator, the duplicated-tail
call, and one frame activation. -/
theorem archiveActive_zero_archiveFrame_reentry_lo (frameLevel : Nat)
    (suffix : List Tpl) :
    let payload := archiveFrame frameLevel
    let seed := app (tower 1) payload
    let tail := towerZeroIteratorTail payload seed
    let event := app (app payload seed) tail
    let generated := app (app (tower 0) payload) tail
    LOSteps
      (applyLOArguments (archiveActive 0 payload) suffix)
      (applyLOArguments (archiveActive frameLevel tail)
        (generated :: event :: suffix)) := by
  dsimp only
  let payload := archiveFrame frameLevel
  let seed := app (tower 1) payload
  let tail := towerZeroIteratorTail payload seed
  let event := app (app payload seed) tail
  have hzero := archiveActive_zero_iterator_suffix_lo payload suffix
  have hpositive := archiveTower_positive_iterator_suffix_lo 0 payload tail
    (event :: suffix)
  have hframe := archiveFrame_activate_suffix_lo frameLevel tail
    (app (app (tower 0) payload) tail) (event :: suffix)
  have hzero' :
      LOSteps
        (applyLOArguments (archiveActive 0 payload) suffix)
        (applyLOArguments (app (app (tower 1) payload) tail)
          (event :: suffix)) := by
    simpa [archiveActiveZeroIteratorNext, archiveActive, payload, seed,
      tail, event, applyLOArguments] using hzero
  simpa [archiveActive, archiveFrame, payload, seed, tail, event,
    applyLOArguments, List.append_assoc] using
    loSteps_trans hzero' (loSteps_trans hpositive hframe)

/-- The first zero-frame return exposes a continuation whose next dispatch
activates the frame stored at the head of its payload. This second bridge
lands at active index zero with a B-applied frame payload. -/
theorem archiveActive_zero_archiveTail_reentry_lo (suffix : List Tpl) :
    let frame := archiveFrame 0
    let firstSeed := app (tower 1) frame
    let payload := towerZeroIteratorTail frame firstSeed
    let seed := app (tower 1) payload
    let tail := towerZeroIteratorTail payload seed
    let event := app (app payload seed) tail
    let generated := app (app (tower 0) payload) tail
    LOSteps
      (applyLOArguments (archiveActive 0 payload) suffix)
      (applyLOArguments (archiveActive 0 (app B frame))
        (firstSeed :: tail :: generated :: event :: suffix)) := by
  dsimp only
  let frame := archiveFrame 0
  let firstSeed := app (tower 1) frame
  let payload := towerZeroIteratorTail frame firstSeed
  let seed := app (tower 1) payload
  let tail := towerZeroIteratorTail payload seed
  let event := app (app payload seed) tail
  let generated := app (app (tower 0) payload) tail
  have hzero := archiveActive_zero_iterator_suffix_lo payload suffix
  have hpositive := archiveTower_positive_iterator_suffix_lo 0 payload tail
    (event :: suffix)
  have hframe := archiveFrame_activate_suffix_lo 0 (app B frame) firstSeed
    (tail :: generated :: event :: suffix)
  have hzero' :
      LOSteps
        (applyLOArguments (archiveActive 0 payload) suffix)
        (applyLOArguments (app (app (tower 1) payload) tail)
          (event :: suffix)) := by
    simpa [archiveActiveZeroIteratorNext, archiveActive, payload, seed,
      tail, event, applyLOArguments] using hzero
  simpa [archiveActive, archiveFrame, payload, frame, firstSeed, seed, tail,
    event, generated, towerZeroIteratorTail, applyLOArguments,
    List.append_assoc] using
    loSteps_trans hzero' (loSteps_trans hpositive hframe)

/-- Two consecutive zero-boundary dispatches from the raw frame seed land at
active index zero with the B-applied frame payload. -/
theorem archiveActive_zero_archiveFrame_two_rounds_lo (suffix : List Tpl) :
    let frame := archiveFrame 0
    let firstSeed := app (tower 1) frame
    let firstTail := towerZeroIteratorTail frame firstSeed
    let firstEvent := app (app frame firstSeed) firstTail
    let firstGenerated := app (app (tower 0) frame) firstTail
    let secondSeed := app (tower 1) firstTail
    let secondTail := towerZeroIteratorTail firstTail secondSeed
    let secondEvent := app (app firstTail secondSeed) secondTail
    let secondGenerated := app (app (tower 0) firstTail) secondTail
    LOSteps
      (applyLOArguments (archiveActive 0 frame) suffix)
      (applyLOArguments (archiveActive 0 (app B frame))
        (firstSeed :: secondTail :: secondGenerated :: secondEvent ::
          firstGenerated :: firstEvent :: suffix)) := by
  dsimp only
  let frame := archiveFrame 0
  let firstSeed := app (tower 1) frame
  let firstTail := towerZeroIteratorTail frame firstSeed
  let firstEvent := app (app frame firstSeed) firstTail
  let firstGenerated := app (app (tower 0) frame) firstTail
  let secondSeed := app (tower 1) firstTail
  let secondTail := towerZeroIteratorTail firstTail secondSeed
  let secondEvent := app (app firstTail secondSeed) secondTail
  let secondGenerated := app (app (tower 0) firstTail) secondTail
  have hfirst := archiveActive_zero_archiveFrame_reentry_lo 0 suffix
  have hsecond := archiveActive_zero_archiveTail_reentry_lo
    (firstGenerated :: firstEvent :: suffix)
  simpa [archiveActive, archiveFrame, frame, firstSeed, firstTail,
    firstEvent, firstGenerated, secondSeed, secondTail, secondEvent,
    secondGenerated, towerZeroIteratorTail, applyLOArguments,
    List.append_assoc] using loSteps_trans hfirst hsecond

/-- Exact eight-step zero-frame re-entry, preserving the generated event and
any caller suffix. -/
theorem archiveActive_zero_archiveFrame_reentry_lo_exact (suffix : List Tpl) :
    let frame := archiveFrame 0
    let seed := app (tower 1) frame
    let tail := towerZeroIteratorTail frame seed
    let event := app (app frame seed) tail
    let generated := app (app (tower 0) frame) tail
    LOStepsExact 8
      (applyLOArguments (archiveActive 0 frame) suffix)
      (applyLOArguments (archiveActive 0 tail) (generated :: event :: suffix)) := by
  dsimp only
  let frame := archiveFrame 0
  let seed := app (tower 1) frame
  let tail := towerZeroIteratorTail frame seed
  let event := app (app frame seed) tail
  let generated := app (app (tower 0) frame) tail
  have hzero := tower_zero_iterator_suffix_lo_exact frame seed suffix
  have hpositive := archiveTower_positive_iterator_suffix_lo_exact 0 frame tail
    (event :: suffix)
  have hframe := archiveFrame_activate_suffix_lo_exact 0 tail generated
    (event :: suffix)
  have hzero' :
      LOStepsExact 5
        (applyLOArguments (archiveActive 0 frame) suffix)
        (applyLOArguments (app (app seed tail) event) suffix) := by
    simpa [archiveActive, applyLOArguments] using hzero
  have hpositive' :
      LOStepsExact 2
        (applyLOArguments (app (app seed tail) event) suffix)
        (applyLOArguments (archiveFrame 0) (tail :: generated :: event :: suffix)) := by
    simpa [frame, event, generated, archiveActive, applyLOArguments,
      applyLOArguments_append, List.cons_append, List.append_assoc,
      towerZeroIteratorTail, tower, A, B, archiveFrame, seed] using hpositive
  have hframe' :
      LOStepsExact 1
        (applyLOArguments (archiveFrame 0) (tail :: generated :: event :: suffix))
        (applyLOArguments (archiveActive 0 tail) (generated :: event :: suffix)) := by
    simpa [archiveFrame, archiveActive, applyLOArguments,
      applyLOArguments_append, List.cons_append, List.append_assoc] using hframe
  simpa using loStepsExact_trans hzero' (loStepsExact_trans hpositive' hframe')

/-- Exact eight-step second zero-boundary re-entry, with the first round's
history and the caller suffix carried unchanged behind the new records. -/
theorem archiveActive_zero_archiveTail_reentry_lo_exact (suffix : List Tpl) :
    let frame := archiveFrame 0
    let firstSeed := app (tower 1) frame
    let payload := towerZeroIteratorTail frame firstSeed
    let seed := app (tower 1) payload
    let tail := towerZeroIteratorTail payload seed
    let event := app (app payload seed) tail
    let generated := app (app (tower 0) payload) tail
    LOStepsExact 8
      (applyLOArguments (archiveActive 0 payload) suffix)
      (applyLOArguments (archiveActive 0 (app B frame))
        (firstSeed :: tail :: generated :: event :: suffix)) := by
  dsimp only
  let frame := archiveFrame 0
  let firstSeed := app (tower 1) frame
  let payload := towerZeroIteratorTail frame firstSeed
  let seed := app (tower 1) payload
  let tail := towerZeroIteratorTail payload seed
  let event := app (app payload seed) tail
  let generated := app (app (tower 0) payload) tail
  have hzero := tower_zero_iterator_suffix_lo_exact payload seed suffix
  have hpositive := archiveTower_positive_iterator_suffix_lo_exact 0 payload tail
    (event :: suffix)
  have hframe := archiveFrame_activate_suffix_lo_exact 0 (app B frame) firstSeed
    (tail :: generated :: event :: suffix)
  have hzero' :
      LOStepsExact 5
        (applyLOArguments (archiveActive 0 payload) suffix)
        (applyLOArguments (app (app seed tail) event) suffix) := by
    simpa [archiveActive, applyLOArguments] using hzero
  have hpositive' :
      LOStepsExact 2
        (applyLOArguments (app (app seed tail) event) suffix)
        (applyLOArguments (archiveFrame 0)
          (app B frame :: firstSeed :: tail :: generated :: event :: suffix)) := by
    simpa [frame, event, generated, archiveActive, applyLOArguments,
      applyLOArguments_append, List.cons_append, List.append_assoc,
      towerZeroIteratorTail, tower, A, B, archiveFrame, payload, firstSeed,
      seed] using hpositive
  have hframe' :
      LOStepsExact 1
        (applyLOArguments (archiveFrame 0)
          (app B frame :: firstSeed :: tail :: generated :: event :: suffix))
        (applyLOArguments (archiveActive 0 (app B frame))
          (firstSeed :: tail :: generated :: event :: suffix)) := by
    simpa [archiveFrame, archiveActive, applyLOArguments,
      applyLOArguments_append, List.cons_append, List.append_assoc] using hframe
  simpa using loStepsExact_trans hzero' (loStepsExact_trans hpositive' hframe')

/-- The two zero-frame rounds form an exact 16-contraction path into the
first B-power state, with all generated history before the caller suffix. -/
theorem archiveActive_zero_archiveFrame_two_rounds_lo_exact (suffix : List Tpl) :
    let frame := archiveFrame 0
    let firstSeed := app (tower 1) frame
    let firstTail := towerZeroIteratorTail frame firstSeed
    let firstEvent := app (app frame firstSeed) firstTail
    let firstGenerated := app (app (tower 0) frame) firstTail
    let secondSeed := app (tower 1) firstTail
    let secondTail := towerZeroIteratorTail firstTail secondSeed
    let secondEvent := app (app firstTail secondSeed) secondTail
    let secondGenerated := app (app (tower 0) firstTail) secondTail
    LOStepsExact 16
      (applyLOArguments (archiveActive 0 frame) suffix)
      (applyLOArguments (archiveActive 0 (app B frame))
        (firstSeed :: secondTail :: secondGenerated :: secondEvent ::
          firstGenerated :: firstEvent :: suffix)) := by
  dsimp only
  let frame := archiveFrame 0
  let firstSeed := app (tower 1) frame
  let firstTail := towerZeroIteratorTail frame firstSeed
  let firstEvent := app (app frame firstSeed) firstTail
  let firstGenerated := app (app (tower 0) frame) firstTail
  let secondSeed := app (tower 1) firstTail
  let secondTail := towerZeroIteratorTail firstTail secondSeed
  let secondEvent := app (app firstTail secondSeed) secondTail
  let secondGenerated := app (app (tower 0) firstTail) secondTail
  have hfirst := archiveActive_zero_archiveFrame_reentry_lo_exact suffix
  have hsecond := archiveActive_zero_archiveTail_reentry_lo_exact
    (firstGenerated :: firstEvent :: suffix)
  have hsecond' :
      LOStepsExact 8
        (applyLOArguments (archiveActive 0 firstTail)
          (firstGenerated :: firstEvent :: suffix))
        (applyLOArguments (archiveActive 0 (app B frame))
          (firstSeed :: secondTail :: secondGenerated :: secondEvent ::
            firstGenerated :: firstEvent :: suffix)) := by
    simpa [frame, firstSeed, firstTail, secondSeed, secondTail, secondEvent,
      secondGenerated, towerZeroIteratorTail, archiveActive, applyLOArguments,
      List.append_assoc] using hsecond
  simpa [frame, firstSeed, firstTail, firstEvent, firstGenerated,
    secondSeed, secondTail, secondEvent, secondGenerated, archiveActive,
    applyLOArguments, List.append_assoc] using
      loStepsExact_trans hfirst hsecond'

/-- From the frame-headed S relay, the exact two-contraction activation and
the exact 16-step zero-frame cycle reach the first B-power active state. The
intermediate relay value and caller suffix remain in the generated history. -/
theorem archiveFrame_s_continuation_to_BPower_one_lo_exact
    (value : Tpl) (suffix : List Tpl) :
    let frame := archiveFrame 0
    let firstSeed := app (tower 1) frame
    let firstTail := towerZeroIteratorTail frame firstSeed
    let firstEvent := app (app frame firstSeed) firstTail
    let firstGenerated := app (app (tower 0) frame) firstTail
    let secondSeed := app (tower 1) firstTail
    let secondTail := towerZeroIteratorTail firstTail secondSeed
    let secondEvent := app (app firstTail secondSeed) secondTail
    let secondGenerated := app (app (tower 0) firstTail) secondTail
    LOStepsExact 18
      (applyLOArguments
        (app (app (app s frame) value) frame) suffix)
      (applyLOArguments (archiveActive 0 (app B frame))
        (firstSeed :: secondTail :: secondGenerated :: secondEvent ::
          firstGenerated :: firstEvent :: app value frame :: suffix)) := by
  dsimp only
  let frame := archiveFrame 0
  let firstSeed := app (tower 1) frame
  let firstTail := towerZeroIteratorTail frame firstSeed
  let firstEvent := app (app frame firstSeed) firstTail
  let firstGenerated := app (app (tower 0) frame) firstTail
  let secondSeed := app (tower 1) firstTail
  let secondTail := towerZeroIteratorTail firstTail secondSeed
  let secondEvent := app (app firstTail secondSeed) secondTail
  let secondGenerated := app (app (tower 0) firstTail) secondTail
  let hrelay := archiveFrame_s_continuation_activate_lo_exact 0 value suffix
  have hcycle := archiveActive_zero_archiveFrame_two_rounds_lo_exact
    (app value frame :: suffix)
  have hcycle' :
      LOStepsExact 16
        (applyLOArguments (archiveActive 0 frame)
          (app value frame :: suffix))
        (applyLOArguments (archiveActive 0 (app B frame))
          (firstSeed :: secondTail :: secondGenerated :: secondEvent ::
            firstGenerated :: firstEvent :: app value frame :: suffix)) := by
    simpa [frame, firstSeed, firstTail, secondSeed, secondTail, secondEvent,
      secondGenerated, archiveActive, applyLOArguments, List.append_assoc] using hcycle
  simpa [frame, firstSeed, firstTail, firstEvent, firstGenerated,
    secondSeed, secondTail, secondEvent, secondGenerated, archiveActive,
    applyLOArguments, List.append_assoc] using loStepsExact_trans hrelay hcycle'

#print axioms archiveActive_zero_archiveFrame_reentry_lo_exact
#print axioms archiveActive_zero_archiveTail_reentry_lo_exact
#print axioms archiveActive_zero_archiveFrame_two_rounds_lo_exact
#print axioms archiveFrame_s_continuation_to_BPower_one_lo_exact

/-- A saturated `B = S S` call expands in two selected LO contractions,
preserving any further caller arguments. -/
theorem B_application_suffix_lo (x y z : Tpl) (suffix : List Tpl) :
    LOSteps
      (applyLOArguments (app (app (app B x) y) z) suffix)
      (applyLOArguments (app (app y z) (app (app x y) z)) suffix) := by
  have hfirst := s_continuation_push_suffix_lo s x y (z :: suffix)
  have hsecond := s_continuation_push_suffix_lo y (app x y) z suffix
  simpa [B, applyLOArguments, List.cons_append] using
    loSteps_trans hfirst hsecond

/-- Exact-length form of saturated `B` expansion with caller arguments. -/
theorem B_application_suffix_lo_exact (x y z : Tpl) (suffix : List Tpl) :
    LOStepsExact 2
      (applyLOArguments (app (app (app B x) y) z) suffix)
      (applyLOArguments (app (app y z) (app (app x y) z)) suffix) := by
  have hfirst := s_continuation_push_suffix_lo_exact s x y (z :: suffix)
  have hsecond := s_continuation_push_suffix_lo_exact y (app x y) z suffix
  simpa [B, applyLOArguments, List.cons_append] using
    loStepsExact_trans hfirst hsecond

#print axioms B_application_suffix_lo_exact

/-- Uniform nine-contraction prefix for every positive B-iterate payload.
After the zero iterator and positive tower pair, the payload's outer B layer
exposes its predecessor applied to the generated argument. -/
theorem archiveActive_zero_BPower_nine_lo (k : Nat) (suffix : List Tpl) :
    let frame := archiveFrame 0
    let previous := bIter k frame
    let payload := app B previous
    let seed := app (tower 1) payload
    let tail := towerZeroIteratorTail payload seed
    let event := app (app payload seed) tail
    let generated := app (app (tower 0) payload) tail
    LOStepsExact 9
      (applyLOArguments (archiveActive 0 payload) suffix)
      (applyLOArguments
        (app (app tail generated) (app (app previous tail) generated))
        (event :: suffix)) := by
  dsimp only
  let frame := archiveFrame 0
  let previous := bIter k frame
  let payload := app B previous
  let seed := app (tower 1) payload
  let tail := towerZeroIteratorTail payload seed
  let event := app (app payload seed) tail
  let generated := app (app (tower 0) payload) tail
  have hzero := tower_zero_iterator_suffix_lo_exact payload seed suffix
  have hpositive := archiveTower_positive_iterator_suffix_lo_exact 0 payload tail
    (event :: suffix)
  have hB := B_application_suffix_lo_exact previous tail generated
    (event :: suffix)
  simpa [archiveActive, archiveFrame, frame, previous, payload, seed, tail,
    event, generated, bIter, towerZeroIteratorTail, B, applyLOArguments,
    List.append_assoc] using loStepsExact_trans hzero
      (loStepsExact_trans hpositive hB)

/-- From the returned B-frame payload, the next nine contractions expose an
exact continuation residual. This identifies the first post-return state
without assuming that it belongs to the old tower-stack grammar. -/
theorem archiveActive_zero_BFrame_nine_lo (suffix : List Tpl) :
    let frame := archiveFrame 0
    let payload := app B frame
    let seed := app (tower 1) payload
    let tail := towerZeroIteratorTail payload seed
    let event := app (app payload seed) tail
    let generated := app (app (tower 0) payload) tail
    let callback := app (app frame tail) generated
    LOSteps
      (applyLOArguments (archiveActive 0 payload) suffix)
      (applyLOArguments (app (app tail generated) callback)
        (event :: suffix)) := by
  dsimp only
  have h := archiveActive_zero_BPower_nine_lo 0 suffix
  simpa [bIter] using loStepsExact_to_loSteps h

/-- Four further contractions expose one more nested B layer in the exact
step-25 residual. The generated event and all earlier caller data remain
after the new residual. -/
theorem archiveActive_zero_BFrame_thirteen_lo (suffix : List Tpl) :
    let frame := archiveFrame 0
    let payload := app B frame
    let seed := app (tower 1) payload
    let tail := towerZeroIteratorTail payload seed
    let event := app (app payload seed) tail
    let generated := app (app (tower 0) payload) tail
    let callback := app (app frame tail) generated
    let relay := app (app frame (app B payload)) seed
    LOSteps
      (applyLOArguments (archiveActive 0 payload) suffix)
      (applyLOArguments
        (app (app seed relay) (app (app payload seed) relay))
        (generated :: callback :: event :: suffix)) := by
  dsimp only
  let frame := archiveFrame 0
  let payload := app B frame
  let seed := app (tower 1) payload
  let tail := towerZeroIteratorTail payload seed
  let event := app (app payload seed) tail
  let generated := app (app (tower 0) payload) tail
  let callback := app (app frame tail) generated
  let relay := app (app frame (app B payload)) seed
  have h9 := archiveActive_zero_BFrame_nine_lo suffix
  have hB1 := B_application_suffix_lo frame (app B payload) seed
    (generated :: callback :: event :: suffix)
  have hB2 := B_application_suffix_lo payload seed relay
    (generated :: callback :: event :: suffix)
  simpa [archiveActive, archiveFrame, frame, payload, seed, tail, event,
    generated, callback, relay, towerZeroIteratorTail, B, applyLOArguments,
    List.append_assoc] using loSteps_trans h9 (loSteps_trans hB1 hB2)

/-- The positive tower prefix now calls the relay exposed by the previous
nested-B expansion. Its next B frame is exposed in two more LO steps. -/
theorem archiveActive_zero_BFrame_seventeen_lo (suffix : List Tpl) :
    let frame := archiveFrame 0
    let payload := app B frame
    let seed := app (tower 1) payload
    let tail := towerZeroIteratorTail payload seed
    let event := app (app payload seed) tail
    let generated := app (app (tower 0) payload) tail
    let callback := app (app frame tail) generated
    let relay := app (app frame (app B payload)) seed
    let dispatchArg := app (app payload seed) relay
    let nextGenerated := app (app (tower 0) payload) relay
    LOSteps
      (applyLOArguments (archiveActive 0 payload) suffix)
      (applyLOArguments
        (app (app relay nextGenerated)
          (app (app frame relay) nextGenerated))
        (dispatchArg :: generated :: callback :: event :: suffix)) := by
  dsimp only
  let frame := archiveFrame 0
  let payload := app B frame
  let seed := app (tower 1) payload
  let tail := towerZeroIteratorTail payload seed
  let event := app (app payload seed) tail
  let generated := app (app (tower 0) payload) tail
  let callback := app (app frame tail) generated
  let relay := app (app frame (app B payload)) seed
  let dispatchArg := app (app payload seed) relay
  let nextGenerated := app (app (tower 0) payload) relay
  have h13 := archiveActive_zero_BFrame_thirteen_lo suffix
  have hpositive := archiveTower_positive_iterator_suffix_lo 0 payload relay
    (dispatchArg :: generated :: callback :: event :: suffix)
  have hB := B_application_suffix_lo frame relay nextGenerated
    (dispatchArg :: generated :: callback :: event :: suffix)
  simpa [archiveActive, archiveFrame, frame, payload, seed, tail, event,
    generated, callback, relay, dispatchArg, nextGenerated,
    towerZeroIteratorTail, B, applyLOArguments, List.append_assoc] using
    loSteps_trans h13 (loSteps_trans hpositive hB)

/-- The final relay contraction re-enters the active grammar with one more B
wrapper around the frame payload, preserving every intermediate argument. -/
theorem archiveActive_zero_BFrame_eighteen_lo_exact (suffix : List Tpl) :
    let frame := archiveFrame 0
    let payload := app B frame
    let seed := app (tower 1) payload
    let tail := towerZeroIteratorTail payload seed
    let event := app (app payload seed) tail
    let generated := app (app (tower 0) payload) tail
    let callback := app (app frame tail) generated
    let relay := app (app frame (app B payload)) seed
    let dispatchArg := app (app payload seed) relay
    let nextGenerated := app (app (tower 0) payload) relay
    let callbackNext := app (app frame relay) nextGenerated
    LOStepsExact 18
      (applyLOArguments (archiveActive 0 payload) suffix)
      (applyLOArguments (archiveActive 0 (app B payload))
        (seed :: nextGenerated :: callbackNext :: dispatchArg :: generated ::
          callback :: event :: suffix)) := by
  dsimp only
  let frame := archiveFrame 0
  let payload := app B frame
  let seed := app (tower 1) payload
  let tail := towerZeroIteratorTail payload seed
  let event := app (app payload seed) tail
  let generated := app (app (tower 0) payload) tail
  let callback := app (app frame tail) generated
  let relay := app (app frame (app B payload)) seed
  let dispatchArg := app (app payload seed) relay
  let nextGenerated := app (app (tower 0) payload) relay
  let callbackNext := app (app frame relay) nextGenerated
  have h9 := archiveActive_zero_BPower_nine_lo 0 suffix
  have hB1 := B_application_suffix_lo_exact frame (app B payload) seed
    (generated :: callback :: event :: suffix)
  have hB2 := B_application_suffix_lo_exact payload seed relay
    (generated :: callback :: event :: suffix)
  have h13 := loStepsExact_trans h9 (loStepsExact_trans hB1 hB2)
  have hpositive := archiveTower_positive_iterator_suffix_lo_exact 0 payload relay
    (dispatchArg :: generated :: callback :: event :: suffix)
  have hB3 := B_application_suffix_lo_exact frame relay nextGenerated
    (dispatchArg :: generated :: callback :: event :: suffix)
  have h17 := loStepsExact_trans h13
    (loStepsExact_trans hpositive hB3)
  have hactivate := archiveFrame_activate_suffix_lo_exact 0 (app B payload) seed
    (nextGenerated :: callbackNext :: dispatchArg :: generated :: callback ::
      event :: suffix)
  simpa [archiveActive, archiveFrame, frame, payload, seed, tail, event,
    generated, callback, relay, dispatchArg, nextGenerated, callbackNext,
    towerZeroIteratorTail, B, bIter, applyLOArguments, List.append_assoc] using
    loStepsExact_trans h17 hactivate

#print axioms archiveActive_zero_BFrame_eighteen_lo_exact

theorem archiveActive_zero_BFrame_eighteen_lo (suffix : List Tpl) :
    let frame := archiveFrame 0
    let payload := app B frame
    let seed := app (tower 1) payload
    let tail := towerZeroIteratorTail payload seed
    let event := app (app payload seed) tail
    let generated := app (app (tower 0) payload) tail
    let callback := app (app frame tail) generated
    let relay := app (app frame (app B payload)) seed
    let dispatchArg := app (app payload seed) relay
    let nextGenerated := app (app (tower 0) payload) relay
    let callbackNext := app (app frame relay) nextGenerated
    LOSteps
      (applyLOArguments (archiveActive 0 payload) suffix)
      (applyLOArguments (archiveActive 0 (app B payload))
        (seed :: nextGenerated :: callbackNext :: dispatchArg :: generated ::
          callback :: event :: suffix)) := by
  exact loStepsExact_to_loSteps (archiveActive_zero_BFrame_eighteen_lo_exact suffix)

/-- The two-frame zero handoff's returned configuration uniquely determines
both the previous frame level and the successor frame level. -/
theorem archiveTwoFrameCycleState_injective {frameLevel frameLevel'
    nextLevel nextLevel' : Nat}
    (h : archiveActive frameLevel (archiveFrame (nextLevel + 1)) =
      archiveActive frameLevel' (archiveFrame (nextLevel' + 1))) :
    frameLevel = frameLevel' ∧ nextLevel = nextLevel' := by
  obtain ⟨hframe, hpayload⟩ := archiveActive_injective h
  exact ⟨hframe, by
    have hnext := archiveFrame_injective hpayload
    omega⟩

/-- The two-frame zero-handoff theorem returns exactly the configuration whose
two level parameters are decoded by `archiveTwoFrameCycleState_injective`. -/
theorem archiveActive_positive_zero_two_frame_cycle_reaches_decoded_state
    (m frameLevel nextLevel : Nat) (suffix : List Tpl) :
    LOSteps
      (applyLOArguments
        (archiveActive (m + 1)
          (archivePayload 0 frameLevel (archiveFrame (nextLevel + 1))))
        suffix)
      (applyLOArguments
        (archiveActive frameLevel (archiveFrame (nextLevel + 1)))
        (archiveTwoFrameCycleHistory m frameLevel nextLevel ++ suffix)) := by
  simpa [archiveTwoFrameCycleHistory] using
    archiveActive_positive_zero_two_frame_cycle_lo m frameLevel nextLevel suffix

/-- A positive second level dispatches its active tower through the archived
frame, reopening `archiveActive` with the two level roles exchanged. -/
theorem archiveActive_positive_frame_payload_step_lo (k n : Nat)
    (suffix : List Tpl) :
    let seed := archiveFrame (n + 1)
    let nextPayload := app (tower (k + 2)) seed
    let generated := app (app (tower k) seed) nextPayload
    LOSteps
      (applyLOArguments (archiveActive (k + 1) seed) suffix)
      (applyLOArguments (archiveActive (n + 1) nextPayload)
        (generated :: suffix)) := by
  dsimp only
  let seed := archiveFrame (n + 1)
  let nextPayload := app (tower (k + 2)) seed
  let generated := app (app (tower k) seed) nextPayload
  have hiterate := archiveActive_positive_iterator_suffix_lo k seed suffix
  have hframe := archiveFrame_activate_suffix_lo (n + 1) nextPayload
    generated suffix
  simpa [archiveActivePositiveIteratorNext, archiveActive, archiveFrame,
    seed, nextPayload, generated, applyLOArguments, List.append_assoc] using
    loSteps_trans hiterate hframe

/-- A positive active counter can traverse any finite stack of positive tower
wrappers over its matching archived frame, then re-enter at the same active
index with one new tower wrapper prepended to the payload. All predecessor
readbacks and the iterator-generated argument are retained in order. -/
theorem archiveActive_positive_tower_stack_reentry_lo (n : Nat)
    (hn : 0 < n) (levels : List Nat)
    (hpositive : ∀ level, level ∈ levels → 0 < level)
    (suffix : List Tpl) :
    let frame := archiveFrame n
    let payload := archiveTowerStack levels frame
    let nextPayload := app (tower (n + 1)) payload
    let generated := app (app (tower (n - 1)) payload) nextPayload
    LOSteps
      (applyLOArguments (archiveActive n payload) suffix)
      (applyLOArguments (archiveActive n nextPayload)
        (archiveTowerStackHistory levels frame nextPayload ++
          generated :: suffix)) := by
  dsimp only
  let frame := archiveFrame n
  let payload := archiveTowerStack levels frame
  let nextPayload := app (tower (n + 1)) payload
  let generated := app (app (tower (n - 1)) payload) nextPayload
  have hpred : n - 1 + 1 = n := by omega
  have hnext : n - 1 + 2 = n + 1 := by omega
  have hiterate := archiveActive_positive_iterator_suffix_lo
    (n - 1) payload suffix
  have hiterate' :
      LOSteps
        (applyLOArguments (archiveActive n payload) suffix)
        (applyLOArguments (archiveTowerStack levels frame)
          (nextPayload :: generated :: suffix)) := by
    simpa [hpred, hnext, archiveActivePositiveIteratorNext, archiveActive,
      archiveTowerStack, frame, payload, nextPayload, generated,
      applyLOArguments] using hiterate
  have hunroll := archiveTowerStack_frame_activate_suffix_lo n levels
    hpositive nextPayload generated suffix
  simpa [frame, payload, nextPayload, generated, hpred, hnext,
    archiveActivePositiveIteratorNext, archiveActive, archiveFrame,
    archiveTowerStack, applyLOArguments, List.append_assoc] using
    loSteps_trans hiterate' hunroll

/-- Repeat the positive stack macro any finite number of times. The level
stack grows by prepending `n+1` each round, and the exact generated history is
the concatenation of the round prefixes in reverse chronological order. -/
theorem archiveActive_positive_tower_stack_iterated_lo (n : Nat)
    (hn : 0 < n) (levels : List Nat)
    (hpositive : ∀ level, level ∈ levels → 0 < level)
    (rounds : Nat) (suffix : List Tpl) :
    LOSteps
      (applyLOArguments
        (archiveActive n (archiveTowerStack levels (archiveFrame n))) suffix)
      (applyLOArguments
        (archiveActive n
          (archiveTowerStack (archiveTowerStackIterLevels n levels rounds)
            (archiveFrame n)))
        (archiveTowerStackRunHistory n (archiveFrame n) levels rounds ++ suffix)) := by
  have hpositive_iter : ∀ rounds level,
      level ∈ archiveTowerStackIterLevels n levels rounds → 0 < level := by
    intro count
    induction count with
    | zero =>
        intro level hmem
        exact hpositive level hmem
    | succ count ih =>
        intro level hmem
        simp only [archiveTowerStackIterLevels, List.mem_cons] at hmem
        rcases hmem with heq | htail
        · omega
        · exact ih level htail
  induction rounds generalizing suffix with
  | zero => exact LOSteps.refl _
  | succ rounds ih =>
      let currentLevels := archiveTowerStackIterLevels n levels rounds
      have hprev := ih (suffix := suffix)
      have hstep := archiveActive_positive_tower_stack_reentry_lo n hn
        currentLevels (hpositive_iter rounds) (archiveTowerStackRunHistory
          n (archiveFrame n) levels rounds ++ suffix)
      simpa [archiveTowerStackIterLevels, archiveTowerStackRunHistory,
        archiveTowerStackRoundHistory, currentLevels, archiveActive,
        archiveTowerStack, applyLOArguments, List.append_assoc] using
        loSteps_trans hprev hstep

/-- Each positive-stack round adds the exact leaf count of one new tower. -/
theorem archiveTowerStack_iterated_leaves (n : Nat) (levels : List Nat)
    (frame : Tpl) (rounds : Nat) :
    tplLeaves (archiveTowerStack
      (archiveTowerStackIterLevels n levels rounds) frame) =
      tplLeaves (archiveTowerStack levels frame) +
        rounds * tplLeaves (tower (n + 1)) := by
  induction rounds with
  | zero => simp [archiveTowerStackIterLevels]
  | succ rounds ih =>
      simp only [archiveTowerStackIterLevels, archiveTowerStack, tplLeaves]
      rw [ih]
      rw [Nat.succ_mul]
      omega

/-- A tower-stack wrapper never decreases the number of leaves. -/
theorem archiveTowerStack_leaves_mono (levels : List Nat) (frame : Tpl) :
    tplLeaves frame ≤ tplLeaves (archiveTowerStack levels frame) := by
  induction levels with
  | nil => simp [archiveTowerStack]
  | cons level rest ih =>
      simp only [archiveTowerStack, tplLeaves]
      omega

/-- The second zero-boundary endpoint is not in the existing tower-stack
payload grammar over its archived frame. -/
theorem archiveBFrame_not_tower_stack (levels : List Nat) :
    app B (archiveFrame 0) ≠ archiveTowerStack levels (archiveFrame 0) := by
  intro h
  have hleaves := congrArg tplLeaves h
  have hframe : tplLeaves (archiveFrame 0) = 13 := by
    simp [archiveFrame, tplLeaves, tower_tpl_leaves]
  have hblue : tplLeaves B = 2 := by simp [B, tplLeaves]
  cases levels with
  | nil =>
      simp only [archiveTowerStack, tplLeaves] at hleaves
      rw [hblue, hframe] at hleaves
      omega
  | cons level rest =>
      simp only [archiveTowerStack, tplLeaves] at hleaves
      rw [hblue, hframe, tower_tpl_leaves] at hleaves
      have hrest := archiveTowerStack_leaves_mono rest (archiveFrame 0)
      rw [hframe] at hrest
      omega

/-- With the starting stack fixed, the visible endpoint payload uniquely
determines how many positive re-entry rounds have occurred. -/
theorem archiveActive_positive_tower_stack_rounds_injective (n : Nat)
    (levels : List Nat) (frame : Tpl) {left right : Nat}
    (h : archiveActive n
          (archiveTowerStack (archiveTowerStackIterLevels n levels left) frame) =
        archiveActive n
          (archiveTowerStack (archiveTowerStackIterLevels n levels right) frame)) :
    left = right := by
  have hpayload := (archiveActive_injective h).2
  have hleaves := congrArg tplLeaves hpayload
  rw [archiveTowerStack_iterated_leaves, archiveTowerStack_iterated_leaves] at hleaves
  have hmul := Nat.add_left_cancel hleaves
  have hstride : 0 < tplLeaves (tower (n + 1)) := by
    rw [tower_tpl_leaves]
    omega
  exact Nat.mul_right_cancel hstride hmul

/-- The positive re-entry state still uniquely encodes both levels: its
active index stores `nextLevel`, and the tower nested in the payload stores
`frameLevel`. -/
theorem archiveTwoFramePositiveReentryState_injective
    {frameLevel frameLevel' nextLevel nextLevel' : Nat}
    (h : archiveActive (nextLevel + 1)
          (app (tower (frameLevel + 1)) (archiveFrame (nextLevel + 1))) =
        archiveActive (nextLevel' + 1)
          (app (tower (frameLevel' + 1)) (archiveFrame (nextLevel' + 1)))) :
    frameLevel = frameLevel' ∧ nextLevel = nextLevel' := by
  obtain ⟨hactive, hpayload⟩ := archiveActive_injective h
  have hnext : nextLevel = nextLevel' := by omega
  have hparts := Tpl.app.inj hpayload
  have hframe : frameLevel = frameLevel' := by
    have hleaves := congrArg tplLeaves hparts.1
    rw [tower_tpl_leaves, tower_tpl_leaves] at hleaves
    omega
  exact ⟨hframe, hnext⟩

/-- From the two-frame zero handoff, one positive dispatch of the returned
level re-enters the active-configuration grammar. The old frame level moves
into a tower-indexed payload, while the next frame level becomes the active
index; all cycle history, the new generated argument, and caller suffix are
retained in order. -/
theorem archiveActive_positive_zero_two_frame_positive_reentry_lo
    (outerLevel frameLevel nextLevel : Nat) (hframeLevel : 0 < frameLevel)
    (suffix : List Tpl) :
    let seed := archiveFrame (nextLevel + 1)
    let nextPayload := app (tower (frameLevel + 1)) seed
    let generated := app (app (tower (frameLevel - 1)) seed) nextPayload
    LOSteps
      (applyLOArguments
        (archiveActive (outerLevel + 1)
          (archivePayload 0 frameLevel seed)) suffix)
      (applyLOArguments
        (archiveActive (nextLevel + 1) nextPayload)
        (generated :: archiveTwoFrameCycleHistory outerLevel frameLevel
          nextLevel ++ suffix)) := by
  dsimp only
  let seed := archiveFrame (nextLevel + 1)
  let nextPayload := app (tower (frameLevel + 1)) seed
  let generated := app (app (tower (frameLevel - 1)) seed) nextPayload
  have hpred : frameLevel - 1 + 1 = frameLevel := by omega
  have hnext : frameLevel - 1 + 2 = frameLevel + 1 := by omega
  have hcycle := archiveActive_positive_zero_two_frame_cycle_lo
    outerLevel frameLevel nextLevel suffix
  have hcycle' :
      LOSteps
        (applyLOArguments
          (archiveActive (outerLevel + 1)
            (archivePayload 0 frameLevel seed)) suffix)
        (applyLOArguments (archiveActive frameLevel seed)
          (archiveTwoFrameCycleHistory outerLevel frameLevel nextLevel ++ suffix)) := by
    simpa [seed, archiveTwoFrameCycleHistory] using hcycle
  have hdispatch := archiveActive_positive_frame_payload_step_lo
    (frameLevel - 1) nextLevel
    (archiveTwoFrameCycleHistory outerLevel frameLevel nextLevel ++ suffix)
  have hdispatch' :
      LOSteps
        (applyLOArguments (archiveActive frameLevel seed)
          (archiveTwoFrameCycleHistory outerLevel frameLevel nextLevel ++ suffix))
        (applyLOArguments (archiveActive (nextLevel + 1) nextPayload)
          (generated :: archiveTwoFrameCycleHistory outerLevel frameLevel
            nextLevel ++ suffix)) := by
    simpa [seed, nextPayload, generated, hpred, hnext,
      archiveActivePositiveIteratorNext, archiveFrame, archiveActive,
      applyLOArguments, List.append_assoc] using hdispatch
  exact loSteps_trans hcycle' hdispatch'

/-- A payload counter at one takes its decrement to zero, then follows the
stored two-frame zero branch and re-enters the active archive grammar at the
target level encoded in its seed. The decrement records, generated branch
record, complete two-frame history, and caller suffix are retained. -/
theorem archiveActive_positive_payload_one_zero_branch_reentry_lo
    (m nextLevel : Nat) (suffix : List Tpl) :
    let seed := archiveFrame (nextLevel + 1)
    let payload := archivePayload 1 (m + 1) seed
    let nextPayload := app (tower (m + 2)) seed
    let generated := app (app (tower m) seed) nextPayload
    LOSteps
      (applyLOArguments (archiveActive (m + 1) payload) suffix)
      (applyLOArguments (archiveActive (nextLevel + 1) nextPayload)
        (generated :: archiveTwoFrameCycleHistory m (m + 1) nextLevel ++
          archivePositivePayloadHistory m 0 seed ++ suffix)) := by
  dsimp only
  let seed := archiveFrame (nextLevel + 1)
  let payload := archivePayload 1 (m + 1) seed
  let nextPayload := app (tower (m + 2)) seed
  let generated := app (app (tower m) seed) nextPayload
  have hdecrement := archiveActive_positive_payload_decrement_lo m 0 seed suffix
  have hzero := archiveActive_positive_zero_two_frame_positive_reentry_lo
    m (m + 1) nextLevel (by omega)
    (archivePositivePayloadHistory m 0 seed ++ suffix)
  simpa [seed, payload, nextPayload, generated, archivePayload,
    archivePositivePayloadHistory, applyLOArguments, List.append_assoc] using
      loSteps_trans hdecrement hzero

#print axioms archiveActive_positive_payload_one_zero_branch_reentry_lo

/-- Legal positive tower-stack phase reached by the payload counter's zero
branch. -/
structure ArchivePositiveStackMode where
  target : Nat
  levels : List Nat
  positive : ∀ level, level ∈ levels → 0 < level

/-- A mixed control state with a countdown phase and a positive-stack phase.
The countdown constructor stores one less than its positive payload count. -/
inductive ArchiveMixedControlState where
  | payloadCounter (outerLevel countMinusOne target : Nat)
  | stackGrowth (stack : ArchivePositiveStackMode)

/-- Concrete active B06 term represented by a mixed control state. -/
def archiveMixedControlTerm : ArchiveMixedControlState → Tpl
  | .payloadCounter outerLevel countMinusOne target =>
      archiveActive (outerLevel + 1)
        (archivePayload (countMinusOne + 1) (outerLevel + 1)
          (archiveFrame (target + 1)))
  | .stackGrowth stack =>
      archiveActive (stack.target + 1)
        (archiveTowerStack stack.levels (archiveFrame (stack.target + 1)))

theorem tower_spineArgs_length (n : Nat) :
    (spineArgs (tower n)).length = 2 := by
  cases n with
  | zero => simp [tower, A, B, spineArgs]
  | succ n => simp [tower, B, spineArgs]

theorem archiveTowerStack_frame_spineArgs_length (levels : List Nat) (n : Nat) :
    (spineArgs (archiveTowerStack levels (archiveFrame n))).length = 2 ∨
      (spineArgs (archiveTowerStack levels (archiveFrame n))).length = 3 := by
  cases levels with
  | nil => left; simp [archiveTowerStack, archiveFrame, spineArgs]
  | cons level rest =>
      right
      simp [archiveTowerStack, spineArgs, tower_spineArgs_length]

theorem archivePayload_spineArgs_length (k frameLevel : Nat) (seed : Tpl) :
    (spineArgs (archivePayload k frameLevel seed)).length = 4 := by
  simp [archivePayload, spineArgs, tower_spineArgs_length]

theorem bIter_positive_spineArgs_length (k : Nat) (base : Tpl) :
    (spineArgs (bIter (k + 1) base)).length = 2 := by
  simp [bIter, B, spineArgs]

/-- The indexed active B-power family is syntactically disjoint from every
zero-index `archivePayload` counter state. Their payload spine arities are
two and four respectively, regardless of the counter, frame label, or seed.
Thus the proved B-power increment orbit has no return to this payload-counter
encoding at its indexed macro boundaries. -/
theorem archiveZeroBPower_ne_archivePayload
    (depth k frameLevel : Nat) (seed : Tpl) :
    archiveActive 0 (bIter (depth + 1) (archiveFrame frameLevel)) ≠
      archiveActive 0 (archivePayload k frameLevel seed) := by
  intro h
  obtain ⟨_, hpayload⟩ := archiveActive_injective h
  have harity := congrArg (fun payload => (spineArgs payload).length) hpayload
  rw [bIter_positive_spineArgs_length, archivePayload_spineArgs_length] at harity
  omega

#print axioms bIter_positive_spineArgs_length
#print axioms archiveZeroBPower_ne_archivePayload

/-- The two endpoint modes have disjoint payload syntax: a positive stack
over an archived frame has two or three spine arguments, while every
`archivePayload` has four. Thus the proved stack macro does not directly
reset to a payload-counter endpoint. -/
theorem archiveMixedControl_stack_ne_payloadCounter
    (stack : ArchivePositiveStackMode) (outerLevel countMinusOne target : Nat) :
    archiveMixedControlTerm (.stackGrowth stack) ≠
      archiveMixedControlTerm (.payloadCounter outerLevel countMinusOne target) := by
  intro h
  have h' :
      archiveActive (stack.target + 1)
          (archiveTowerStack stack.levels (archiveFrame (stack.target + 1))) =
        archiveActive (outerLevel + 1)
          (archivePayload (countMinusOne + 1) (outerLevel + 1)
            (archiveFrame (target + 1))) := by
    simpa [archiveMixedControlTerm] using h
  obtain ⟨_, hpayload⟩ := archiveActive_injective h'
  have hstack := archiveTowerStack_frame_spineArgs_length stack.levels
    (stack.target + 1)
  have hcounter := archivePayload_spineArgs_length (countMinusOne + 1)
    (outerLevel + 1) (archiveFrame (target + 1))
  have hlength := congrArg (fun payload => (spineArgs payload).length) hpayload
  rcases hstack with htwo | hthree
  · rw [htwo, hcounter] at hlength
    omega
  · rw [hthree, hcounter] at hlength
    omega

/-- Every mixed-mode endpoint has a positive active index, so it is
syntactically disjoint from the zero-index B-power increment family. -/
theorem archiveMixedControl_ne_BPower (state : ArchiveMixedControlState)
    (depth : Nat) :
    archiveMixedControlTerm state ≠
      archiveActive 0 (bIter (depth + 1) (archiveFrame 0)) := by
  intro h
  cases state with
  | payloadCounter outerLevel countMinusOne target =>
      have h' :
          archiveActive (outerLevel + 1)
              (archivePayload (countMinusOne + 1) (outerLevel + 1)
                (archiveFrame (target + 1))) =
            archiveActive 0 (bIter (depth + 1) (archiveFrame 0)) := by
        simpa [archiveMixedControlTerm] using h
      have ⟨hindex, _⟩ := archiveActive_injective h'
      omega
  | stackGrowth stack =>
      have h' :
          archiveActive (stack.target + 1)
              (archiveTowerStack stack.levels
                (archiveFrame (stack.target + 1))) =
            archiveActive 0 (bIter (depth + 1) (archiveFrame 0)) := by
        simpa [archiveMixedControlTerm] using h
      have ⟨hindex, _⟩ := archiveActive_injective h'
      omega

#print axioms archiveMixedControl_stack_ne_payloadCounter
#print axioms archiveMixedControl_ne_BPower

/-- Every state in the mixed counter/stack grammar has a selected-path macro
to another state in the grammar. Positive payload counts decrement. Count one
switches to the target-labelled stack phase, which grows by one positive
tower wrapper on each later macro. All macro-generated arguments precede the
arbitrary caller suffix. -/
theorem archiveMixedControlState_next (state : ArchiveMixedControlState)
    (suffix : List Tpl) :
    ∃ next block,
      LOSteps
        (applyLOArguments (archiveMixedControlTerm state) suffix)
        (applyLOArguments (archiveMixedControlTerm next) (block ++ suffix)) := by
  cases state with
  | payloadCounter outerLevel countMinusOne target =>
      cases countMinusOne with
      | zero =>
          let seed := archiveFrame (target + 1)
          let levels := [outerLevel + 2]
          let stack : ArchivePositiveStackMode :=
            ⟨target, levels, by
              intro level hmem
              simp only [levels, List.mem_singleton] at hmem
              subst level
              omega⟩
          let block :=
            (app (app (tower outerLevel) seed)
              (app (tower (outerLevel + 2)) seed)) ::
              archiveTwoFrameCycleHistory outerLevel (outerLevel + 1) target ++
                archivePositivePayloadHistory outerLevel 0 seed
          refine ⟨.stackGrowth stack, block, ?_⟩
          simpa [archiveMixedControlTerm, archiveActive, archiveTowerStack,
            archivePayload, archiveFrame, seed, levels, stack, block,
            applyLOArguments, List.append_assoc] using
              archiveActive_positive_payload_one_zero_branch_reentry_lo
                outerLevel target suffix
      | succ k =>
          let seed := archiveFrame (target + 1)
          let block := archivePositivePayloadHistory outerLevel (k + 1) seed
          refine ⟨.payloadCounter outerLevel k target, block, ?_⟩
          simpa [archiveMixedControlTerm, archiveActive, archivePayload,
            archiveFrame, seed, block, applyLOArguments] using
              archiveActive_positive_payload_decrement_lo outerLevel
                (k + 1) seed suffix
  | stackGrowth stack =>
      let target := stack.target
      let frame := archiveFrame (target + 1)
      let payload := archiveTowerStack stack.levels frame
      let nextPayload := app (tower (target + 2)) payload
      let generated := app (app (tower target) payload) nextPayload
      let nextLevels := (target + 2) :: stack.levels
      let nextStack : ArchivePositiveStackMode :=
        ⟨target, nextLevels, by
          intro level hmem
          simp only [nextLevels, List.mem_cons] at hmem
          rcases hmem with hhead | htail
          · subst level
            omega
          · exact stack.positive level htail⟩
      let block := archiveTowerStackHistory stack.levels frame nextPayload ++
        [generated]
      refine ⟨.stackGrowth nextStack, block, ?_⟩
      simpa [archiveMixedControlTerm, archiveActive, archiveTowerStack,
        archiveFrame, target, frame, payload, nextPayload, generated,
        nextLevels, nextStack, block, applyLOArguments, List.append_assoc] using
          archiveActive_positive_tower_stack_reentry_lo (target + 1)
            (by omega) stack.levels stack.positive suffix

#print axioms archiveMixedControlState_next

/-- Once the mixed grammar enters stack growth, any finite number of later
macro rounds keeps it in stack mode, preserves the stored target, prepends
one `target + 2` tower level per round, and remains syntactically distinct
from every payload-counter state. This is a precise no-return result for
this macro grammar, not for arbitrary configurations or encodings. -/
theorem archiveMixedControl_stackGrowth_iterated_no_counter
    (stack : ArchivePositiveStackMode) (rounds : Nat) (suffix : List Tpl)
    (outerLevel countMinusOne target : Nat) :
    ∃ history,
      let finalLevels := archiveTowerStackIterLevels (stack.target + 1)
        stack.levels rounds
      let finalStack : ArchivePositiveStackMode :=
        ⟨stack.target, finalLevels, by
          intro level hmem
          have hpositive : ∀ count level,
              level ∈ archiveTowerStackIterLevels (stack.target + 1)
                stack.levels count → 0 < level := by
            intro count
            induction count with
            | zero =>
                intro level hmem
                exact stack.positive level hmem
            | succ count ih =>
                intro level hmem
                simp only [archiveTowerStackIterLevels, List.mem_cons] at hmem
                rcases hmem with heq | htail
                · omega
                · exact ih level htail
          exact hpositive rounds level hmem⟩
      LOSteps
        (applyLOArguments (archiveMixedControlTerm (.stackGrowth stack)) suffix)
        (applyLOArguments (archiveMixedControlTerm (.stackGrowth finalStack))
          (history ++ suffix)) ∧
      archiveMixedControlTerm (.stackGrowth finalStack) ≠
        archiveMixedControlTerm
          (.payloadCounter outerLevel countMinusOne target) := by
  let finalLevels := archiveTowerStackIterLevels (stack.target + 1)
    stack.levels rounds
  have hpositive : ∀ count level,
      level ∈ archiveTowerStackIterLevels (stack.target + 1)
        stack.levels count → 0 < level := by
    intro count
    induction count with
    | zero =>
        intro level hmem
        exact stack.positive level hmem
    | succ count ih =>
        intro level hmem
        simp only [archiveTowerStackIterLevels, List.mem_cons] at hmem
        rcases hmem with heq | htail
        · omega
        · exact ih level htail
  let finalStack : ArchivePositiveStackMode :=
    ⟨stack.target, finalLevels, hpositive rounds⟩
  let history := archiveTowerStackRunHistory (stack.target + 1)
    (archiveFrame (stack.target + 1)) stack.levels rounds
  have hrun := archiveActive_positive_tower_stack_iterated_lo
    (stack.target + 1) (by omega) stack.levels stack.positive rounds suffix
  refine ⟨history, ?_, ?_⟩
  · simpa [archiveMixedControlTerm, finalStack, finalLevels, history,
      archiveTowerStack, archiveFrame, applyLOArguments] using hrun
  · exact archiveMixedControl_stack_ne_payloadCounter finalStack
      outerLevel countMinusOne target

#print axioms archiveMixedControl_stackGrowth_iterated_no_counter

/-- At counter value one, changing the target encoded in the archive frame
changes the zero-branch destination. Both target-labelled paths are realized
under the same caller suffix, and their resulting active configurations are
distinct. This is a parameterized branch primitive, not a return to the
payload-counter phase. -/
theorem archiveMixedControl_zero_branch_distinct_targets
    (outerLevel targetA targetB : Nat) (suffix : List Tpl)
    (htarget : targetA ≠ targetB) :
    ∃ blockA blockB,
      LOSteps
        (applyLOArguments
          (archiveMixedControlTerm
            (.payloadCounter outerLevel 0 targetA)) suffix)
        (applyLOArguments
          (archiveMixedControlTerm
            (.stackGrowth
              ⟨targetA, [outerLevel + 2], by
                intro level hmem
                simp only [List.mem_singleton] at hmem
                subst level
                omega⟩)) (blockA ++ suffix)) ∧
      LOSteps
        (applyLOArguments
          (archiveMixedControlTerm
            (.payloadCounter outerLevel 0 targetB)) suffix)
        (applyLOArguments
          (archiveMixedControlTerm
            (.stackGrowth
              ⟨targetB, [outerLevel + 2], by
                intro level hmem
                simp only [List.mem_singleton] at hmem
                subst level
                omega⟩)) (blockB ++ suffix)) ∧
      archiveMixedControlTerm
          (.stackGrowth
            ⟨targetA, [outerLevel + 2], by
              intro level hmem
              simp only [List.mem_singleton] at hmem
              subst level
              omega⟩) ≠
        archiveMixedControlTerm
          (.stackGrowth
            ⟨targetB, [outerLevel + 2], by
              intro level hmem
              simp only [List.mem_singleton] at hmem
              subst level
              omega⟩) := by
  let seedA := archiveFrame (targetA + 1)
  let seedB := archiveFrame (targetB + 1)
  let nextPayloadA := app (tower (outerLevel + 2)) seedA
  let nextPayloadB := app (tower (outerLevel + 2)) seedB
  let generatedA := app (app (tower outerLevel) seedA) nextPayloadA
  let generatedB := app (app (tower outerLevel) seedB) nextPayloadB
  let blockA := generatedA ::
    archiveTwoFrameCycleHistory outerLevel (outerLevel + 1) targetA ++
      archivePositivePayloadHistory outerLevel 0 seedA
  let blockB := generatedB ::
    archiveTwoFrameCycleHistory outerLevel (outerLevel + 1) targetB ++
      archivePositivePayloadHistory outerLevel 0 seedB
  have hpathA := archiveActive_positive_payload_one_zero_branch_reentry_lo
    outerLevel targetA suffix
  have hpathB := archiveActive_positive_payload_one_zero_branch_reentry_lo
    outerLevel targetB suffix
  refine ⟨blockA, blockB, ?_, ?_, ?_⟩
  · simpa [archiveMixedControlTerm, archiveActive, archiveTowerStack,
      archiveFrame, seedA, nextPayloadA, generatedA, blockA,
      applyLOArguments, List.append_assoc] using hpathA
  · simpa [archiveMixedControlTerm, archiveActive, archiveTowerStack,
      archiveFrame, seedB, nextPayloadB, generatedB, blockB,
      applyLOArguments, List.append_assoc] using hpathB
  · intro heq
    have hactive :
        archiveActive (targetA + 1)
            (archiveTowerStack [outerLevel + 2]
              (archiveFrame (targetA + 1))) =
          archiveActive (targetB + 1)
            (archiveTowerStack [outerLevel + 2]
              (archiveFrame (targetB + 1))) := by
      simpa [archiveMixedControlTerm] using heq
    obtain ⟨hindex, _⟩ := archiveActive_injective hactive
    omega

#print axioms archiveMixedControl_zero_branch_distinct_targets

/-- The encoded counter is a one-way phase selector: the count-one boundary
branches to the stored target's stack, while every larger count decrements
and remains in counter mode. Both outcomes retain an arbitrary caller suffix.
This classifies the macro destinations for the zero/nonzero condition; it does
not claim a return edge from stack growth. -/
theorem archiveMixedControl_counter_selects_phase
    (outerLevel countMinusOne target : Nat) (suffix : List Tpl) :
    (countMinusOne = 0 ∧
      ∃ block,
        LOSteps
          (applyLOArguments
            (archiveMixedControlTerm
              (.payloadCounter outerLevel countMinusOne target)) suffix)
          (applyLOArguments
            (archiveMixedControlTerm
              (.stackGrowth
                ⟨target, [outerLevel + 2], by
                  intro level hmem
                  simp only [List.mem_singleton] at hmem
                  subst level
                  omega⟩)) (block ++ suffix))) ∨
    (0 < countMinusOne ∧
      ∃ block,
        LOSteps
          (applyLOArguments
            (archiveMixedControlTerm
              (.payloadCounter outerLevel countMinusOne target)) suffix)
          (applyLOArguments
            (archiveMixedControlTerm
              (.payloadCounter outerLevel (countMinusOne - 1) target))
            (block ++ suffix))) := by
  cases countMinusOne with
  | zero =>
      left
      constructor
      · rfl
      · let seed := archiveFrame (target + 1)
        let nextPayload := app (tower (outerLevel + 2)) seed
        let generated := app (app (tower outerLevel) seed) nextPayload
        let block := generated ::
          archiveTwoFrameCycleHistory outerLevel (outerLevel + 1) target ++
            archivePositivePayloadHistory outerLevel 0 seed
        refine ⟨block, ?_⟩
        simpa [archiveMixedControlTerm, archiveActive, archiveTowerStack,
          archivePayload, archiveFrame, seed, nextPayload, generated, block,
          applyLOArguments, List.append_assoc] using
            archiveActive_positive_payload_one_zero_branch_reentry_lo
              outerLevel target suffix
  | succ countMinusOne =>
      right
      constructor
      · omega
      · let seed := archiveFrame (target + 1)
        let block := archivePositivePayloadHistory outerLevel
          (countMinusOne + 1) seed
        refine ⟨block, ?_⟩
        simpa [archiveMixedControlTerm, archiveActive, archivePayload,
          archiveFrame, seed, block, applyLOArguments] using
            archiveActive_positive_payload_decrement_lo outerLevel
              (countMinusOne + 1) seed suffix

#print axioms archiveMixedControl_counter_selects_phase

/-- Any finite number of mixed counter/stack macro transitions can be
composed as one strict-LO path, with all generated blocks retained in reverse
chronological prefix order and the original caller suffix preserved. -/
theorem archiveMixedControlState_finite_run (steps : Nat)
    (state : ArchiveMixedControlState) (suffix : List Tpl) :
    ∃ finalState history,
      LOSteps
        (applyLOArguments (archiveMixedControlTerm state) suffix)
        (applyLOArguments (archiveMixedControlTerm finalState)
          (history ++ suffix)) := by
  induction steps generalizing state suffix with
  | zero =>
      exact ⟨state, [], LOSteps.refl _⟩
  | succ steps ih =>
      obtain ⟨middle, oldHistory, hprefix⟩ := ih state suffix
      obtain ⟨finalState, newHistory, hstep⟩ :=
        archiveMixedControlState_next middle (oldHistory ++ suffix)
      refine ⟨finalState, newHistory ++ oldHistory, ?_⟩
      simpa [List.append_assoc] using loSteps_trans hprefix hstep

#print axioms archiveMixedControlState_finite_run

/-- The zero-level second frame also returns to the prior frame, but its
zero iterator retains an additional tail and event. The composed path takes
seventeen selected LO contractions. -/
theorem archiveActive_positive_zero_two_frame_zero_cycle_lo
    (m frameLevel : Nat) (suffix : List Tpl) :
    let seed := archiveFrame 0
    let payload := archivePayload 0 frameLevel seed
    let outerSeed := app (tower (m + 2)) payload
    let outerPredecessor := app (app (tower m) payload) outerSeed
    let step := app s (archiveFrame frameLevel)
    let tail := towerZeroIteratorTail step seed
    let pending := app (app step seed) tail
    let copiedTail := app (app B step) seed
    let returnSeed := app (tower 1) tail
    let returnTail := towerZeroIteratorTail tail returnSeed
    let returnEvent := app (app tail returnSeed) returnTail
    let returnPredecessor := app (app (tower 0) tail) returnTail
    LOSteps
      (applyLOArguments (archiveActive (m + 1) payload) suffix)
      (applyLOArguments
        (archiveActive frameLevel seed)
        (copiedTail :: returnTail :: returnPredecessor :: returnEvent ::
          pending :: outerSeed :: outerPredecessor :: suffix)) := by
  dsimp only
  let seed := archiveFrame 0
  let payload := archivePayload 0 frameLevel seed
  let outerSeed := app (tower (m + 2)) payload
  let outerPredecessor := app (app (tower m) payload) outerSeed
  let step := app s (archiveFrame frameLevel)
  let tail := towerZeroIteratorTail step seed
  let pending := app (app step seed) tail
  let copiedTail := app (app B step) seed
  let returnSeed := app (tower 1) tail
  let returnTail := towerZeroIteratorTail tail returnSeed
  let returnEvent := app (app tail returnSeed) returnTail
  let returnPredecessor := app (app (tower 0) tail) returnTail
  have hhandoff := archiveActive_positive_zero_frame_handoff_lo
    m frameLevel 0 suffix
  have hrelay := archiveActive_zero_handoff_tail_relay_lo frameLevel
    (pending :: outerSeed :: outerPredecessor :: suffix)
  have hhandoff' :
      LOSteps
        (applyLOArguments (archiveActive (m + 1) payload) suffix)
        (applyLOArguments (archiveActive 0 tail)
          (pending :: outerSeed :: outerPredecessor :: suffix)) := by
    simpa [seed, payload, outerSeed, outerPredecessor, step, tail, pending] using
      hhandoff
  have hrelay' :
      LOSteps
        (applyLOArguments (archiveActive 0 tail)
          (pending :: outerSeed :: outerPredecessor :: suffix))
        (applyLOArguments (archiveActive frameLevel seed)
          (copiedTail :: returnTail :: returnPredecessor :: returnEvent ::
            pending :: outerSeed :: outerPredecessor :: suffix)) := by
    simpa [seed, step, tail, towerZeroIteratorTail, copiedTail, returnSeed,
      returnTail, returnEvent, returnPredecessor] using hrelay
  exact loSteps_trans hhandoff' hrelay'

/-- The zero-index payload endpoint has a fixed seven-contraction prefix:
five contractions unfold the zero iterator, then two unfold its positive
tower pair. The selected event is retained ahead of the caller suffix. -/
theorem archiveActive_zero_payload_stage7_lo_exact
    (seed : Tpl) (suffix : List Tpl) :
    let payload := archivePayload 0 0 seed
    let outerSeed := app (tower 1) payload
    let tail := towerZeroIteratorTail payload outerSeed
    let selected := app (app payload outerSeed) tail
    LOStepsExact 7
      (applyLOArguments (archiveActive 0 payload) suffix)
      (applyLOArguments
        (app (app payload tail) (app (app (tower 0) payload) tail))
        (selected :: suffix)) := by
  dsimp only
  let payload := archivePayload 0 0 seed
  let outerSeed := app (tower 1) payload
  let tail := towerZeroIteratorTail payload outerSeed
  let selected := app (app payload outerSeed) tail
  have hzero := tower_zero_iterator_suffix_lo_exact payload outerSeed suffix
  have hpositive := archiveTower_positive_iterator_suffix_lo_exact 0 payload
    tail (selected :: suffix)
  have hzero' :
      LOStepsExact 5
        (applyLOArguments (archiveActive 0 payload) suffix)
        (applyLOArguments (app (app outerSeed tail) selected) suffix) := by
    simpa [archiveActive, applyLOArguments] using hzero
  have hpositive' :
      LOStepsExact 2
        (applyLOArguments (app (app outerSeed tail) selected) suffix)
        (applyLOArguments
          (app (app payload tail) (app (app (tower 0) payload) tail))
          (selected :: suffix)) := by
    simpa [outerSeed, selected, applyLOArguments, applyLOArguments_append,
      List.cons_append, List.append_assoc] using hpositive
  simpa using loStepsExact_trans hzero' hpositive'

/-- The same seven-contraction zero-iterator prefix for any active payload,
not only archivePayload terms. -/
theorem archiveActive_zero_stage7_lo_exact
    (payload : Tpl) (suffix : List Tpl) :
    let outerSeed := app (tower 1) payload
    let tail := towerZeroIteratorTail payload outerSeed
    let selected := app (app payload outerSeed) tail
    LOStepsExact 7
      (applyLOArguments (archiveActive 0 payload) suffix)
      (applyLOArguments
        (app (app payload tail) (app (app (tower 0) payload) tail))
        (selected :: suffix)) := by
  dsimp only
  let outerSeed := app (tower 1) payload
  let tail := towerZeroIteratorTail payload outerSeed
  let selected := app (app payload outerSeed) tail
  have hzero := tower_zero_iterator_suffix_lo_exact payload outerSeed suffix
  have hpositive := archiveTower_positive_iterator_suffix_lo_exact 0 payload
    tail (selected :: suffix)
  have hzero' :
      LOStepsExact 5
        (applyLOArguments (archiveActive 0 payload) suffix)
        (applyLOArguments (app (app outerSeed tail) selected) suffix) := by
    simpa [archiveActive, applyLOArguments] using hzero
  have hpositive' :
      LOStepsExact 2
        (applyLOArguments (app (app outerSeed tail) selected) suffix)
        (applyLOArguments
          (app (app payload tail) (app (app (tower 0) payload) tail))
          (selected :: suffix)) := by
    simpa [outerSeed, selected, applyLOArguments, applyLOArguments_append,
      List.cons_append, List.append_assoc] using hpositive
  simpa using loStepsExact_trans hzero' hpositive'

#print axioms archiveActive_zero_stage7_lo_exact

/-- Exact 13-contraction corridor from the archivePayload zero-prefix stage
to the frame-headed relay source. It is the five-step iterator unfold inside
the payload, one frame activation, and the generic seven-step active prefix
on the resulting zero tail. All intermediate data and caller arguments are
retained in order. -/
theorem archiveActive_zero_payload_stage7_to_stage20_lo_exact
    (suffix : List Tpl) :
    let frame := archiveFrame 0
    let payload := archivePayload 0 0 frame
    let outerSeed := app (tower 1) payload
    let outerTail := towerZeroIteratorTail payload outerSeed
    let selected := app (app payload outerSeed) outerTail
    let outerPredecessor := app (app (tower 0) payload) outerTail
    let innerStep := app s frame
    let innerTail := towerZeroIteratorTail innerStep frame
    let innerEvent := app (app innerStep frame) innerTail
    let relayValue := app B innerStep
    let innerOuterSeed := app (tower 1) innerTail
    let relayTail := towerZeroIteratorTail innerTail innerOuterSeed
    let relaySelected := app (app innerTail innerOuterSeed) relayTail
    let relayPredecessor := app (app (tower 0) innerTail) relayTail
    LOStepsExact 13
      (applyLOArguments
        (app (app payload outerTail) outerPredecessor)
        (selected :: suffix))
      (applyLOArguments
        (app (app (app s frame) relayValue) frame)
        (relayTail :: relayPredecessor :: relaySelected :: innerEvent ::
          outerTail :: outerPredecessor :: selected :: suffix)) := by
  dsimp only
  let frame := archiveFrame 0
  let payload := archivePayload 0 0 frame
  let outerSeed := app (tower 1) payload
  let outerTail := towerZeroIteratorTail payload outerSeed
  let selected := app (app payload outerSeed) outerTail
  let outerPredecessor := app (app (tower 0) payload) outerTail
  let innerStep := app s frame
  let innerTail := towerZeroIteratorTail innerStep frame
  let innerEvent := app (app innerStep frame) innerTail
  let relayValue := app B innerStep
  let innerOuterSeed := app (tower 1) innerTail
  let relayTail := towerZeroIteratorTail innerTail innerOuterSeed
  let relaySelected := app (app innerTail innerOuterSeed) relayTail
  let relayPredecessor := app (app (tower 0) innerTail) relayTail
  let innerSuffix := [outerTail, outerPredecessor, selected] ++ suffix
  let relaySuffix := [relayTail, relayPredecessor, relaySelected,
    innerEvent, outerTail, outerPredecessor, selected] ++ suffix
  have hzero := tower_zero_iterator_suffix_lo_exact innerStep frame innerSuffix
  have hframe := archiveFrame_activate_suffix_lo_exact 0 innerTail innerEvent
    (outerTail :: outerPredecessor :: selected :: suffix)
  have hstage := archiveActive_zero_stage7_lo_exact innerTail
    (innerEvent :: outerTail :: outerPredecessor :: selected :: suffix)
  have hzero' :
      LOStepsExact 5
        (applyLOArguments
          (app (app payload outerTail) outerPredecessor)
          (selected :: suffix))
        (applyLOArguments (app (app frame innerTail) innerEvent)
          (outerTail :: outerPredecessor :: selected :: suffix)) := by
    simpa [payload, frame, innerStep, innerTail, innerEvent, innerSuffix,
      archivePayload, applyLOArguments, applyLOArguments_append,
      List.cons_append, List.append_assoc] using hzero
  have hframe' :
      LOStepsExact 1
        (applyLOArguments (app (app frame innerTail) innerEvent)
          (outerTail :: outerPredecessor :: selected :: suffix))
        (applyLOArguments (archiveActive 0 innerTail)
          (innerEvent :: outerTail :: outerPredecessor :: selected :: suffix)) := by
    simpa [frame, archiveFrame, archiveActive, applyLOArguments,
      applyLOArguments_append, List.cons_append, List.append_assoc] using hframe
  have hstage' :
      LOStepsExact 7
        (applyLOArguments (archiveActive 0 innerTail)
          (innerEvent :: outerTail :: outerPredecessor :: selected :: suffix))
        (applyLOArguments
          (app (app innerTail relayTail) relayPredecessor)
          (relaySelected :: innerEvent :: outerTail :: outerPredecessor ::
            selected :: suffix)) := by
    simpa [innerOuterSeed, relayTail, relaySelected, relayPredecessor,
      archiveActive, applyLOArguments, applyLOArguments_append,
      List.cons_append, List.append_assoc] using hstage
  simpa [frame, payload, outerSeed, outerTail, selected, outerPredecessor,
    innerStep, innerTail, innerEvent, relayValue, innerOuterSeed, relayTail,
    relayPredecessor, relaySelected, relaySuffix, archivePayload, archiveFrame,
    archiveActive, towerZeroIteratorTail, tower, A, B, applyLOArguments,
    applyLOArguments_append, List.cons_append, List.append_assoc] using
      loStepsExact_trans hzero' (loStepsExact_trans hframe' hstage')

#print axioms archiveActive_zero_payload_stage7_to_stage20_lo_exact

/-- Complete exact reset path from the zero-index archivePayload state to the
first B-power state. The seven-step iterator prefix, 13-step payload corridor,
and 18-step frame relay/cycle compose to 38 LO contractions with all history
and an arbitrary caller suffix retained. -/
theorem archiveActive_zero_payload_to_BPower_one_lo_exact
    (suffix : List Tpl) :
    let frame := archiveFrame 0
    let payload := archivePayload 0 0 frame
    let outerSeed := app (tower 1) payload
    let outerTail := towerZeroIteratorTail payload outerSeed
    let selected := app (app payload outerSeed) outerTail
    let outerPredecessor := app (app (tower 0) payload) outerTail
    let innerStep := app s frame
    let innerTail := towerZeroIteratorTail innerStep frame
    let innerEvent := app (app innerStep frame) innerTail
    let relayValue := app B innerStep
    let innerOuterSeed := app (tower 1) innerTail
    let relayTail := towerZeroIteratorTail innerTail innerOuterSeed
    let relaySelected := app (app innerTail innerOuterSeed) relayTail
    let relayPredecessor := app (app (tower 0) innerTail) relayTail
    let firstSeed := app (tower 1) frame
    let firstTail := towerZeroIteratorTail frame firstSeed
    let firstEvent := app (app frame firstSeed) firstTail
    let firstGenerated := app (app (tower 0) frame) firstTail
    let secondTail := towerZeroIteratorTail firstTail (app (tower 1) firstTail)
    let secondEvent := app (app firstTail (app (tower 1) firstTail)) secondTail
    let secondGenerated := app (app (tower 0) firstTail) secondTail
    LOStepsExact 38
      (applyLOArguments (archiveActive 0 payload) suffix)
      (applyLOArguments (archiveActive 0 (app B frame))
        (firstSeed :: secondTail :: secondGenerated :: secondEvent ::
          firstGenerated :: firstEvent :: app relayValue frame :: relayTail ::
          relayPredecessor :: relaySelected :: innerEvent :: outerTail ::
          outerPredecessor :: selected :: suffix)) := by
  dsimp only
  let frame := archiveFrame 0
  let payload := archivePayload 0 0 frame
  let outerSeed := app (tower 1) payload
  let outerTail := towerZeroIteratorTail payload outerSeed
  let selected := app (app payload outerSeed) outerTail
  let outerPredecessor := app (app (tower 0) payload) outerTail
  let innerStep := app s frame
  let innerTail := towerZeroIteratorTail innerStep frame
  let innerEvent := app (app innerStep frame) innerTail
  let relayValue := app B innerStep
  let innerOuterSeed := app (tower 1) innerTail
  let relayTail := towerZeroIteratorTail innerTail innerOuterSeed
  let relaySelected := app (app innerTail innerOuterSeed) relayTail
  let relayPredecessor := app (app (tower 0) innerTail) relayTail
  let firstSeed := app (tower 1) frame
  let firstTail := towerZeroIteratorTail frame firstSeed
  let firstEvent := app (app frame firstSeed) firstTail
  let firstGenerated := app (app (tower 0) frame) firstTail
  let secondSeed := app (tower 1) firstTail
  let secondTail := towerZeroIteratorTail firstTail secondSeed
  let secondEvent := app (app firstTail secondSeed) secondTail
  let secondGenerated := app (app (tower 0) firstTail) secondTail
  let relaySuffix := [relayTail, relayPredecessor, relaySelected, innerEvent,
    outerTail, outerPredecessor, selected] ++ suffix
  have hstage7 := archiveActive_zero_payload_stage7_lo_exact frame suffix
  have hcorridor := archiveActive_zero_payload_stage7_to_stage20_lo_exact
    suffix
  have hrelay := archiveFrame_s_continuation_to_BPower_one_lo_exact
    relayValue relaySuffix
  have hcorridor' :
      LOStepsExact 13
        (applyLOArguments
          (app (app payload outerTail) outerPredecessor)
          (selected :: suffix))
        (applyLOArguments
          (app (app (app s frame) relayValue) frame) relaySuffix) := by
    simpa [frame, payload, outerSeed, outerTail, selected, outerPredecessor,
      innerStep, innerTail, innerEvent, relayValue, innerOuterSeed, relayTail,
      relaySelected, relayPredecessor, relaySuffix, archivePayload,
      archiveFrame, archiveActive, towerZeroIteratorTail, tower, A, B,
      applyLOArguments, applyLOArguments_append, List.cons_append,
      List.append_assoc] using hcorridor
  have hrelay' :
      LOStepsExact 18
        (applyLOArguments
          (app (app (app s frame) relayValue) frame) relaySuffix)
        (applyLOArguments (archiveActive 0 (app B frame))
          (firstSeed :: secondTail :: secondGenerated :: secondEvent ::
            firstGenerated :: firstEvent :: app relayValue frame ::
            relaySuffix)) := by
    simpa [frame, firstSeed, firstTail, firstEvent, firstGenerated,
      secondTail, secondEvent, secondGenerated, archiveActive,
      applyLOArguments, List.append_assoc] using hrelay
  exact loStepsExact_trans hstage7 (loStepsExact_trans hcorridor' hrelay')

#print axioms archiveActive_zero_payload_to_BPower_one_lo_exact

/-- The zero active-pair branch also decreases a positive payload counter.
Its iterator creates an additional retained argument, so this boundary
transition appends four data-bearing history entries. -/
theorem archiveActive_zero_payload_decrement_lo (k : Nat)
    (seed : Tpl) (suffix : List Tpl) :
    LOSteps
      (applyLOArguments (archiveActive 0 (archivePayload (k + 1) 0 seed))
        suffix)
      (applyLOArguments (archiveActive 0 (archivePayload k 0 seed))
        (archiveZeroPayloadHistory k seed ++ suffix)) := by
  let frame := archiveFrame 0
  let current := archivePayload (k + 1) 0 seed
  let predecessor := archivePayload k 0 seed
  let outerSeed := app (tower 1) current
  let tail := towerZeroIteratorTail current outerSeed
  let outerPredecessor := app (app (tower 0) current) tail
  let selected := app (app current outerSeed) tail
  let retained := [tail, outerPredecessor, selected] ++ suffix
  have hzero := tower_zero_iterator_suffix_lo current outerSeed suffix
  have hseed := archiveTower_positive_iterator_suffix_lo 0 current tail
    (selected :: suffix)
  have hdispatch :
      LOSteps
        (applyLOArguments current retained)
        (applyLOArguments
          (app (app frame predecessor) (app seed predecessor)) retained) := by
    simpa [archivePayload, frame, current, predecessor,
      applyLOArguments_append, List.cons_append,
      List.append_assoc, tower, B] using
      tower_positive_s_dispatch_suffix_lo k frame seed retained
  have hactivate := archiveFrame_activate_suffix_lo 0 predecessor
    (app seed predecessor) retained
  have hresult :
      LOSteps
        (applyLOArguments
          (app (app frame predecessor) (app seed predecessor)) retained)
        (applyLOArguments (archiveActive 0 predecessor)
          (app seed predecessor :: retained)) := by
    simpa [frame, applyLOArguments_append, applyLOArguments] using hactivate
  have hseed' :
      LOSteps
        (applyLOArguments (app (app outerSeed tail) selected) suffix)
        (applyLOArguments current
          (tail :: outerPredecessor :: selected :: suffix)) := by
    simpa [outerSeed, outerPredecessor, selected, archiveActive,
      applyLOArguments_append, applyLOArguments, tower, B] using hseed
  have hzero' :
      LOSteps
        (applyLOArguments (archiveActive 0 current) suffix)
        (applyLOArguments (app (app outerSeed tail) selected) suffix) := by
    simpa [archiveActive, outerSeed, tail, selected, applyLOArguments] using hzero
  simpa [archivePayload, archiveZeroPayloadHistory, frame, current,
    predecessor, outerSeed, tail, outerPredecessor, selected, retained,
    archiveActive, applyLOArguments, List.append_assoc] using
    loSteps_trans hzero' (loSteps_trans hseed' (loSteps_trans hdispatch hresult))

/-- Exact three-step form of the positive `S`-tower dispatch, with a caller
suffix preserved throughout. -/
theorem archiveTower_positive_s_dispatch_suffix_lo_exact (k : Nat)
    (x y : Tpl) (suffix : List Tpl) :
    LOStepsExact 3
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
        (app (app (tower (k + 1)) step) y)
        middle := by
    apply LOStep.left y
    · exact appended_term_not_root_redex (by simp [spineArgs, tower, B])
    · exact LOStep.root s (tower k) step
  have hargs :
      3 ≤ (spineArgs (app (app (tower (k + 1)) step) y)).length := by
    simp [tower, B, spineArgs]
  have hfirst' := loStep_lift_over_argument_suffix hfirst hargs suffix
  have hfirstExact := LOStepsExact.next hfirst' (LOStepsExact.refl _)
  have hsecond := s_continuation_push_suffix_lo_exact step
    (app (tower k) step) y suffix
  have hthird := s_continuation_push_suffix_lo_exact x y predecessor suffix
  simpa [step, predecessor, middle, applyLOArguments, tower, B,
    List.cons_append] using
      loStepsExact_trans hfirstExact
        (loStepsExact_trans hsecond hthird)

#print axioms archiveTower_positive_s_dispatch_suffix_lo_exact

/-- A positive tower stack above any archived level-k seed unrolls to the
next stack level in `2 * length + 6` exact contractions. Its nested iterator
records, final outer predecessor, and arbitrary caller suffix stay in order.
This lifts the observed eight-step base macro to arbitrary finite wrapper
stacks and counter levels. -/
theorem archiveActive_towerStack_archived_seed_counter_unroll_lo_exact
    (counterLevel : Nat) (levels : List Nat)
    (hpositive : ∀ level, level ∈ levels → 0 < level)
    (suffix : List Tpl) :
    let frame := archiveFrame 2
    let base := archiveSeed counterLevel frame
    let seed := archiveTowerStack levels base
    let outerSeed := app (tower 3) seed
    let outerPredecessor := app (app (tower 1) seed) outerSeed
    let predecessor := archivePayload counterLevel 2 outerSeed
    LOStepsExact (2 * levels.length + 6)
      (applyLOArguments (archiveActive 2 seed) suffix)
      (applyLOArguments (archiveActive 2 predecessor)
        (app outerSeed predecessor ::
          archiveTowerStackApplicationHistory levels base outerSeed ++
            outerPredecessor :: suffix)) := by
  dsimp only
  let frame := archiveFrame 2
  let base := archiveSeed counterLevel frame
  let seed := archiveTowerStack levels base
  let outerSeed := app (tower 3) seed
  let outerPredecessor := app (app (tower 1) seed) outerSeed
  let predecessor := archivePayload counterLevel 2 outerSeed
  let stackHistory := archiveTowerStackApplicationHistory levels base outerSeed
  have hOuter := archiveTower_positive_iterator_suffix_lo_exact 1 seed
    outerSeed suffix
  have hOuter' :
      LOStepsExact 2
        (applyLOArguments (archiveActive 2 seed) suffix)
        (applyLOArguments (app (app seed outerSeed) outerPredecessor) suffix) := by
    simpa [archiveActive, outerSeed, outerPredecessor, tower, B,
      applyLOArguments] using hOuter
  have hPeel := archiveTowerStack_application_suffix_lo_exact levels base
    outerSeed hpositive (outerPredecessor :: suffix)
  have hPeel' :
      LOStepsExact (2 * levels.length)
        (applyLOArguments (app (app seed outerSeed) outerPredecessor) suffix)
        (applyLOArguments (app base outerSeed)
          (stackHistory ++ outerPredecessor :: suffix)) := by
    simpa [seed, stackHistory, applyLOArguments_append,
      applyLOArguments, List.cons_append, List.append_assoc] using hPeel
  have hDispatch := archiveTower_positive_s_dispatch_suffix_lo_exact counterLevel
    frame outerSeed (stackHistory ++ outerPredecessor :: suffix)
  have hDispatch' :
      LOStepsExact 3
        (applyLOArguments (app base outerSeed)
          (stackHistory ++ outerPredecessor :: suffix))
        (applyLOArguments
          (app (app frame predecessor) (app outerSeed predecessor))
          (stackHistory ++ outerPredecessor :: suffix)) := by
    simpa [base, predecessor, archiveSeed, archivePayload, frame,
      archiveFrame, tower, B, applyLOArguments] using hDispatch
  have hActivate := archiveFrame_activate_suffix_lo_exact 2 predecessor
    (app outerSeed predecessor) (stackHistory ++ outerPredecessor :: suffix)
  have hActivate' :
      LOStepsExact 1
        (applyLOArguments
          (app (app frame predecessor) (app outerSeed predecessor))
          (stackHistory ++ outerPredecessor :: suffix))
        (applyLOArguments (archiveActive 2 predecessor)
          (app outerSeed predecessor :: stackHistory ++
            outerPredecessor :: suffix)) := by
    simpa [frame, archiveFrame, applyLOArguments_append,
      applyLOArguments, List.cons_append, List.append_assoc] using hActivate
  have htotal := loStepsExact_trans hOuter'
    (loStepsExact_trans hPeel' (loStepsExact_trans hDispatch' hActivate'))
  have hcount : 2 + (2 * levels.length + 3 + 1) = 2 * levels.length + 6 := by omega
  rw [hcount] at htotal
  simpa [frame, base, seed, outerSeed, outerPredecessor,
    predecessor, stackHistory, List.cons_append, List.append_assoc,
    Nat.reduceAdd] using htotal

#print axioms archiveActive_towerStack_archived_seed_counter_unroll_lo_exact

/-- Six exact contractions turn a positive active pair carrying an archived
level-k seed into its level-k counter encoding after the outer tower step.
The caller suffix is preserved for every archive level. -/
theorem archiveActive_archived_seed_counter_unroll_indexed_lo_exact
    (n k : Nat) (suffix : List Tpl) :
    let frame := archiveFrame (n + 1)
    let seed := archiveSeed k frame
    let outerSeed := app (tower (n + 2)) seed
    let outerPredecessor := app (app (tower n) seed) outerSeed
    let predecessor := archivePayload k (n + 1) outerSeed
    LOStepsExact 6
      (applyLOArguments (archiveActive (n + 1) seed) suffix)
      (applyLOArguments (archiveActive (n + 1) predecessor)
        (app outerSeed predecessor :: outerPredecessor :: suffix)) := by
  dsimp only
  let frame := archiveFrame (n + 1)
  let seed := archiveSeed k frame
  let outerSeed := app (tower (n + 2)) seed
  let outerPredecessor := app (app (tower n) seed) outerSeed
  let predecessor := archivePayload k (n + 1) outerSeed
  have hiterate := archiveTower_positive_iterator_suffix_lo_exact n seed
    outerSeed suffix
  have hdispatch := archiveTower_positive_s_dispatch_suffix_lo_exact k
    frame outerSeed (outerPredecessor :: suffix)
  have hdispatch' :
      LOStepsExact 3
        (applyLOArguments (app (app seed outerSeed) outerPredecessor) suffix)
        (applyLOArguments
          (app (app frame predecessor) (app outerSeed predecessor))
          (outerPredecessor :: suffix)) := by
    simpa [archiveSeed, archivePayload, frame, seed, outerSeed,
      outerPredecessor, predecessor,
      archiveFrame, tower, B, applyLOArguments, List.append_assoc] using hdispatch
  have hactivate := archiveFrame_activate_suffix_lo_exact (n + 1)
    predecessor (app outerSeed predecessor) (outerPredecessor :: suffix)
  have hactivate' :
      LOStepsExact 1
        (applyLOArguments
          (app (app frame predecessor) (app outerSeed predecessor))
          (outerPredecessor :: suffix))
        (applyLOArguments (archiveActive (n + 1) predecessor)
          (app outerSeed predecessor :: outerPredecessor :: suffix)) := by
    simpa [frame, archiveFrame, applyLOArguments_append,
      applyLOArguments, List.cons_append] using hactivate
  have hiterate' :
      LOStepsExact 2
        (applyLOArguments (archiveActive (n + 1) seed) suffix)
        (applyLOArguments (app (app seed outerSeed) outerPredecessor) suffix) := by
    simpa [archiveActive, applyLOArguments] using hiterate
  simpa [frame, outerSeed, outerPredecessor, predecessor,
    applyLOArguments, List.append_assoc, Nat.reduceAdd] using
      loStepsExact_trans hiterate' (loStepsExact_trans hdispatch' hactivate')

#print axioms archiveActive_archived_seed_counter_unroll_indexed_lo_exact

/-- Six exact contractions turn a positive active pair carrying the archived
level-two seed into a level-two payload counter. The seed update is the
outer iterator's tower applied to the previous seed. -/
theorem archiveActive_archived_seed_counter_unroll_lo_exact (n : Nat)
    (suffix : List Tpl) :
    let frame := archiveFrame (n + 1)
    let seed := archiveSeed 2 frame
    let outerSeed := app (tower (n + 2)) seed
    let outerPredecessor := app (app (tower n) seed) outerSeed
    let predecessor := archivePayload 2 (n + 1) outerSeed
    LOStepsExact 6
      (applyLOArguments (archiveActive (n + 1) seed) suffix)
      (applyLOArguments (archiveActive (n + 1) predecessor)
        (app outerSeed predecessor :: outerPredecessor :: suffix)) := by
  dsimp only
  let frame := archiveFrame (n + 1)
  let seed := archiveSeed 2 frame
  let outerSeed := app (tower (n + 2)) seed
  let outerPredecessor := app (app (tower n) seed) outerSeed
  let predecessor := archivePayload 2 (n + 1) outerSeed
  have hiterate := archiveTower_positive_iterator_suffix_lo_exact n seed
    outerSeed suffix
  have hdispatch := archiveTower_positive_s_dispatch_suffix_lo_exact 2
    frame outerSeed (outerPredecessor :: suffix)
  have hdispatch' :
      LOStepsExact 3
        (applyLOArguments (app (app seed outerSeed) outerPredecessor) suffix)
        (applyLOArguments
          (app (app frame predecessor) (app outerSeed predecessor))
          (outerPredecessor :: suffix)) := by
    simpa [archiveSeed, archivePayload, frame, seed, outerSeed,
      outerPredecessor, predecessor, tower, B, applyLOArguments,
      List.append_assoc] using hdispatch
  have hactivate := archiveFrame_activate_suffix_lo_exact (n + 1)
    predecessor (app outerSeed predecessor) (outerPredecessor :: suffix)
  have hactivate' :
      LOStepsExact 1
        (applyLOArguments
          (app (app frame predecessor) (app outerSeed predecessor))
          (outerPredecessor :: suffix))
        (applyLOArguments (archiveActive (n + 1) predecessor)
          (app outerSeed predecessor :: outerPredecessor :: suffix)) := by
    simpa [frame, archiveFrame, applyLOArguments_append,
      applyLOArguments, List.cons_append] using hactivate
  have hiterate' :
      LOStepsExact 2
        (applyLOArguments (archiveActive (n + 1) seed) suffix)
        (applyLOArguments (app (app seed outerSeed) outerPredecessor) suffix) := by
    simpa [archiveActive, applyLOArguments] using hiterate
  simpa [frame, seed, outerSeed, outerPredecessor, predecessor,
    applyLOArguments, List.append_assoc, Nat.reduceAdd] using
      loStepsExact_trans hiterate' (loStepsExact_trans hdispatch' hactivate')

#print axioms archiveActive_archived_seed_counter_unroll_lo_exact

/-- A positive active payload decrement takes exactly six contractions:
two iterator steps, three dispatcher steps, and one frame activation. -/
theorem archiveActive_positive_payload_decrement_lo_exact (m k : Nat)
    (seed : Tpl) (suffix : List Tpl) :
    LOStepsExact 6
      (applyLOArguments
        (archiveActive (m + 1) (archivePayload (k + 1) (m + 1) seed))
        suffix)
      (applyLOArguments
        (archiveActive (m + 1) (archivePayload k (m + 1) seed))
        (archivePositivePayloadHistory m k seed ++ suffix)) := by
  let frame := archiveFrame (m + 1)
  let current := archivePayload (k + 1) (m + 1) seed
  let predecessor := archivePayload k (m + 1) seed
  let outerSeed := app (tower (m + 2)) current
  let outerPredecessor := app (app (tower m) current) outerSeed
  let retained := [outerSeed, outerPredecessor] ++ suffix
  have hiterate := archiveTower_positive_iterator_suffix_lo_exact m current
    (app (tower (m + 2)) current) suffix
  have hdispatch := archiveTower_positive_s_dispatch_suffix_lo_exact k
    frame seed retained
  have hactivate := archiveFrame_activate_suffix_lo_exact (m + 1)
    predecessor (app seed predecessor) retained
  have hdispatch' :
      LOStepsExact 3
        (applyLOArguments current retained)
        (applyLOArguments
          (app (app frame predecessor) (app seed predecessor)) retained) := by
    simpa [archivePayload, frame, current, predecessor, retained,
      applyLOArguments_append, applyLOArguments, List.cons_append,
      List.append_assoc, tower, B] using hdispatch
  have hactivate' :
      LOStepsExact 1
        (applyLOArguments
          (app (app frame predecessor) (app seed predecessor)) retained)
        (applyLOArguments (archiveActive (m + 1) predecessor)
          (app seed predecessor :: retained)) := by
    simpa [frame, applyLOArguments_append, applyLOArguments] using hactivate
  simpa [archivePayload, archivePositivePayloadHistory, frame, current,
    predecessor, outerSeed, outerPredecessor, retained, archiveActive,
    applyLOArguments, List.append_assoc] using
      loStepsExact_trans hiterate (loStepsExact_trans hdispatch' hactivate')

#print axioms archiveActive_positive_payload_decrement_lo_exact

/-- A zero payload at a positive active level exposes its seed call in seven
exact contractions: the two-step outer iterator followed by the five-step
zero iterator. Both outer records and the caller suffix stay after the call. -/
theorem archiveActive_positive_zero_payload_unfold_lo_exact
    (m frameLevel : Nat) (seed : Tpl) (suffix : List Tpl) :
    let payload := archivePayload 0 frameLevel seed
    let outerSeed := app (tower (m + 2)) payload
    let outerPredecessor := app (app (tower m) payload) outerSeed
    let step := app s (archiveFrame frameLevel)
    let tail := towerZeroIteratorTail step seed
    LOStepsExact 7
      (applyLOArguments (archiveActive (m + 1) payload) suffix)
      (applyLOArguments
        (app (app seed tail) (app (app step seed) tail))
        (outerSeed :: outerPredecessor :: suffix)) := by
  dsimp only
  let payload := archivePayload 0 frameLevel seed
  let outerSeed := app (tower (m + 2)) payload
  let outerPredecessor := app (app (tower m) payload) outerSeed
  let step := app s (archiveFrame frameLevel)
  let tail := towerZeroIteratorTail step seed
  have houter := archiveTower_positive_iterator_suffix_lo_exact m payload
    outerSeed suffix
  have hzero := tower_zero_iterator_suffix_lo_exact step seed
    (outerSeed :: outerPredecessor :: suffix)
  have houter' :
      LOStepsExact 2
        (applyLOArguments (archiveActive (m + 1) payload) suffix)
        (applyLOArguments
          (app (app payload outerSeed) outerPredecessor) suffix) := by
    simpa [archiveActive, outerSeed, outerPredecessor,
      applyLOArguments] using houter
  have hzero' :
      LOStepsExact 5
        (applyLOArguments
          (app (app payload outerSeed) outerPredecessor) suffix)
        (applyLOArguments
          (app (app seed tail) (app (app step seed) tail))
          (outerSeed :: outerPredecessor :: suffix)) := by
    simpa [archivePayload, payload, step, tail, outerSeed,
      outerPredecessor, tower, B, applyLOArguments, List.cons_append,
      List.append_assoc] using hzero
  simpa [payload, outerSeed, outerPredecessor, step, tail,
    List.cons_append, Nat.reduceAdd] using loStepsExact_trans houter' hzero'

#print axioms archiveActive_positive_zero_payload_unfold_lo_exact

/-- The zero payload with a positive tower-stack seed returns to the archived
level-two counter after exactly `2 * length + 11` LO contractions. The seven
zero-unfold steps, every stack peel, dispatcher, activation, and caller suffix
are accounted for explicitly. -/
theorem archiveActive_zero_towerStack_archived_seed_reentry_lo_exact
    (counterLevel : Nat) (levels : List Nat)
    (hpositive : ∀ level, level ∈ levels → 0 < level)
    (suffix : List Tpl) :
    let frame := archiveFrame 2
    let base := archiveSeed counterLevel frame
    let seed := archiveTowerStack levels base
    let step := app s frame
    let tail := towerZeroIteratorTail step seed
    let payload := archivePayload 0 2 seed
    let outerSeed := app (tower 3) payload
    let outerPredecessor := app (app (tower 1) payload) outerSeed
    let pending := app (app step seed) tail
    let predecessor := archivePayload counterLevel 2 tail
    LOStepsExact (2 * levels.length + 11)
      (applyLOArguments (archiveActive 2 payload) suffix)
      (applyLOArguments (archiveActive 2 predecessor)
        (app tail predecessor ::
          archiveTowerStackApplicationHistory levels base tail ++
            pending :: outerSeed :: outerPredecessor :: suffix)) := by
  dsimp only
  let frame := archiveFrame 2
  let base := archiveSeed counterLevel frame
  let seed := archiveTowerStack levels base
  let step := app s frame
  let tail := towerZeroIteratorTail step seed
  let payload := archivePayload 0 2 seed
  let outerSeed := app (tower 3) payload
  let outerPredecessor := app (app (tower 1) payload) outerSeed
  let pending := app (app step seed) tail
  let predecessor := archivePayload counterLevel 2 tail
  let stackHistory := archiveTowerStackApplicationHistory levels base tail
  have hUnfold := archiveActive_positive_zero_payload_unfold_lo_exact
    1 2 seed suffix
  have hUnfold' :
      LOStepsExact 7
        (applyLOArguments (archiveActive 2 payload) suffix)
        (applyLOArguments (app (app seed tail) pending)
          (outerSeed :: outerPredecessor :: suffix)) := by
    simpa [frame, seed, step, tail, payload, outerSeed, outerPredecessor,
      pending, archiveFrame, archivePayload, archiveActive,
      towerZeroIteratorTail, tower, B, applyLOArguments] using hUnfold
  have hPeel := archiveTowerStack_application_suffix_lo_exact levels base
    tail hpositive (pending :: outerSeed :: outerPredecessor :: suffix)
  have hPeel' :
      LOStepsExact (2 * levels.length)
        (applyLOArguments (app (app seed tail) pending)
          (outerSeed :: outerPredecessor :: suffix))
        (applyLOArguments (app base tail)
          (stackHistory ++ pending :: outerSeed :: outerPredecessor :: suffix)) := by
    simpa [seed, stackHistory, applyLOArguments_append, applyLOArguments,
      List.cons_append, List.append_assoc] using hPeel
  have hDispatch := archiveTower_positive_s_dispatch_suffix_lo_exact counterLevel
    frame tail (stackHistory ++ pending :: outerSeed :: outerPredecessor :: suffix)
  have hDispatch' :
      LOStepsExact 3
        (applyLOArguments (app base tail)
          (stackHistory ++ pending :: outerSeed :: outerPredecessor :: suffix))
        (applyLOArguments
          (app (app frame predecessor) (app tail predecessor))
          (stackHistory ++ pending :: outerSeed :: outerPredecessor :: suffix)) := by
    simpa [base, predecessor, archiveSeed, archivePayload, frame,
      archiveFrame, tower, B, applyLOArguments] using hDispatch
  have hActivate := archiveFrame_activate_suffix_lo_exact 2 predecessor
    (app tail predecessor)
    (stackHistory ++ pending :: outerSeed :: outerPredecessor :: suffix)
  have hActivate' :
      LOStepsExact 1
        (applyLOArguments
          (app (app frame predecessor) (app tail predecessor))
          (stackHistory ++ pending :: outerSeed :: outerPredecessor :: suffix))
        (applyLOArguments (archiveActive 2 predecessor)
          (app tail predecessor :: stackHistory ++ pending :: outerSeed ::
            outerPredecessor :: suffix)) := by
    simpa [frame, archiveFrame, applyLOArguments_append, applyLOArguments,
      List.cons_append, List.append_assoc] using hActivate
  have htotal := loStepsExact_trans hUnfold'
    (loStepsExact_trans hPeel' (loStepsExact_trans hDispatch' hActivate'))
  have hcount : 7 + (2 * levels.length + 3 + 1) = 2 * levels.length + 11 := by omega
  rw [hcount] at htotal
  simpa [frame, base, seed, step, tail, payload, outerSeed,
    outerPredecessor, pending, predecessor, stackHistory,
    List.cons_append, List.append_assoc, Nat.reduceAdd] using htotal

#print axioms archiveActive_zero_towerStack_archived_seed_reentry_lo_exact

/-- A positive count-two payload with any positive tower-stack seed reaches
the same seed's zero-tail counter in `2 * length + 23` contractions. Two
six-step decrements compose with the generalized zero reentry; every history
entry remains before the caller suffix. -/
theorem archiveActive_positive_towerStack_A_to_B_lo_exact
    (levels : List Nat)
    (hpositive : ∀ level, level ∈ levels → 0 < level)
    (suffix : List Tpl) :
    let frame := archiveFrame 2
    let base := archiveSeed 2 frame
    let seed := archiveTowerStack levels base
    let step := app s frame
    let tail := towerZeroIteratorTail step seed
    let payload := archivePayload 2 2 seed
    let middlePayload := archivePayload 1 2 seed
    let zeroPayload := archivePayload 0 2 seed
    let outerSeed := app (tower 3) zeroPayload
    let outerPredecessor := app (app (tower 1) zeroPayload) outerSeed
    let pending := app (app step seed) tail
    let predecessor := archivePayload 2 2 tail
    let firstHistory := archivePositivePayloadHistory 1 1 seed
    let secondHistory := archivePositivePayloadHistory 1 0 seed
    LOStepsExact (2 * levels.length + 23)
      (applyLOArguments (archiveActive 2 payload) suffix)
      (applyLOArguments (archiveActive 2 predecessor)
        (app tail predecessor ::
          archiveTowerStackApplicationHistory levels base tail ++
            pending :: outerSeed :: outerPredecessor :: secondHistory ++
              firstHistory ++ suffix)) := by
  dsimp only
  let frame := archiveFrame 2
  let base := archiveSeed 2 frame
  let seed := archiveTowerStack levels base
  let step := app s frame
  let tail := towerZeroIteratorTail step seed
  let payload := archivePayload 2 2 seed
  let middlePayload := archivePayload 1 2 seed
  let zeroPayload := archivePayload 0 2 seed
  let outerSeed := app (tower 3) zeroPayload
  let outerPredecessor := app (app (tower 1) zeroPayload) outerSeed
  let pending := app (app step seed) tail
  let predecessor := archivePayload 2 2 tail
  let firstHistory := archivePositivePayloadHistory 1 1 seed
  let secondHistory := archivePositivePayloadHistory 1 0 seed
  let stackHistory := archiveTowerStackApplicationHistory levels base tail
  have hFirst := archiveActive_positive_payload_decrement_lo_exact 1 1 seed suffix
  have hSecond := archiveActive_positive_payload_decrement_lo_exact 1 0 seed
    (firstHistory ++ suffix)
  have hReset := archiveActive_zero_towerStack_archived_seed_reentry_lo_exact
    2 levels hpositive (secondHistory ++ firstHistory ++ suffix)
  have hFirst' :
      LOStepsExact 6
        (applyLOArguments (archiveActive 2 payload) suffix)
        (applyLOArguments (archiveActive 2 middlePayload)
          (firstHistory ++ suffix)) := by
    simpa [payload, middlePayload, archivePayload, archiveActive,
      firstHistory, archivePositivePayloadHistory] using hFirst
  have hSecond' :
      LOStepsExact 6
        (applyLOArguments (archiveActive 2 middlePayload)
          (firstHistory ++ suffix))
        (applyLOArguments (archiveActive 2 zeroPayload)
          (secondHistory ++ firstHistory ++ suffix)) := by
    simpa [middlePayload, zeroPayload, archivePayload, archiveActive,
      firstHistory, secondHistory, archivePositivePayloadHistory] using hSecond
  have hReset' :
      LOStepsExact (2 * levels.length + 11)
        (applyLOArguments (archiveActive 2 zeroPayload)
          (secondHistory ++ firstHistory ++ suffix))
        (applyLOArguments (archiveActive 2 predecessor)
          (app tail predecessor :: stackHistory ++ pending :: outerSeed ::
            outerPredecessor :: secondHistory ++ firstHistory ++ suffix)) := by
    simpa [frame, base, seed, step, tail, zeroPayload, outerSeed,
      outerPredecessor, pending, predecessor, stackHistory,
      secondHistory, firstHistory, archiveSeed, archivePayload,
      archivePositivePayloadHistory, archiveActive, archiveFrame,
      towerZeroIteratorTail, tower, B, List.append_assoc,
      List.cons_append] using hReset
  have htotal := loStepsExact_trans hFirst'
    (loStepsExact_trans hSecond' hReset')
  have hcount : 6 + (6 + (2 * levels.length + 11)) =
      2 * levels.length + 23 := by omega
  rw [hcount] at htotal
  simpa [frame, base, seed, step, tail, payload, middlePayload,
    zeroPayload, outerSeed, outerPredecessor, pending, predecessor,
    firstHistory, secondHistory, stackHistory, archiveSeed, archivePayload,
    archivePositivePayloadHistory, archiveActive, archiveFrame,
    towerZeroIteratorTail, tower, B, List.append_assoc, List.cons_append,
    Nat.reduceAdd] using htotal

#print axioms archiveActive_positive_towerStack_A_to_B_lo_exact

/-- From a positive count-two payload whose seed is the zero-tail callback
of a positive tower stack, the exact path reaches the next stack seed in
`2 * length + 27` contractions. This proves the B-to-next-A phase uniformly
over every finite positive stack and preserves its generated history. -/
theorem archiveActive_positive_towerStack_B_to_next_A_lo_exact
    (levels : List Nat)
    (hpositive : ∀ level, level ∈ levels → 0 < level)
    (suffix : List Tpl) :
    let frame := archiveFrame 2
    let base := archiveSeed 2 frame
    let seed := archiveTowerStack levels base
    let step := app s frame
    let Bseed := towerZeroIteratorTail step seed
    let payload := archivePayload 2 2 Bseed
    let middlePayload := archivePayload 1 2 Bseed
    let zeroPayload := archivePayload 0 2 Bseed
    let tail := towerZeroIteratorTail step Bseed
    let outerSeed := app (tower 3) zeroPayload
    let outerPredecessor := app (app (tower 1) zeroPayload) outerSeed
    let pending := app (app step Bseed) tail
    let nextSeed := app (tower 3) seed
    let nextOuterPredecessor := app (app (tower 1) seed) nextSeed
    let predecessor := archivePayload 2 2 nextSeed
    let callback := app (app B step) seed
    let firstHistory := archivePositivePayloadHistory 1 1 Bseed
    let secondHistory := archivePositivePayloadHistory 1 0 Bseed
    LOStepsExact (2 * levels.length + 27)
      (applyLOArguments (archiveActive 2 payload) suffix)
      (applyLOArguments (archiveActive 2 predecessor)
        (app nextSeed predecessor ::
          archiveTowerStackApplicationHistory levels base nextSeed ++
            nextOuterPredecessor :: callback :: tail :: pending ::
              outerSeed :: outerPredecessor :: secondHistory ++
                firstHistory ++ suffix)) := by
  dsimp only
  let frame := archiveFrame 2
  let base := archiveSeed 2 frame
  let seed := archiveTowerStack levels base
  let step := app s frame
  let Bseed := towerZeroIteratorTail step seed
  let payload := archivePayload 2 2 Bseed
  let middlePayload := archivePayload 1 2 Bseed
  let zeroPayload := archivePayload 0 2 Bseed
  let tail := towerZeroIteratorTail step Bseed
  let outerSeed := app (tower 3) zeroPayload
  let outerPredecessor := app (app (tower 1) zeroPayload) outerSeed
  let pending := app (app step Bseed) tail
  let nextSeed := app (tower 3) seed
  let nextOuterPredecessor := app (app (tower 1) seed) nextSeed
  let predecessor := archivePayload 2 2 nextSeed
  let callback := app (app B step) seed
  let firstHistory := archivePositivePayloadHistory 1 1 Bseed
  let secondHistory := archivePositivePayloadHistory 1 0 Bseed
  let stackHistory := archiveTowerStackApplicationHistory levels base nextSeed
  let resetSuffix := callback :: tail :: pending :: outerSeed :: outerPredecessor ::
    secondHistory ++ firstHistory ++ suffix
  have hFirst := archiveActive_positive_payload_decrement_lo_exact
    1 1 Bseed suffix
  have hSecond := archiveActive_positive_payload_decrement_lo_exact
    1 0 Bseed (firstHistory ++ suffix)
  have hUnfold := archiveActive_positive_zero_payload_unfold_lo_exact
    1 2 Bseed (secondHistory ++ firstHistory ++ suffix)
  have hPush := s_continuation_push_suffix_lo_exact frame
    (app B step) seed (tail :: pending :: outerSeed :: outerPredecessor ::
      secondHistory ++ firstHistory ++ suffix)
  have hActivate := archiveFrame_activate_suffix_lo_exact 2 seed callback
    (tail :: pending :: outerSeed :: outerPredecessor ::
      secondHistory ++ firstHistory ++ suffix)
  have hUnroll := archiveActive_towerStack_archived_seed_counter_unroll_lo_exact
    2 levels hpositive resetSuffix
  have hFirst' :
      LOStepsExact 6
        (applyLOArguments (archiveActive 2 payload) suffix)
        (applyLOArguments (archiveActive 2 middlePayload)
          (firstHistory ++ suffix)) := by
    simpa [payload, middlePayload, archivePayload, archiveActive,
      firstHistory, archivePositivePayloadHistory] using hFirst
  have hSecond' :
      LOStepsExact 6
        (applyLOArguments (archiveActive 2 middlePayload)
          (firstHistory ++ suffix))
        (applyLOArguments (archiveActive 2 zeroPayload)
          (secondHistory ++ firstHistory ++ suffix)) := by
    simpa [middlePayload, zeroPayload, archivePayload, archiveActive,
      firstHistory, secondHistory, archivePositivePayloadHistory] using hSecond
  have hUnfold' :
      LOStepsExact 7
        (applyLOArguments (archiveActive 2 zeroPayload)
          (secondHistory ++ firstHistory ++ suffix))
        (applyLOArguments (app (app Bseed tail) pending)
          (outerSeed :: outerPredecessor :: secondHistory ++
            firstHistory ++ suffix)) := by
    simpa [frame, Bseed, step, tail, pending, zeroPayload, outerSeed,
      outerPredecessor, archivePayload, archiveActive, archiveFrame,
      towerZeroIteratorTail, tower, B, List.cons_append,
      List.append_assoc] using hUnfold
  have hPush' :
      LOStepsExact 1
        (applyLOArguments (app (app Bseed tail) pending)
          (outerSeed :: outerPredecessor :: secondHistory ++
            firstHistory ++ suffix))
        (applyLOArguments (app (app frame seed) callback)
          (tail :: pending :: outerSeed :: outerPredecessor ::
            secondHistory ++ firstHistory ++ suffix)) := by
    simpa [Bseed, step, callback, towerZeroIteratorTail,
      List.cons_append, List.append_assoc, applyLOArguments] using hPush
  have hActivate' :
      LOStepsExact 1
        (applyLOArguments (app (app frame seed) callback)
          (tail :: pending :: outerSeed :: outerPredecessor ::
            secondHistory ++ firstHistory ++ suffix))
        (applyLOArguments (archiveActive 2 seed) resetSuffix) := by
    simpa [frame, resetSuffix, archiveFrame, applyLOArguments_append,
      applyLOArguments, List.cons_append, List.append_assoc] using hActivate
  have hUnroll' :
      LOStepsExact (2 * levels.length + 6)
        (applyLOArguments (archiveActive 2 seed) resetSuffix)
        (applyLOArguments (archiveActive 2 predecessor)
          (app nextSeed predecessor :: stackHistory ++
            nextOuterPredecessor :: resetSuffix)) := by
    simpa [frame, base, seed, nextSeed, nextOuterPredecessor,
      predecessor, stackHistory, archiveSeed, archivePayload,
      archiveTowerStackApplicationHistory, archiveActive, archiveFrame,
      tower, B, List.append_assoc, List.cons_append] using hUnroll
  have htotal := loStepsExact_trans hFirst'
    (loStepsExact_trans hSecond'
      (loStepsExact_trans hUnfold'
        (loStepsExact_trans hPush' (loStepsExact_trans hActivate' hUnroll'))))
  have hcount : 6 + (6 + (7 + (1 + (1 + (2 * levels.length + 6)))) ) =
      2 * levels.length + 27 := by omega
  rw [hcount] at htotal
  simpa [frame, base, seed, step, Bseed, payload, middlePayload,
    zeroPayload, tail, outerSeed, outerPredecessor, pending,
    nextSeed, nextOuterPredecessor, predecessor, callback,
    firstHistory, secondHistory, stackHistory, resetSuffix,
    archiveSeed, archivePayload, archivePositivePayloadHistory,
    archiveTowerStackApplicationHistory, archiveActive, archiveFrame,
    towerZeroIteratorTail, tower, B, List.append_assoc, List.cons_append,
    Nat.reduceAdd] using htotal

#print axioms archiveActive_positive_towerStack_B_to_next_A_lo_exact

/-- Compose both generalized phases into one exact two-phase seed cycle.
For a stack of length `r`, the cycle costs `4r + 50` contractions and
preprends its complete two-phase history block before any caller suffix. -/
theorem archiveActive_positive_towerStack_two_phase_cycle_lo_exact
    (levels : List Nat)
    (hpositive : ∀ level, level ∈ levels → 0 < level)
    (suffix : List Tpl) :
    let frame := archiveFrame 2
    let base := archiveSeed 2 frame
    let seed := archiveTowerStack levels base
    let nextSeed := app (tower 3) seed
    LOStepsExact (4 * levels.length + 50)
      (applyLOArguments (archiveActive 2 (archivePayload 2 2 seed)) suffix)
      (applyLOArguments (archiveActive 2 (archivePayload 2 2 nextSeed))
        (archiveTowerStackTwoPhaseHistory levels ++ suffix)) := by
  dsimp only
  let frame := archiveFrame 2
  let base := archiveSeed 2 frame
  let seed := archiveTowerStack levels base
  let nextSeed := app (tower 3) seed
  let aHistory := archiveTowerStackAToBHistory levels
  have hA := archiveActive_positive_towerStack_A_to_B_lo_exact
    levels hpositive suffix
  have hA' :
      LOStepsExact (2 * levels.length + 23)
        (applyLOArguments (archiveActive 2 (archivePayload 2 2 seed)) suffix)
        (applyLOArguments
          (archiveActive 2
            (archivePayload 2 2 (towerZeroIteratorTail (app s frame) seed)))
          (aHistory ++ suffix)) := by
    simpa [frame, base, seed, aHistory, archiveTowerStackAToBHistory,
      archiveTowerStackApplicationHistory, archivePositivePayloadHistory,
      archivePayload, archiveActive, archiveFrame, towerZeroIteratorTail,
      tower, B, List.append_assoc, List.cons_append] using hA
  have hB := archiveActive_positive_towerStack_B_to_next_A_lo_exact
    levels hpositive (aHistory ++ suffix)
  have hB' :
      LOStepsExact (2 * levels.length + 27)
        (applyLOArguments
          (archiveActive 2
            (archivePayload 2 2 (towerZeroIteratorTail (app s frame) seed)))
          (aHistory ++ suffix))
        (applyLOArguments (archiveActive 2 (archivePayload 2 2 nextSeed))
          (archiveTowerStackBToNextAHistory levels ++ aHistory ++ suffix)) := by
    simpa [frame, base, seed, nextSeed, aHistory,
      archiveTowerStackBToNextAHistory,
      archiveTowerStackApplicationHistory, archivePositivePayloadHistory,
      archivePayload, archiveActive, archiveFrame, towerZeroIteratorTail,
      tower, B, List.append_assoc, List.cons_append] using hB
  have htotal := loStepsExact_trans hA' hB'
  have hcount : (2 * levels.length + 23) +
      (2 * levels.length + 27) = 4 * levels.length + 50 := by omega
  rw [hcount] at htotal
  simpa [frame, base, seed, nextSeed, archiveTowerStackTwoPhaseHistory,
    aHistory, archiveTowerStackAToBHistory, archiveTowerStackBToNextAHistory,
    archiveTowerStackApplicationHistory, archivePositivePayloadHistory,
    archivePayload, archiveActive, archiveFrame, towerZeroIteratorTail,
    tower, B, List.append_assoc, List.cons_append, Nat.reduceAdd] using htotal

#print axioms archiveActive_positive_towerStack_two_phase_cycle_lo_exact

theorem archiveTowerStackIterLevels_initial_positive (rounds : Nat) :
    ∀ level ∈ archiveTowerStackIterLevels 2 [3] rounds, 0 < level := by
  induction rounds with
  | zero =>
      simp [archiveTowerStackIterLevels]
  | succ rounds ih =>
      intro level hmem
      simp [archiveTowerStackIterLevels] at hmem
      rcases hmem with hhead | htail
      · omega
      · exact ih level htail

theorem archiveTowerStackIterLevels_initial_length (rounds : Nat) :
    (archiveTowerStackIterLevels 2 [3] rounds).length = rounds + 1 := by
  induction rounds with
  | zero => rfl
  | succ rounds ih => simp [archiveTowerStackIterLevels, ih]

/-- The observed A/B seed alternation is now an indexed exact LO orbit. After
`rounds` cycles the seed has `rounds + 1` positive tower-three wrappers above
the archived base, the delay is `2*rounds^2 + 52*rounds`, every generated
history block is retained, and an arbitrary caller suffix remains last. -/
theorem archiveActive_positive_seed_two_phase_orbit_lo_exact
    (rounds : Nat) (suffix : List Tpl) :
    let frame := archiveFrame 2
    let base := archiveSeed 2 frame
    let initialSeed := archiveTowerStack [3] base
    let finalSeed := archiveTowerStack
      (archiveTowerStackIterLevels 2 [3] rounds) base
    LOStepsExact (2 * rounds ^ 2 + 52 * rounds)
      (applyLOArguments
        (archiveActive 2 (archivePayload 2 2 initialSeed)) suffix)
      (applyLOArguments
        (archiveActive 2 (archivePayload 2 2 finalSeed))
        (archiveTowerStackTwoPhaseRunHistory rounds [3] ++ suffix)) := by
  induction rounds generalizing suffix with
  | zero =>
      exact LOStepsExact.refl _
  | succ rounds ih =>
      dsimp only
      let frame := archiveFrame 2
      let base := archiveSeed 2 frame
      let levels := archiveTowerStackIterLevels 2 [3] rounds
      let currentSeed := archiveTowerStack levels base
      let nextSeed := app (tower 3) currentSeed
      have hCycle := archiveActive_positive_towerStack_two_phase_cycle_lo_exact
        levels (archiveTowerStackIterLevels_initial_positive rounds)
        (archiveTowerStackTwoPhaseRunHistory rounds [3] ++ suffix)
      have hCycle' :
          LOStepsExact (4 * levels.length + 50)
            (applyLOArguments
              (archiveActive 2 (archivePayload 2 2 currentSeed))
              (archiveTowerStackTwoPhaseRunHistory rounds [3] ++ suffix))
            (applyLOArguments
              (archiveActive 2 (archivePayload 2 2 nextSeed))
              (archiveTowerStackTwoPhaseHistory levels ++
                archiveTowerStackTwoPhaseRunHistory rounds [3] ++ suffix)) := by
        simpa [frame, base, levels, currentSeed, nextSeed,
          archiveTowerStackTwoPhaseHistory, archiveTowerStackAToBHistory,
          archiveTowerStackBToNextAHistory,
          archiveTowerStackApplicationHistory, archivePositivePayloadHistory,
          archivePayload, archiveActive, archiveFrame, archiveSeed,
          archiveTowerStackIterLevels, towerZeroIteratorTail, tower, B,
          List.append_assoc, List.cons_append] using hCycle
      have hPrevious := ih suffix
      have hPrevious' :
          LOStepsExact (2 * rounds ^ 2 + 52 * rounds)
            (applyLOArguments
              (archiveActive 2
                (archivePayload 2 2 (archiveTowerStack [3] base))) suffix)
            (applyLOArguments (archiveActive 2 (archivePayload 2 2 currentSeed))
              (archiveTowerStackTwoPhaseRunHistory rounds [3] ++ suffix)) := by
        simpa [frame, base, levels, currentSeed,
          archiveTowerStackIterLevels, archiveTowerStack,
          archivePayload, archiveActive, archiveFrame, archiveSeed,
          tower, B, List.append_assoc] using hPrevious
      have htotal := loStepsExact_trans hPrevious' hCycle'
      have hlength := archiveTowerStackIterLevels_initial_length rounds
      have hcount :
          (2 * rounds ^ 2 + 52 * rounds) + (4 * levels.length + 50) =
            2 * (rounds + 1) ^ 2 + 52 * (rounds + 1) := by
        rw [hlength]
        ring
      rw [hcount] at htotal
      simpa [frame, base, levels, currentSeed, nextSeed,
        archiveTowerStackTwoPhaseRunHistory, archiveTowerStackTwoPhaseHistory,
        archiveTowerStackIterLevels, archiveTowerStack, archivePayload,
        archiveActive, archiveFrame, archiveSeed, towerZeroIteratorTail,
        archiveTowerStackAToBHistory, archiveTowerStackBToNextAHistory,
        archiveTowerStackApplicationHistory, archivePositivePayloadHistory,
        tower, B, List.append_assoc, List.cons_append, Nat.reduceAdd] using htotal

#print axioms archiveActive_positive_seed_two_phase_orbit_lo_exact

/-- Histories for running a positive payload counter all the way to zero.
Each six-step decrement block is prepended, so larger counter values appear
earlier in the resulting LO history. -/
def archivePositivePayloadCountdownHistory (outerLevel count : Nat)
    (seed : Tpl) : List Tpl :=
  match count with
  | 0 => []
  | count + 1 =>
      archivePositivePayloadCountdownHistory outerLevel count seed ++
        archivePositivePayloadHistory outerLevel count seed

theorem archiveActive_positive_payload_countdown_lo_exact
    (outerLevel count : Nat) (seed : Tpl) (suffix : List Tpl) :
    let frameLevel := outerLevel + 1
    LOStepsExact (6 * count)
      (applyLOArguments
        (archiveActive frameLevel
          (archivePayload count frameLevel seed)) suffix)
      (applyLOArguments
        (archiveActive frameLevel (archivePayload 0 frameLevel seed))
        (archivePositivePayloadCountdownHistory outerLevel count seed ++
          suffix)) := by
  induction count generalizing suffix with
  | zero =>
      exact LOStepsExact.refl _
  | succ count ih =>
      dsimp only
      let frameLevel := outerLevel + 1
      let current := archivePayload (count + 1) frameLevel seed
      let predecessor := archivePayload count frameLevel seed
      let block := archivePositivePayloadHistory outerLevel count seed
      have hdecrement := archiveActive_positive_payload_decrement_lo_exact
        outerLevel count seed suffix
      have hdecrement' :
          LOStepsExact 6
            (applyLOArguments (archiveActive frameLevel current) suffix)
            (applyLOArguments (archiveActive frameLevel predecessor)
              (block ++ suffix)) := by
        simpa [frameLevel, current, predecessor, block, archivePayload,
          archiveActive, archivePositivePayloadHistory] using hdecrement
      have hremaining := ih (suffix := block ++ suffix)
      have hremaining' :
          LOStepsExact (6 * count)
            (applyLOArguments (archiveActive frameLevel predecessor)
              (block ++ suffix))
            (applyLOArguments (archiveActive frameLevel
              (archivePayload 0 frameLevel seed))
              (archivePositivePayloadCountdownHistory outerLevel count seed ++
                block ++ suffix)) := by
        simpa [frameLevel, predecessor, archivePayload, archiveActive]
          using hremaining
      have htotal := loStepsExact_trans hdecrement' hremaining'
      have hcount : 6 + 6 * count = 6 * (count + 1) := by omega
      rw [hcount] at htotal
      simpa [frameLevel, current, predecessor, block,
        archivePositivePayloadCountdownHistory, archivePositivePayloadHistory,
        archivePayload, archiveActive, List.append_assoc, Nat.reduceAdd]
        using htotal

#print axioms archiveActive_positive_payload_countdown_lo_exact

def archiveArchivedCounterTowerStackAToBHistory
    (counter : Nat) (levels : List Nat) : List Tpl :=
  let frame := archiveFrame 2
  let base := archiveSeed counter frame
  let seed := archiveTowerStack levels base
  let step := app s frame
  let tail := towerZeroIteratorTail step seed
  let zeroPayload := archivePayload 0 2 seed
  let outerSeed := app (tower 3) zeroPayload
  let outerPredecessor := app (app (tower 1) zeroPayload) outerSeed
  let pending := app (app step seed) tail
  let predecessor := archivePayload counter 2 tail
  app tail predecessor :: archiveTowerStackApplicationHistory levels base tail ++
    pending :: outerSeed :: outerPredecessor ::
      archivePositivePayloadCountdownHistory 1 counter seed

def archiveArchivedCounterTowerStackBToNextAHistory
    (counter : Nat) (levels : List Nat) : List Tpl :=
  let frame := archiveFrame 2
  let base := archiveSeed counter frame
  let seed := archiveTowerStack levels base
  let step := app s frame
  let Bseed := towerZeroIteratorTail step seed
  let tail := towerZeroIteratorTail step Bseed
  let zeroPayload := archivePayload 0 2 Bseed
  let outerSeed := app (tower 3) zeroPayload
  let outerPredecessor := app (app (tower 1) zeroPayload) outerSeed
  let pending := app (app step Bseed) tail
  let nextSeed := app (tower 3) seed
  let nextOuterPredecessor := app (app (tower 1) seed) nextSeed
  let predecessor := archivePayload counter 2 nextSeed
  let callback := app (app B step) seed
  app nextSeed predecessor ::
    archiveTowerStackApplicationHistory levels base nextSeed ++
      nextOuterPredecessor :: callback :: tail :: pending ::
        outerSeed :: outerPredecessor ::
          archivePositivePayloadCountdownHistory 1 counter Bseed

def archiveArchivedCounterTowerStackTwoPhaseHistory
    (counter : Nat) (levels : List Nat) : List Tpl :=
  archiveArchivedCounterTowerStackBToNextAHistory counter levels ++
    archiveArchivedCounterTowerStackAToBHistory counter levels

/-- For every payload counter value and every positive stack over its matching
archived seed, the A phase runs the counter to zero and transfers to the
zero-tail stack state. The exact cost is `6*counter + 2*length + 11`. -/
theorem archiveActive_archivedCounter_towerStack_A_to_B_lo_exact
    (counter : Nat) (levels : List Nat)
    (hpositive : ∀ level, level ∈ levels → 0 < level)
    (suffix : List Tpl) :
    let frame := archiveFrame 2
    let base := archiveSeed counter frame
    let seed := archiveTowerStack levels base
    let step := app s frame
    let tail := towerZeroIteratorTail step seed
    let payload := archivePayload counter 2 seed
    let Bpayload := archivePayload counter 2 tail
    let zeroPayload := archivePayload 0 2 seed
    let outerSeed := app (tower 3) zeroPayload
    let outerPredecessor := app (app (tower 1) zeroPayload) outerSeed
    let pending := app (app step seed) tail
    let predecessor := archivePayload counter 2 tail
    LOStepsExact (6 * counter + 2 * levels.length + 11)
      (applyLOArguments (archiveActive 2 payload) suffix)
      (applyLOArguments (archiveActive 2 Bpayload)
        (app tail predecessor ::
          archiveTowerStackApplicationHistory levels base tail ++
            pending :: outerSeed :: outerPredecessor ::
              archivePositivePayloadCountdownHistory 1 counter seed ++ suffix)) := by
  dsimp only
  let frame := archiveFrame 2
  let base := archiveSeed counter frame
  let seed := archiveTowerStack levels base
  let step := app s frame
  let tail := towerZeroIteratorTail step seed
  let payload := archivePayload counter 2 seed
  let Bpayload := archivePayload counter 2 tail
  let zeroPayload := archivePayload 0 2 seed
  let outerSeed := app (tower 3) zeroPayload
  let outerPredecessor := app (app (tower 1) zeroPayload) outerSeed
  let pending := app (app step seed) tail
  let predecessor := archivePayload counter 2 tail
  let countdownHistory := archivePositivePayloadCountdownHistory 1 counter seed
  have hCountdown := archiveActive_positive_payload_countdown_lo_exact
    1 counter seed suffix
  have hReset := archiveActive_zero_towerStack_archived_seed_reentry_lo_exact
    counter levels hpositive (countdownHistory ++ suffix)
  have hCountdown' :
      LOStepsExact (6 * counter)
        (applyLOArguments (archiveActive 2 payload) suffix)
        (applyLOArguments (archiveActive 2 zeroPayload)
          (countdownHistory ++ suffix)) := by
    simpa [payload, zeroPayload, archivePayload, archiveActive,
      countdownHistory, archivePositivePayloadCountdownHistory,
      archivePositivePayloadHistory, Nat.reduceAdd] using hCountdown
  have hReset' :
      LOStepsExact (2 * levels.length + 11)
        (applyLOArguments (archiveActive 2 zeroPayload)
          (countdownHistory ++ suffix))
        (applyLOArguments (archiveActive 2 Bpayload)
          (app tail predecessor ::
            archiveTowerStackApplicationHistory levels base tail ++
              pending :: outerSeed :: outerPredecessor ::
                countdownHistory ++ suffix)) := by
    simpa [frame, base, seed, step, tail, zeroPayload, outerSeed,
      outerPredecessor, pending, predecessor, Bpayload, countdownHistory,
      archiveSeed, archivePayload, archiveActive, archiveFrame,
      archiveTowerStackApplicationHistory, towerZeroIteratorTail,
      tower, B, List.append_assoc, List.cons_append] using hReset
  have htotal := loStepsExact_trans hCountdown' hReset'
  have hcount : 6 * counter + (2 * levels.length + 11) =
      6 * counter + 2 * levels.length + 11 := by omega
  rw [hcount] at htotal
  simpa [frame, base, seed, step, tail, payload, Bpayload,
    zeroPayload, outerSeed, outerPredecessor, pending, predecessor,
    countdownHistory, archivePositivePayloadCountdownHistory,
    archivePositivePayloadHistory, archiveTowerStackApplicationHistory,
    archivePayload, archiveActive, archiveFrame, archiveSeed,
    archiveTowerStack, towerZeroIteratorTail, tower, B,
    List.append_assoc, List.cons_append, Nat.reduceAdd] using htotal

#print axioms archiveActive_archivedCounter_towerStack_A_to_B_lo_exact

/-- The B phase also runs the restored counter to zero, dispatches through
the stored callback, unrolls the archived stack, and restores the same counter
at the next stack value. Its exact cost is `6*counter + 2*length + 15`. -/
theorem archiveActive_archivedCounter_towerStack_B_to_next_A_lo_exact
    (counter : Nat) (levels : List Nat)
    (hpositive : ∀ level, level ∈ levels → 0 < level)
    (suffix : List Tpl) :
    let frame := archiveFrame 2
    let base := archiveSeed counter frame
    let seed := archiveTowerStack levels base
    let step := app s frame
    let Bseed := towerZeroIteratorTail step seed
    let payload := archivePayload counter 2 Bseed
    let zeroPayload := archivePayload 0 2 Bseed
    let tail := towerZeroIteratorTail step Bseed
    let outerSeed := app (tower 3) zeroPayload
    let outerPredecessor := app (app (tower 1) zeroPayload) outerSeed
    let pending := app (app step Bseed) tail
    let nextSeed := app (tower 3) seed
    let nextOuterPredecessor := app (app (tower 1) seed) nextSeed
    let predecessor := archivePayload counter 2 nextSeed
    let callback := app (app B step) seed
    let countdownHistory := archivePositivePayloadCountdownHistory 1 counter Bseed
    LOStepsExact (6 * counter + 2 * levels.length + 15)
      (applyLOArguments (archiveActive 2 payload) suffix)
      (applyLOArguments (archiveActive 2 predecessor)
        (app nextSeed predecessor ::
          archiveTowerStackApplicationHistory levels base nextSeed ++
            nextOuterPredecessor :: callback :: tail :: pending ::
              outerSeed :: outerPredecessor :: countdownHistory ++ suffix)) := by
  dsimp only
  let frame := archiveFrame 2
  let base := archiveSeed counter frame
  let seed := archiveTowerStack levels base
  let step := app s frame
  let Bseed := towerZeroIteratorTail step seed
  let payload := archivePayload counter 2 Bseed
  let zeroPayload := archivePayload 0 2 Bseed
  let tail := towerZeroIteratorTail step Bseed
  let outerSeed := app (tower 3) zeroPayload
  let outerPredecessor := app (app (tower 1) zeroPayload) outerSeed
  let pending := app (app step Bseed) tail
  let nextSeed := app (tower 3) seed
  let nextOuterPredecessor := app (app (tower 1) seed) nextSeed
  let predecessor := archivePayload counter 2 nextSeed
  let callback := app (app B step) seed
  let countdownHistory := archivePositivePayloadCountdownHistory 1 counter Bseed
  let stackHistory := archiveTowerStackApplicationHistory levels base nextSeed
  let resetSuffix := callback :: tail :: pending :: outerSeed ::
    outerPredecessor :: countdownHistory ++ suffix
  have hCountdown := archiveActive_positive_payload_countdown_lo_exact
    1 counter Bseed suffix
  have hUnfold := archiveActive_positive_zero_payload_unfold_lo_exact
    1 2 Bseed (countdownHistory ++ suffix)
  have hPush := s_continuation_push_suffix_lo_exact frame
    (app B step) seed (tail :: pending :: outerSeed :: outerPredecessor ::
      countdownHistory ++ suffix)
  have hActivate := archiveFrame_activate_suffix_lo_exact 2 seed callback
    (tail :: pending :: outerSeed :: outerPredecessor ::
      countdownHistory ++ suffix)
  have hUnroll := archiveActive_towerStack_archived_seed_counter_unroll_lo_exact
    counter levels hpositive resetSuffix
  have hCountdown' :
      LOStepsExact (6 * counter)
        (applyLOArguments (archiveActive 2 payload) suffix)
        (applyLOArguments (archiveActive 2 zeroPayload)
          (countdownHistory ++ suffix)) := by
    simpa [payload, zeroPayload, countdownHistory,
      archivePositivePayloadCountdownHistory,
      archivePositivePayloadHistory, archivePayload, archiveActive,
      Nat.reduceAdd] using hCountdown
  have hUnfold' :
      LOStepsExact 7
        (applyLOArguments (archiveActive 2 zeroPayload)
          (countdownHistory ++ suffix))
        (applyLOArguments (app (app Bseed tail) pending)
          (outerSeed :: outerPredecessor :: countdownHistory ++ suffix)) := by
    simpa [frame, Bseed, step, tail, pending, zeroPayload, outerSeed,
      outerPredecessor, countdownHistory, archivePayload, archiveActive,
      archiveFrame, towerZeroIteratorTail, tower, B, List.cons_append,
      List.append_assoc] using hUnfold
  have hPush' :
      LOStepsExact 1
        (applyLOArguments (app (app Bseed tail) pending)
          (outerSeed :: outerPredecessor :: countdownHistory ++ suffix))
        (applyLOArguments (app (app frame seed) callback)
          (tail :: pending :: outerSeed :: outerPredecessor ::
            countdownHistory ++ suffix)) := by
    simpa [Bseed, step, callback, towerZeroIteratorTail,
      List.cons_append, List.append_assoc, applyLOArguments] using hPush
  have hActivate' :
      LOStepsExact 1
        (applyLOArguments (app (app frame seed) callback)
          (tail :: pending :: outerSeed :: outerPredecessor ::
            countdownHistory ++ suffix))
        (applyLOArguments (archiveActive 2 seed) resetSuffix) := by
    simpa [frame, resetSuffix, archiveFrame, applyLOArguments_append,
      applyLOArguments, List.cons_append, List.append_assoc] using hActivate
  have hUnroll' :
      LOStepsExact (2 * levels.length + 6)
        (applyLOArguments (archiveActive 2 seed) resetSuffix)
        (applyLOArguments (archiveActive 2 predecessor)
          (app nextSeed predecessor :: stackHistory ++
            nextOuterPredecessor :: resetSuffix)) := by
    simpa [frame, base, seed, nextSeed, nextOuterPredecessor,
      predecessor, stackHistory, archiveSeed, archivePayload,
      archiveTowerStackApplicationHistory, archiveActive, archiveFrame,
      tower, B, List.append_assoc, List.cons_append] using hUnroll
  have htotal := loStepsExact_trans hCountdown'
    (loStepsExact_trans hUnfold'
      (loStepsExact_trans hPush' (loStepsExact_trans hActivate' hUnroll')))
  have hcount : 6 * counter + (7 + (1 + (1 + (2 * levels.length + 6)))) =
      6 * counter + 2 * levels.length + 15 := by omega
  rw [hcount] at htotal
  simpa [frame, base, seed, step, Bseed, payload, zeroPayload, tail,
    outerSeed, outerPredecessor, pending, nextSeed, nextOuterPredecessor,
    predecessor, callback, countdownHistory, stackHistory, resetSuffix,
    archivePositivePayloadCountdownHistory, archivePositivePayloadHistory,
    archiveSeed, archivePayload, archiveActive, archiveFrame,
    archiveTowerStackApplicationHistory, towerZeroIteratorTail,
    tower, B, List.append_assoc, List.cons_append, Nat.reduceAdd] using htotal

#print axioms archiveActive_archivedCounter_towerStack_B_to_next_A_lo_exact

/-- History produced by the zero boundary of the B phase. The counter has
already been consumed; this record contains only the B callback, stack peel,
and re-entry records. -/
def archiveArchivedCounterTowerStackBZeroBoundaryHistory
    (counter : Nat) (levels : List Nat) : List Tpl :=
  let frame := archiveFrame 2
  let base := archiveSeed counter frame
  let seed := archiveTowerStack levels base
  let step := app s frame
  let Bseed := towerZeroIteratorTail step seed
  let tail := towerZeroIteratorTail step Bseed
  let zeroPayload := archivePayload 0 2 Bseed
  let outerSeed := app (tower 3) zeroPayload
  let outerPredecessor := app (app (tower 1) zeroPayload) outerSeed
  let pending := app (app step Bseed) tail
  let nextSeed := app (tower 3) seed
  let nextOuterPredecessor := app (app (tower 1) seed) nextSeed
  let predecessor := archivePayload counter 2 nextSeed
  let callback := app (app B step) seed
  let stackHistory := archiveTowerStackApplicationHistory levels base nextSeed
  app nextSeed predecessor :: stackHistory ++
    nextOuterPredecessor :: callback :: tail :: pending ::
      outerSeed :: outerPredecessor :: []

def archiveArchivedCounterTowerStackAZeroBoundaryHistory
    (counter : Nat) (levels : List Nat) : List Tpl :=
  let frame := archiveFrame 2
  let base := archiveSeed counter frame
  let seed := archiveTowerStack levels base
  let step := app s frame
  let tail := towerZeroIteratorTail step seed
  let zeroPayload := archivePayload 0 2 seed
  let outerSeed := app (tower 3) zeroPayload
  let outerPredecessor := app (app (tower 1) zeroPayload) outerSeed
  let pending := app (app step seed) tail
  let predecessor := archivePayload counter 2 tail
  app tail predecessor :: archiveTowerStackApplicationHistory levels base tail ++
    pending :: outerSeed :: outerPredecessor :: []

/-- At the zero boundary of the B phase, relay the archived callback and
re-enter the A phase at the saved counter level while pushing one tower-three
stack layer. This boundary has the exact `2 * length + 15` cost, independent
of the counter represented by the callback. -/
theorem archiveActive_archivedCounter_towerStack_B_zero_boundary_lo_exact
    (counter : Nat) (levels : List Nat)
    (hpositive : ∀ level, level ∈ levels → 0 < level)
    (suffix : List Tpl) :
    let frame := archiveFrame 2
    let base := archiveSeed counter frame
    let seed := archiveTowerStack levels base
    let step := app s frame
    let Bseed := towerZeroIteratorTail step seed
    let tail := towerZeroIteratorTail step Bseed
    let zeroPayload := archivePayload 0 2 Bseed
    let outerSeed := app (tower 3) zeroPayload
    let outerPredecessor := app (app (tower 1) zeroPayload) outerSeed
    let pending := app (app step Bseed) tail
    let nextSeed := app (tower 3) seed
    let nextOuterPredecessor := app (app (tower 1) seed) nextSeed
    let predecessor := archivePayload counter 2 nextSeed
    let callback := app (app B step) seed
    LOStepsExact (2 * levels.length + 15)
      (applyLOArguments (archiveActive 2 zeroPayload) suffix)
      (applyLOArguments (archiveActive 2 predecessor)
        (archiveArchivedCounterTowerStackBZeroBoundaryHistory counter levels ++
          suffix)) := by
  dsimp only
  let frame := archiveFrame 2
  let base := archiveSeed counter frame
  let seed := archiveTowerStack levels base
  let step := app s frame
  let Bseed := towerZeroIteratorTail step seed
  let tail := towerZeroIteratorTail step Bseed
  let zeroPayload := archivePayload 0 2 Bseed
  let outerSeed := app (tower 3) zeroPayload
  let outerPredecessor := app (app (tower 1) zeroPayload) outerSeed
  let pending := app (app step Bseed) tail
  let nextSeed := app (tower 3) seed
  let nextOuterPredecessor := app (app (tower 1) seed) nextSeed
  let predecessor := archivePayload counter 2 nextSeed
  let callback := app (app B step) seed
  let stackHistory := archiveTowerStackApplicationHistory levels base nextSeed
  let resetSuffix := callback :: tail :: pending :: outerSeed ::
    outerPredecessor :: suffix
  have hUnfold := archiveActive_positive_zero_payload_unfold_lo_exact
    1 2 Bseed suffix
  have hPush := s_continuation_push_suffix_lo_exact frame
    (app B step) seed (tail :: pending :: outerSeed :: outerPredecessor :: suffix)
  have hActivate := archiveFrame_activate_suffix_lo_exact 2 seed callback
    (tail :: pending :: outerSeed :: outerPredecessor :: suffix)
  have hUnroll := archiveActive_towerStack_archived_seed_counter_unroll_lo_exact
    counter levels hpositive resetSuffix
  have hPush' :
      LOStepsExact 1
        (applyLOArguments (app (app Bseed tail) pending)
          (outerSeed :: outerPredecessor :: suffix))
        (applyLOArguments (app (app frame seed) callback)
          (tail :: pending :: outerSeed :: outerPredecessor :: suffix)) := by
    simpa [Bseed, step, callback, towerZeroIteratorTail,
      List.cons_append, List.append_assoc, applyLOArguments] using hPush
  have hActivate' :
      LOStepsExact 1
        (applyLOArguments (app (app frame seed) callback)
          (tail :: pending :: outerSeed :: outerPredecessor :: suffix))
        (applyLOArguments (archiveActive 2 seed) resetSuffix) := by
    simpa [frame, resetSuffix, archiveFrame, applyLOArguments_append,
      applyLOArguments, List.cons_append, List.append_assoc] using hActivate
  have hUnroll' :
      LOStepsExact (2 * levels.length + 6)
        (applyLOArguments (archiveActive 2 seed) resetSuffix)
        (applyLOArguments (archiveActive 2 predecessor)
          (app nextSeed predecessor :: stackHistory ++
            nextOuterPredecessor :: resetSuffix)) := by
    simpa [frame, base, seed, nextSeed, nextOuterPredecessor,
      predecessor, stackHistory, archiveSeed, archivePayload,
      archiveTowerStackApplicationHistory, archiveActive, archiveFrame,
      tower, B, List.append_assoc, List.cons_append] using hUnroll
  have hUnfold' :
      LOStepsExact 7
        (applyLOArguments (archiveActive 2 zeroPayload) suffix)
        (applyLOArguments (app (app Bseed tail) pending)
          (outerSeed :: outerPredecessor :: suffix)) := by
    simpa [frame, Bseed, step, tail, pending, zeroPayload, outerSeed,
      outerPredecessor, archivePayload, archiveActive, archiveFrame,
      towerZeroIteratorTail, tower, B, applyLOArguments] using hUnfold
  have htotal := loStepsExact_trans hUnfold'
    (loStepsExact_trans hPush' (loStepsExact_trans hActivate' hUnroll'))
  have hcount : 7 + (1 + (1 + (2 * levels.length + 6))) =
      2 * levels.length + 15 := by omega
  rw [hcount] at htotal
  have hHistory :
      app nextSeed predecessor :: stackHistory ++ nextOuterPredecessor ::
        callback :: tail :: pending :: outerSeed :: outerPredecessor :: suffix =
        archiveArchivedCounterTowerStackBZeroBoundaryHistory counter levels ++
          suffix := by
    simp [archiveArchivedCounterTowerStackBZeroBoundaryHistory,
      frame, base, seed, step, Bseed, tail, zeroPayload, outerSeed,
      outerPredecessor, pending, nextSeed, nextOuterPredecessor,
      predecessor, callback, stackHistory, archiveSeed, archivePayload,
      archiveFrame, archiveTowerStackApplicationHistory,
      towerZeroIteratorTail, tower, B, List.append_assoc,
      List.cons_append, Nat.reduceAdd]
  simp only [resetSuffix] at htotal
  rw [hHistory] at htotal
  simpa [frame, base, seed, step, Bseed, tail, zeroPayload, outerSeed,
    outerPredecessor, pending, nextSeed, nextOuterPredecessor,
    predecessor, callback, stackHistory, archiveSeed, archivePayload,
    archiveFrame, archiveTowerStackApplicationHistory,
    towerZeroIteratorTail, tower, B, Nat.reduceAdd] using htotal

#print axioms archiveActive_archivedCounter_towerStack_B_zero_boundary_lo_exact

inductive ArchiveCounterStackMode where
  | phaseA
  | phaseB
  deriving DecidableEq, Repr

/-- Two-phase state for a bounded B06 counter/stack macro. The archived
`resetLevel` is fixed; `counter` is the working count and `levels` is the
positive tower stack. -/
structure ArchiveCounterStackState where
  mode : ArchiveCounterStackMode
  counter : Nat
  resetLevel : Nat
  levels : List Nat
  deriving DecidableEq, Repr

def archiveCounterStackStateSeed (state : ArchiveCounterStackState) : Tpl :=
  archiveTowerStack state.levels
    (archiveSeed state.resetLevel (archiveFrame 2))

def archiveCounterStackStateBSeed (state : ArchiveCounterStackState) : Tpl :=
  towerZeroIteratorTail (app s (archiveFrame 2))
    (archiveCounterStackStateSeed state)

def archiveCounterStackStateTerm (state : ArchiveCounterStackState)
    (suffix : List Tpl) : Tpl :=
  applyLOArguments
    (archiveActive 2 (archivePayload state.counter 2
      (match state.mode with
      | .phaseA => archiveCounterStackStateSeed state
      | .phaseB => archiveCounterStackStateBSeed state))) suffix

def archiveCounterStackStateNext (state : ArchiveCounterStackState) :
    ArchiveCounterStackState :=
  match state.mode, state.counter with
  | .phaseA, 0 => { state with mode := .phaseB, counter := state.resetLevel }
  | .phaseA, counter + 1 => { state with counter := counter }
  | .phaseB, 0 =>
      {state with mode := .phaseA, counter := state.resetLevel, levels := 3 :: state.levels}
  | .phaseB, counter + 1 => { state with counter := counter }

def archiveCounterStackStateHistory (state : ArchiveCounterStackState) :
    List Tpl :=
  match state.mode, state.counter with
  | .phaseA, 0 =>
      archiveArchivedCounterTowerStackAZeroBoundaryHistory
        state.resetLevel state.levels
  | .phaseA, counter + 1 =>
      archivePositivePayloadHistory 1 counter (archiveCounterStackStateSeed state)
  | .phaseB, 0 =>
      archiveArchivedCounterTowerStackBZeroBoundaryHistory
        state.resetLevel state.levels
  | .phaseB, counter + 1 =>
      archivePositivePayloadHistory 1 counter
        (archiveCounterStackStateBSeed state)

def archiveCounterStackStateStepCost (state : ArchiveCounterStackState) : Nat :=
  match state.mode, state.counter with
  | .phaseA, 0 => 2 * state.levels.length + 11
  | .phaseA, _ + 1 => 6
  | .phaseB, 0 => 2 * state.levels.length + 15
  | .phaseB, _ + 1 => 6

/-- Every state in the two-mode grammar has an exact selected-LO successor.
Positive counts decrement within their phase. At the A zero boundary the
archived callback enters B; at the B zero boundary it returns to A, restores
the saved count, and pushes a tower-three stack layer. -/
theorem archiveCounterStackState_step_lo_exact
    (state : ArchiveCounterStackState)
    (hpositive : ∀ level, level ∈ state.levels → 0 < level)
    (suffix : List Tpl) :
    LOStepsExact (archiveCounterStackStateStepCost state)
      (archiveCounterStackStateTerm state suffix)
      (archiveCounterStackStateTerm (archiveCounterStackStateNext state)
        (archiveCounterStackStateHistory state ++ suffix)) := by
  cases state with
  | mk mode counter resetLevel levels =>
    cases mode with
    | phaseA =>
      cases counter with
      | zero =>
        simpa [archiveCounterStackStateTerm,
          archiveCounterStackStateNext, archiveCounterStackStateHistory,
          archiveCounterStackStateStepCost, archiveCounterStackStateSeed,
          archiveCounterStackStateBSeed, archiveArchivedCounterTowerStackAToBHistory,
          archiveArchivedCounterTowerStackAZeroBoundaryHistory,
          archivePositivePayloadCountdownHistory, archivePositivePayloadHistory,
          archiveTowerStackApplicationHistory, archiveSeed, archivePayload,
          archiveActive, archiveFrame, towerZeroIteratorTail, tower, B,
          List.append_assoc, List.cons_append, Nat.reduceAdd] using
          archiveActive_zero_towerStack_archived_seed_reentry_lo_exact
            resetLevel levels hpositive suffix
      | succ counter =>
        simpa [archiveCounterStackStateTerm,
          archiveCounterStackStateNext, archiveCounterStackStateHistory,
          archiveCounterStackStateStepCost, archiveCounterStackStateSeed,
          archiveCounterStackStateBSeed, archivePositivePayloadHistory,
          archiveTowerStack, archiveSeed, archivePayload, archiveActive,
          archiveFrame, tower, B, Nat.reduceAdd] using
          archiveActive_positive_payload_decrement_lo_exact 1 counter
            (archiveTowerStack levels (archiveSeed resetLevel (archiveFrame 2)))
            suffix
    | phaseB =>
      cases counter with
      | zero =>
        simpa [archiveCounterStackStateTerm,
          archiveCounterStackStateNext, archiveCounterStackStateHistory,
          archiveCounterStackStateStepCost, archiveCounterStackStateSeed,
          archiveCounterStackStateBSeed,
          archiveArchivedCounterTowerStackBZeroBoundaryHistory,
          archiveTowerStackApplicationHistory, archiveSeed, archivePayload,
          archiveTowerStack, archiveActive, archiveFrame,
          towerZeroIteratorTail, tower, B,
          List.append_assoc, List.cons_append, Nat.reduceAdd] using
          archiveActive_archivedCounter_towerStack_B_zero_boundary_lo_exact
            resetLevel levels hpositive suffix
      | succ counter =>
        simpa [archiveCounterStackStateTerm,
          archiveCounterStackStateNext, archiveCounterStackStateHistory,
          archiveCounterStackStateStepCost, archiveCounterStackStateSeed,
          archiveCounterStackStateBSeed, archivePositivePayloadHistory,
          archiveTowerStack, archiveSeed, archivePayload, archiveActive,
          archiveFrame, towerZeroIteratorTail, tower, B, Nat.reduceAdd] using
          archiveActive_positive_payload_decrement_lo_exact 1 counter
            (towerZeroIteratorTail (app s (archiveFrame 2))
              (archiveTowerStack levels (archiveSeed resetLevel (archiveFrame 2))))
            suffix

#print axioms archiveCounterStackState_step_lo_exact

theorem archiveCounterStackStateNext_preserves_positive
    (state : ArchiveCounterStackState)
    (hpositive : ∀ level, level ∈ state.levels → 0 < level) :
    ∀ level, level ∈ (archiveCounterStackStateNext state).levels → 0 < level := by
  cases state with
  | mk mode counter resetLevel levels =>
    cases mode <;> cases counter <;> simp_all [archiveCounterStackStateNext]

def archiveCounterStackStateIterate : ArchiveCounterStackState → Nat →
    ArchiveCounterStackState
  | state, 0 => state
  | state, rounds + 1 =>
      archiveCounterStackStateIterate
        (archiveCounterStackStateNext state) rounds

def archiveCounterStackStateRunHistory : ArchiveCounterStackState → Nat →
    List Tpl
  | _state, 0 => []
  | state, rounds + 1 =>
      archiveCounterStackStateRunHistory
        (archiveCounterStackStateNext state) rounds ++
        archiveCounterStackStateHistory state

def archiveCounterStackStateRunCost : ArchiveCounterStackState → Nat → Nat
  | _state, 0 => 0
  | state, rounds + 1 =>
      archiveCounterStackStateStepCost state +
        archiveCounterStackStateRunCost
          (archiveCounterStackStateNext state) rounds

/-- Compose the two-mode state transition for any finite run length. Every
intermediate countdown and zero-boundary transition is represented in the
state grammar, and the aggregate generated history remains ahead of the
caller suffix. -/
theorem archiveCounterStackState_finite_run_lo_exact
    (rounds : Nat) (state : ArchiveCounterStackState)
    (hpositive : ∀ level, level ∈ state.levels → 0 < level)
    (suffix : List Tpl) :
    LOStepsExact (archiveCounterStackStateRunCost state rounds)
      (archiveCounterStackStateTerm state suffix)
      (archiveCounterStackStateTerm
        (archiveCounterStackStateIterate state rounds)
        (archiveCounterStackStateRunHistory state rounds ++ suffix)) := by
  induction rounds generalizing state hpositive suffix with
  | zero =>
      simpa [archiveCounterStackStateRunCost,
        archiveCounterStackStateRunHistory, archiveCounterStackStateIterate]
        using LOStepsExact.refl (archiveCounterStackStateTerm state suffix)
  | succ rounds ih =>
      let next := archiveCounterStackStateNext state
      have hnextPositive :=
        archiveCounterStackStateNext_preserves_positive state hpositive
      have hstep := archiveCounterStackState_step_lo_exact
        state hpositive suffix
      have hrun := ih next hnextPositive
        (archiveCounterStackStateHistory state ++ suffix)
      have htotal := loStepsExact_trans hstep hrun
      simpa [archiveCounterStackStateRunCost,
        archiveCounterStackStateRunHistory, archiveCounterStackStateIterate,
        next, List.append_assoc] using htotal

#print axioms archiveCounterStackState_finite_run_lo_exact

/-- A full cycle decrements the payload counter to zero, advances one
tower-three stack layer, and restores the same counter. The seed stack is
parameterized over the archived seed at that counter level; this is a
restricted paired encoding, not an arbitrary two-register instruction set. -/
theorem archiveActive_archivedCounter_towerStack_cycle_lo_exact
    (counter : Nat) (levels : List Nat)
    (hpositive : ∀ level, level ∈ levels → 0 < level)
    (suffix : List Tpl) :
    let frame := archiveFrame 2
    let base := archiveSeed counter frame
    let seed := archiveTowerStack levels base
    let nextSeed := app (tower 3) seed
    LOStepsExact (12 * counter + 4 * levels.length + 26)
      (applyLOArguments
        (archiveActive 2 (archivePayload counter 2 seed)) suffix)
      (applyLOArguments
        (archiveActive 2 (archivePayload counter 2 nextSeed))
        (archiveArchivedCounterTowerStackTwoPhaseHistory counter levels ++
          suffix)) := by
  dsimp only
  let frame := archiveFrame 2
  let base := archiveSeed counter frame
  let seed := archiveTowerStack levels base
  let nextSeed := app (tower 3) seed
  have hA := archiveActive_archivedCounter_towerStack_A_to_B_lo_exact
    counter levels hpositive suffix
  have hB := archiveActive_archivedCounter_towerStack_B_to_next_A_lo_exact
    counter levels hpositive
      (archiveArchivedCounterTowerStackAToBHistory counter levels ++ suffix)
  have hA' :
      LOStepsExact (6 * counter + 2 * levels.length + 11)
        (applyLOArguments
          (archiveActive 2 (archivePayload counter 2 seed)) suffix)
        (applyLOArguments
          (archiveActive 2 (archivePayload counter 2
            (towerZeroIteratorTail (app s frame) seed)))
          (archiveArchivedCounterTowerStackAToBHistory counter levels ++
            suffix)) := by
    simpa [frame, base, seed,
      archiveArchivedCounterTowerStackAToBHistory,
      archiveTowerStackApplicationHistory, archivePositivePayloadHistory,
      archivePositivePayloadCountdownHistory, archivePayload, archiveActive,
      archiveFrame, archiveSeed, towerZeroIteratorTail, tower, B,
      List.append_assoc, List.cons_append] using hA
  have hB' :
      LOStepsExact (6 * counter + 2 * levels.length + 15)
        (applyLOArguments
          (archiveActive 2 (archivePayload counter 2
            (towerZeroIteratorTail (app s frame) seed)))
          (archiveArchivedCounterTowerStackAToBHistory counter levels ++ suffix))
        (applyLOArguments (archiveActive 2 (archivePayload counter 2 nextSeed))
          (archiveArchivedCounterTowerStackBToNextAHistory counter levels ++
            archiveArchivedCounterTowerStackAToBHistory counter levels ++ suffix)) := by
    simpa [frame, base, seed, nextSeed,
      archiveArchivedCounterTowerStackBToNextAHistory,
      archiveArchivedCounterTowerStackAToBHistory,
      archiveTowerStackApplicationHistory, archivePositivePayloadHistory,
      archivePositivePayloadCountdownHistory, archivePayload, archiveActive,
      archiveFrame, archiveSeed, towerZeroIteratorTail, tower, B,
      List.append_assoc, List.cons_append] using hB
  have htotal := loStepsExact_trans hA' hB'
  have hcount : (6 * counter + 2 * levels.length + 11) +
      (6 * counter + 2 * levels.length + 15) =
        12 * counter + 4 * levels.length + 26 := by omega
  rw [hcount] at htotal
  simpa [frame, base, seed, nextSeed,
    archiveArchivedCounterTowerStackTwoPhaseHistory,
    archiveArchivedCounterTowerStackAToBHistory,
    archiveArchivedCounterTowerStackBToNextAHistory,
    archiveTowerStackApplicationHistory, archivePositivePayloadHistory,
    archivePositivePayloadCountdownHistory, archivePayload, archiveActive,
    archiveFrame, archiveSeed, archiveTowerStack, towerZeroIteratorTail,
    tower, B, List.append_assoc, List.cons_append, Nat.reduceAdd] using htotal

#print axioms archiveActive_archivedCounter_towerStack_cycle_lo_exact

def archiveArchivedCounterTowerStackRunHistory :
    Nat → Nat → List Nat → List Tpl
  | _, 0, _levels => []
  | counter, rounds + 1, levels =>
      archiveArchivedCounterTowerStackTwoPhaseHistory counter
          (archiveTowerStackIterLevels 2 levels rounds) ++
        archiveArchivedCounterTowerStackRunHistory counter rounds levels

/-- For every restored counter level, the exact cycle repeatedly grows its
tower-stack seed while returning the same counter at each A endpoint. The
stack base is tied to that counter level by the encoded archived seed. From
the initial one-layer stack, `rounds` updates cost
`2*rounds^2 + (12*counter+28)*rounds`. -/
theorem archiveActive_archivedCounter_towerStack_orbit_lo_exact
    (counter rounds : Nat) (suffix : List Tpl) :
    let frame := archiveFrame 2
    let base := archiveSeed counter frame
    let initialSeed := archiveTowerStack [3] base
    let finalSeed := archiveTowerStack
      (archiveTowerStackIterLevels 2 [3] rounds) base
    LOStepsExact (2 * rounds ^ 2 + (12 * counter + 28) * rounds)
      (applyLOArguments
        (archiveActive 2 (archivePayload counter 2 initialSeed)) suffix)
      (applyLOArguments
        (archiveActive 2 (archivePayload counter 2 finalSeed))
        (archiveArchivedCounterTowerStackRunHistory counter rounds [3] ++
          suffix)) := by
  induction rounds generalizing suffix with
  | zero =>
      exact LOStepsExact.refl _
  | succ rounds ih =>
      dsimp only
      let frame := archiveFrame 2
      let base := archiveSeed counter frame
      let levels := archiveTowerStackIterLevels 2 [3] rounds
      let currentSeed := archiveTowerStack levels base
      let nextSeed := app (tower 3) currentSeed
      have hCycle := archiveActive_archivedCounter_towerStack_cycle_lo_exact
        counter levels (archiveTowerStackIterLevels_initial_positive rounds)
        (archiveArchivedCounterTowerStackRunHistory counter rounds [3] ++ suffix)
      have hCycle' :
          LOStepsExact (12 * counter + 4 * levels.length + 26)
            (applyLOArguments
              (archiveActive 2 (archivePayload counter 2 currentSeed))
              (archiveArchivedCounterTowerStackRunHistory counter rounds [3] ++
                suffix))
            (applyLOArguments
              (archiveActive 2 (archivePayload counter 2 nextSeed))
              (archiveArchivedCounterTowerStackTwoPhaseHistory counter levels ++
                archiveArchivedCounterTowerStackRunHistory counter rounds [3] ++
                suffix)) := by
        simpa [frame, base, levels, currentSeed, nextSeed,
          archiveArchivedCounterTowerStackTwoPhaseHistory,
          archiveArchivedCounterTowerStackAToBHistory,
          archiveArchivedCounterTowerStackBToNextAHistory,
          archivePositivePayloadCountdownHistory,
          archiveTowerStackApplicationHistory, archivePositivePayloadHistory,
          archivePayload, archiveActive, archiveFrame, archiveSeed,
          archiveTowerStackIterLevels, towerZeroIteratorTail, tower, B,
          List.append_assoc, List.cons_append] using hCycle
      have hPrevious := ih suffix
      have hPrevious' :
          LOStepsExact (2 * rounds ^ 2 + (12 * counter + 28) * rounds)
            (applyLOArguments
              (archiveActive 2
                (archivePayload counter 2 (archiveTowerStack [3] base))) suffix)
            (applyLOArguments
              (archiveActive 2 (archivePayload counter 2 currentSeed))
              (archiveArchivedCounterTowerStackRunHistory counter rounds [3] ++
                suffix)) := by
        simpa [frame, base, levels, currentSeed,
          archiveArchivedCounterTowerStackRunHistory,
          archiveTowerStackIterLevels, archiveTowerStack,
          archivePayload, archiveActive, archiveFrame, archiveSeed,
          tower, B, List.append_assoc] using hPrevious
      have htotal := loStepsExact_trans hPrevious' hCycle'
      have hlength := archiveTowerStackIterLevels_initial_length rounds
      have hcount :
          (2 * rounds ^ 2 + (12 * counter + 28) * rounds) +
            (12 * counter + 4 * levels.length + 26) =
              2 * (rounds + 1) ^ 2 + (12 * counter + 28) * (rounds + 1) := by
        rw [hlength]
        ring
      rw [hcount] at htotal
      simpa [frame, base, levels, currentSeed, nextSeed,
        archiveArchivedCounterTowerStackRunHistory,
        archiveArchivedCounterTowerStackTwoPhaseHistory,
        archiveArchivedCounterTowerStackAToBHistory,
        archiveArchivedCounterTowerStackBToNextAHistory,
        archivePositivePayloadCountdownHistory,
        archiveTowerStackApplicationHistory, archivePositivePayloadHistory,
        archiveTowerStackIterLevels, archiveTowerStack, archivePayload,
        archiveActive, archiveFrame, archiveSeed, towerZeroIteratorTail,
        tower, B, List.append_assoc, List.cons_append, Nat.reduceAdd]
        using htotal

#print axioms archiveActive_archivedCounter_towerStack_orbit_lo_exact

theorem archiveTowerStackIterLevels_preserves_positive
    (n : Nat) (levels : List Nat)
    (hpositive : ∀ level, level ∈ levels → 0 < level) :
    ∀ rounds level,
      level ∈ archiveTowerStackIterLevels n levels rounds → 0 < level := by
  intro rounds
  induction rounds with
  | zero =>
      intro level hmem
      simpa [archiveTowerStackIterLevels] using hpositive level hmem
  | succ rounds ih =>
      intro level hmem
      simp only [archiveTowerStackIterLevels, List.mem_cons] at hmem
      rcases hmem with hhead | htail
      · omega
      · exact ih level htail

theorem archiveTowerStackIterLevels_general_length
    (n : Nat) (levels : List Nat) (rounds : Nat) :
    (archiveTowerStackIterLevels n levels rounds).length =
      levels.length + rounds := by
  induction rounds with
  | zero => simp [archiveTowerStackIterLevels]
  | succ rounds ih => simp [archiveTowerStackIterLevels, ih, Nat.add_assoc]

/-- The counter-restoring update orbit accepts any positive initial stack.
For stack length `r`, `k` updates cost
`2k^2 + (12c+4r+24)k`; each endpoint retains counter `c`, has one more
tower-three wrapper, and keeps the complete generated history before its
caller suffix. -/
theorem archiveActive_archivedCounter_towerStack_orbit_from_levels_lo_exact
    (counter rounds : Nat) (levels : List Nat)
    (hpositive : ∀ level, level ∈ levels → 0 < level)
    (suffix : List Tpl) :
    let frame := archiveFrame 2
    let base := archiveSeed counter frame
    let finalSeed := archiveTowerStack
      (archiveTowerStackIterLevels 2 levels rounds) base
    LOStepsExact
      (2 * rounds ^ 2 + (12 * counter + 4 * levels.length + 24) * rounds)
      (applyLOArguments
        (archiveActive 2 (archivePayload counter 2
          (archiveTowerStack levels base))) suffix)
      (applyLOArguments
        (archiveActive 2 (archivePayload counter 2 finalSeed))
        (archiveArchivedCounterTowerStackRunHistory counter rounds levels ++
          suffix)) := by
  induction rounds generalizing suffix with
  | zero => exact LOStepsExact.refl _
  | succ rounds ih =>
      dsimp only
      let frame := archiveFrame 2
      let base := archiveSeed counter frame
      let currentLevels := archiveTowerStackIterLevels 2 levels rounds
      let currentSeed := archiveTowerStack currentLevels base
      let nextSeed := app (tower 3) currentSeed
      have hCycle := archiveActive_archivedCounter_towerStack_cycle_lo_exact
        counter currentLevels
        (archiveTowerStackIterLevels_preserves_positive 2 levels hpositive rounds)
        (archiveArchivedCounterTowerStackRunHistory counter rounds levels ++
          suffix)
      have hCycle' :
          LOStepsExact (12 * counter + 4 * currentLevels.length + 26)
            (applyLOArguments
              (archiveActive 2 (archivePayload counter 2 currentSeed))
              (archiveArchivedCounterTowerStackRunHistory counter rounds levels ++
                suffix))
            (applyLOArguments
              (archiveActive 2 (archivePayload counter 2 nextSeed))
              (archiveArchivedCounterTowerStackTwoPhaseHistory counter
                  currentLevels ++
                archiveArchivedCounterTowerStackRunHistory counter rounds levels ++
                suffix)) := by
        simpa [frame, base, currentLevels, currentSeed, nextSeed,
          archiveArchivedCounterTowerStackTwoPhaseHistory,
          archiveArchivedCounterTowerStackAToBHistory,
          archiveArchivedCounterTowerStackBToNextAHistory,
          archivePositivePayloadCountdownHistory,
          archiveTowerStackApplicationHistory, archivePositivePayloadHistory,
          archivePayload, archiveActive, archiveFrame, archiveSeed,
          archiveTowerStackIterLevels, towerZeroIteratorTail, tower, B,
          List.append_assoc, List.cons_append] using hCycle
      have hPrevious := ih suffix
      have hPrevious' :
          LOStepsExact
            (2 * rounds ^ 2 +
              (12 * counter + 4 * levels.length + 24) * rounds)
            (applyLOArguments
              (archiveActive 2
                (archivePayload counter 2 (archiveTowerStack levels base))) suffix)
            (applyLOArguments
              (archiveActive 2 (archivePayload counter 2 currentSeed))
              (archiveArchivedCounterTowerStackRunHistory counter rounds levels ++
                suffix)) := by
        simpa [frame, base, currentLevels, currentSeed,
          archiveArchivedCounterTowerStackRunHistory,
          archiveTowerStackIterLevels, archiveTowerStack,
          archivePayload, archiveActive, archiveFrame, archiveSeed,
          List.append_assoc] using hPrevious
      have htotal := loStepsExact_trans hPrevious' hCycle'
      have hlength := archiveTowerStackIterLevels_general_length 2 levels rounds
      have hcount :
          (2 * rounds ^ 2 +
            (12 * counter + 4 * levels.length + 24) * rounds) +
              (12 * counter + 4 * currentLevels.length + 26) =
            2 * (rounds + 1) ^ 2 +
              (12 * counter + 4 * levels.length + 24) * (rounds + 1) := by
        rw [hlength]
        ring
      rw [hcount] at htotal
      simpa [frame, base, currentLevels, currentSeed, nextSeed,
        archiveArchivedCounterTowerStackRunHistory,
        archiveArchivedCounterTowerStackTwoPhaseHistory,
        archiveArchivedCounterTowerStackAToBHistory,
        archiveArchivedCounterTowerStackBToNextAHistory,
        archivePositivePayloadCountdownHistory,
        archiveTowerStackApplicationHistory, archivePositivePayloadHistory,
        archiveTowerStackIterLevels, archiveTowerStack, archivePayload,
        archiveActive, archiveFrame, archiveSeed, towerZeroIteratorTail,
        tower, B, List.append_assoc, List.cons_append, Nat.reduceAdd]
        using htotal

#print axioms archiveActive_archivedCounter_towerStack_orbit_from_levels_lo_exact

def archivePayloadTowerStackResetAHistory
    (counter resetLevel : Nat) (levels : List Nat) : List Tpl :=
  let frame := archiveFrame 2
  let base := archiveSeed resetLevel frame
  let seed := archiveTowerStack levels base
  let step := app s frame
  let tail := towerZeroIteratorTail step seed
  let zeroPayload := archivePayload 0 2 seed
  let outerSeed := app (tower 3) zeroPayload
  let outerPredecessor := app (app (tower 1) zeroPayload) outerSeed
  let pending := app (app step seed) tail
  let predecessor := archivePayload resetLevel 2 tail
  app tail predecessor :: archiveTowerStackApplicationHistory levels base tail ++
    pending :: outerSeed :: outerPredecessor ::
      archivePositivePayloadCountdownHistory 1 counter seed

/-- A payload counter can be reset to the level encoded by its archived seed,
even when its initial count differs from that level. The exact path runs the
input count down, dispatches through the stored stack, and enters the
`resetLevel` payload with the zero-tail seed. -/
theorem archiveActive_payloadCounter_towerStack_reset_A_lo_exact
    (counter resetLevel : Nat) (levels : List Nat)
    (hpositive : ∀ level, level ∈ levels → 0 < level)
    (suffix : List Tpl) :
    let frame := archiveFrame 2
    let base := archiveSeed resetLevel frame
    let seed := archiveTowerStack levels base
    let step := app s frame
    let tail := towerZeroIteratorTail step seed
    let payload := archivePayload counter 2 seed
    let zeroPayload := archivePayload 0 2 seed
    let predecessor := archivePayload resetLevel 2 tail
    let countdownHistory := archivePositivePayloadCountdownHistory 1 counter seed
    LOStepsExact (6 * counter + 2 * levels.length + 11)
      (applyLOArguments (archiveActive 2 payload) suffix)
      (applyLOArguments (archiveActive 2 predecessor)
        (archivePayloadTowerStackResetAHistory counter resetLevel levels ++
          suffix)) := by
  dsimp only
  let frame := archiveFrame 2
  let base := archiveSeed resetLevel frame
  let seed := archiveTowerStack levels base
  let step := app s frame
  let tail := towerZeroIteratorTail step seed
  let payload := archivePayload counter 2 seed
  let zeroPayload := archivePayload 0 2 seed
  let predecessor := archivePayload resetLevel 2 tail
  let countdownHistory := archivePositivePayloadCountdownHistory 1 counter seed
  have hCountdown := archiveActive_positive_payload_countdown_lo_exact
    1 counter seed suffix
  have hReset := archiveActive_zero_towerStack_archived_seed_reentry_lo_exact
    resetLevel levels hpositive (countdownHistory ++ suffix)
  have hCountdown' :
      LOStepsExact (6 * counter)
        (applyLOArguments (archiveActive 2 payload) suffix)
        (applyLOArguments (archiveActive 2 zeroPayload)
          (countdownHistory ++ suffix)) := by
    simpa [payload, zeroPayload, countdownHistory,
      archivePositivePayloadCountdownHistory,
      archivePositivePayloadHistory, archivePayload, archiveActive,
      Nat.reduceAdd] using hCountdown
  have hReset' :
      LOStepsExact (2 * levels.length + 11)
        (applyLOArguments (archiveActive 2 zeroPayload)
          (countdownHistory ++ suffix))
        (applyLOArguments (archiveActive 2 predecessor)
          (archivePayloadTowerStackResetAHistory counter resetLevel levels ++
            suffix)) := by
    simpa [frame, base, seed, step, tail, zeroPayload, predecessor,
      countdownHistory, archivePayloadTowerStackResetAHistory,
      archiveSeed, archivePayload, archiveActive, archiveFrame,
      archiveTowerStackApplicationHistory, towerZeroIteratorTail,
      archivePositivePayloadCountdownHistory, tower, B,
      List.append_assoc, List.cons_append] using hReset
  have htotal := loStepsExact_trans hCountdown' hReset'
  have hcount : 6 * counter + (2 * levels.length + 11) =
      6 * counter + 2 * levels.length + 11 := by omega
  rw [hcount] at htotal
  simpa [frame, base, seed, step, tail, payload, zeroPayload,
    predecessor, countdownHistory, archivePayloadTowerStackResetAHistory,
    archivePositivePayloadCountdownHistory, archivePositivePayloadHistory,
    archiveTowerStackApplicationHistory, archivePayload, archiveActive,
    archiveFrame, archiveSeed, archiveTowerStack, towerZeroIteratorTail,
    tower, B, List.append_assoc, List.cons_append, Nat.reduceAdd] using htotal

#print axioms archiveActive_payloadCounter_towerStack_reset_A_lo_exact

/-- One staged update sets the payload counter to the archived reset level
and adds a tower-three stack wrapper. The cost depends on both the old count
and reset level; the stack base retains the reset level, so this is not a
general read/write instruction. -/
theorem archiveActive_payloadCounter_towerStack_reset_cycle_lo_exact
    (counter resetLevel : Nat) (levels : List Nat)
    (hpositive : ∀ level, level ∈ levels → 0 < level)
    (suffix : List Tpl) :
    let frame := archiveFrame 2
    let base := archiveSeed resetLevel frame
    let seed := archiveTowerStack levels base
    let Bseed := towerZeroIteratorTail (app s frame) seed
    let nextSeed := app (tower 3) seed
    LOStepsExact (6 * counter + 6 * resetLevel + 4 * levels.length + 26)
      (applyLOArguments
        (archiveActive 2 (archivePayload counter 2 seed)) suffix)
      (applyLOArguments
        (archiveActive 2 (archivePayload resetLevel 2 nextSeed))
        (archiveArchivedCounterTowerStackBToNextAHistory resetLevel levels ++
          archivePayloadTowerStackResetAHistory counter resetLevel levels ++
          suffix)) := by
  dsimp only
  let frame := archiveFrame 2
  let base := archiveSeed resetLevel frame
  let seed := archiveTowerStack levels base
  let Bseed := towerZeroIteratorTail (app s frame) seed
  let nextSeed := app (tower 3) seed
  let aHistory := archivePayloadTowerStackResetAHistory counter resetLevel levels
  have hA := archiveActive_payloadCounter_towerStack_reset_A_lo_exact
    counter resetLevel levels hpositive suffix
  have hB := archiveActive_archivedCounter_towerStack_B_to_next_A_lo_exact
    resetLevel levels hpositive (aHistory ++ suffix)
  have hA' :
      LOStepsExact (6 * counter + 2 * levels.length + 11)
        (applyLOArguments
          (archiveActive 2 (archivePayload counter 2 seed)) suffix)
        (applyLOArguments (archiveActive 2 (archivePayload resetLevel 2 Bseed))
          (aHistory ++ suffix)) := by
    simpa [frame, base, seed, Bseed, aHistory,
      archivePayloadTowerStackResetAHistory,
      archiveTowerStackApplicationHistory,
      archivePositivePayloadCountdownHistory,
      archivePositivePayloadHistory, archivePayload, archiveActive,
      archiveFrame, archiveSeed, archiveTowerStack, towerZeroIteratorTail,
      tower, B, List.append_assoc, List.cons_append] using hA
  have hB' :
      LOStepsExact (6 * resetLevel + 2 * levels.length + 15)
        (applyLOArguments (archiveActive 2 (archivePayload resetLevel 2 Bseed))
          (aHistory ++ suffix))
        (applyLOArguments
          (archiveActive 2 (archivePayload resetLevel 2 nextSeed))
          (archiveArchivedCounterTowerStackBToNextAHistory resetLevel levels ++
            aHistory ++ suffix)) := by
    simpa [frame, base, seed, Bseed, nextSeed, aHistory,
      archiveArchivedCounterTowerStackBToNextAHistory,
      archivePayloadTowerStackResetAHistory,
      archiveTowerStackApplicationHistory,
      archivePositivePayloadCountdownHistory,
      archivePositivePayloadHistory, archivePayload, archiveActive,
      archiveFrame, archiveSeed, archiveTowerStack, towerZeroIteratorTail,
      tower, B, List.append_assoc, List.cons_append] using hB
  have htotal := loStepsExact_trans hA' hB'
  have hcount : (6 * counter + 2 * levels.length + 11) +
      (6 * resetLevel + 2 * levels.length + 15) =
        6 * counter + 6 * resetLevel + 4 * levels.length + 26 := by omega
  rw [hcount] at htotal
  simpa [List.append_assoc] using htotal

#print axioms archiveActive_payloadCounter_towerStack_reset_cycle_lo_exact

/-- After one counter-to-archived-level reset, the stack update orbit continues
for any number of rounds with the reset level held fixed. This joins the
data-dependent reset and the indexed stack recurrence while retaining the
entire reset and orbit history. -/
theorem archiveActive_payloadCounter_towerStack_reset_then_orbit_lo_exact
    (counter resetLevel rounds : Nat) (levels : List Nat)
    (hpositive : ∀ level, level ∈ levels → 0 < level)
    (suffix : List Tpl) :
    let frame := archiveFrame 2
    let base := archiveSeed resetLevel frame
    let initialSeed := archiveTowerStack levels base
    let finalSeed := archiveTowerStack
      (archiveTowerStackIterLevels 2 (3 :: levels) rounds) base
    LOStepsExact
      (6 * counter + 6 * resetLevel + 4 * levels.length + 26 +
        2 * rounds ^ 2 + (12 * resetLevel + 4 * levels.length + 28) * rounds)
      (applyLOArguments
        (archiveActive 2 (archivePayload counter 2 initialSeed)) suffix)
      (applyLOArguments
        (archiveActive 2 (archivePayload resetLevel 2 finalSeed))
        (archiveArchivedCounterTowerStackRunHistory resetLevel rounds
            (3 :: levels) ++
          archiveArchivedCounterTowerStackBToNextAHistory resetLevel levels ++
          archivePayloadTowerStackResetAHistory counter resetLevel levels ++
          suffix)) := by
  dsimp only
  let frame := archiveFrame 2
  let base := archiveSeed resetLevel frame
  let initialSeed := archiveTowerStack levels base
  let finalSeed := archiveTowerStack
    (archiveTowerStackIterLevels 2 (3 :: levels) rounds) base
  let resetHistory := archiveArchivedCounterTowerStackBToNextAHistory
      resetLevel levels ++
    archivePayloadTowerStackResetAHistory counter resetLevel levels
  have hReset := archiveActive_payloadCounter_towerStack_reset_cycle_lo_exact
    counter resetLevel levels hpositive suffix
  have hOrbit := archiveActive_archivedCounter_towerStack_orbit_from_levels_lo_exact
    resetLevel rounds (3 :: levels)
    (by
      intro level hmem
      simp only [List.mem_cons] at hmem
      rcases hmem with hhead | htail
      · omega
      · exact hpositive level htail)
    (resetHistory ++ suffix)
  have hReset' :
      LOStepsExact (6 * counter + 6 * resetLevel + 4 * levels.length + 26)
        (applyLOArguments
          (archiveActive 2 (archivePayload counter 2 initialSeed)) suffix)
        (applyLOArguments
          (archiveActive 2 (archivePayload resetLevel 2
            (archiveTowerStack (3 :: levels) base)))
          (resetHistory ++ suffix)) := by
    simpa [frame, base, initialSeed, resetHistory,
      archivePayloadTowerStackResetAHistory,
      archiveArchivedCounterTowerStackBToNextAHistory,
      archiveTowerStackApplicationHistory,
      archivePositivePayloadCountdownHistory,
      archivePositivePayloadHistory, archivePayload, archiveActive,
      archiveFrame, archiveSeed, archiveTowerStack, towerZeroIteratorTail,
      tower, B, List.append_assoc, List.cons_append, Nat.reduceAdd] using hReset
  have hOrbit' :
      LOStepsExact
        (2 * rounds ^ 2 +
          (12 * resetLevel + 4 * (3 :: levels).length + 24) * rounds)
        (applyLOArguments
          (archiveActive 2 (archivePayload resetLevel 2
            (archiveTowerStack (3 :: levels) base)))
          (resetHistory ++ suffix))
        (applyLOArguments
          (archiveActive 2 (archivePayload resetLevel 2 finalSeed))
          (archiveArchivedCounterTowerStackRunHistory resetLevel rounds
              (3 :: levels) ++ resetHistory ++ suffix)) := by
    simpa [frame, base, finalSeed, resetHistory,
      archiveArchivedCounterTowerStackRunHistory,
      archiveArchivedCounterTowerStackTwoPhaseHistory,
      archiveArchivedCounterTowerStackAToBHistory,
      archiveArchivedCounterTowerStackBToNextAHistory,
      archivePayloadTowerStackResetAHistory,
      archiveTowerStackApplicationHistory,
      archivePositivePayloadCountdownHistory,
      archivePositivePayloadHistory, archiveTowerStackIterLevels,
      archiveTowerStack, archivePayload, archiveActive, archiveFrame,
      archiveSeed, towerZeroIteratorTail, tower, B,
      List.append_assoc, List.cons_append, Nat.reduceAdd] using hOrbit
  have htotal := loStepsExact_trans hReset' hOrbit'
  have hcount :
      (6 * counter + 6 * resetLevel + 4 * levels.length + 26) +
        (2 * rounds ^ 2 +
          (12 * resetLevel + 4 * (3 :: levels).length + 24) * rounds) =
        6 * counter + 6 * resetLevel + 4 * levels.length + 26 +
          2 * rounds ^ 2 +
            (12 * resetLevel + 4 * levels.length + 28) * rounds := by
    simp only [List.length_cons]
    ring
  rw [hcount] at htotal
  simpa [frame, base, initialSeed, finalSeed, resetHistory,
    archiveArchivedCounterTowerStackRunHistory,
    archiveArchivedCounterTowerStackBToNextAHistory,
    archivePayloadTowerStackResetAHistory,
    archiveTowerStackApplicationHistory,
    archivePositivePayloadCountdownHistory,
    archivePositivePayloadHistory, archiveTowerStackIterLevels,
    archiveTowerStack, archivePayload, archiveActive, archiveFrame,
    archiveSeed, towerZeroIteratorTail, tower, B,
    List.append_assoc, List.cons_append, Nat.reduceAdd] using htotal

#print axioms archiveActive_payloadCounter_towerStack_reset_then_orbit_lo_exact

/-- From a zero-counter payload over a positive tower-stack seed, the exact
zero reentry reaches the same counter mode with the zero-iterator tail as its
seed. Its cost is `2 * length + 11`; the complete history precedes the caller
suffix. -/
theorem archiveActive_zero_towerStack_A_to_B_lo_exact
    (levels : List Nat)
    (hpositive : ∀ level, level ∈ levels → 0 < level)
    (suffix : List Tpl) :
    let frame := archiveFrame 2
    let base := archiveSeed 0 frame
    let seed := archiveTowerStack levels base
    let step := app s frame
    let tail := towerZeroIteratorTail step seed
    let payload := archivePayload 0 2 seed
    let predecessor := archivePayload 0 2 tail
    LOStepsExact (2 * levels.length + 11)
      (applyLOArguments (archiveActive 2 payload) suffix)
      (applyLOArguments (archiveActive 2 predecessor)
        (archiveZeroTowerStackAToBHistory levels ++ suffix)) := by
  dsimp only
  let frame := archiveFrame 2
  let base := archiveSeed 0 frame
  let seed := archiveTowerStack levels base
  let step := app s frame
  let tail := towerZeroIteratorTail step seed
  let payload := archivePayload 0 2 seed
  let predecessor := archivePayload 0 2 tail
  have hReset := archiveActive_zero_towerStack_archived_seed_reentry_lo_exact
    0 levels hpositive suffix
  simpa [frame, base, seed, step, tail, payload, predecessor,
    archiveZeroTowerStackAToBHistory, archiveTowerStackApplicationHistory,
    archiveSeed, archivePayload, archiveActive, archiveFrame,
    archiveTowerStack, towerZeroIteratorTail, tower, B,
    List.append_assoc, List.cons_append] using hReset

#print axioms archiveActive_zero_towerStack_A_to_B_lo_exact

/-- From the zero-counter B seed, unfold the zero iterator, relay its stored
callback, then unroll the positive tower stack. The exact B-to-next-A phase
cost is `2 * length + 15` and preserves every generated record. -/
theorem archiveActive_zero_towerStack_B_to_next_A_lo_exact
    (levels : List Nat)
    (hpositive : ∀ level, level ∈ levels → 0 < level)
    (suffix : List Tpl) :
    let frame := archiveFrame 2
    let base := archiveSeed 0 frame
    let seed := archiveTowerStack levels base
    let step := app s frame
    let Bseed := towerZeroIteratorTail step seed
    let payload := archivePayload 0 2 Bseed
    let tail := towerZeroIteratorTail step Bseed
    let zeroPayload := archivePayload 0 2 Bseed
    let outerSeed := app (tower 3) zeroPayload
    let outerPredecessor := app (app (tower 1) zeroPayload) outerSeed
    let pending := app (app step Bseed) tail
    let nextSeed := app (tower 3) seed
    let nextOuterPredecessor := app (app (tower 1) seed) nextSeed
    let predecessor := archivePayload 0 2 nextSeed
    let callback := app (app B step) seed
    LOStepsExact (2 * levels.length + 15)
      (applyLOArguments (archiveActive 2 payload) suffix)
      (applyLOArguments (archiveActive 2 predecessor)
        (archiveZeroTowerStackBToNextAHistory levels ++ suffix)) := by
  dsimp only
  let frame := archiveFrame 2
  let base := archiveSeed 0 frame
  let seed := archiveTowerStack levels base
  let step := app s frame
  let Bseed := towerZeroIteratorTail step seed
  let payload := archivePayload 0 2 Bseed
  let tail := towerZeroIteratorTail step Bseed
  let zeroPayload := archivePayload 0 2 Bseed
  let outerSeed := app (tower 3) zeroPayload
  let outerPredecessor := app (app (tower 1) zeroPayload) outerSeed
  let pending := app (app step Bseed) tail
  let nextSeed := app (tower 3) seed
  let nextOuterPredecessor := app (app (tower 1) seed) nextSeed
  let predecessor := archivePayload 0 2 nextSeed
  let callback := app (app B step) seed
  let stackHistory := archiveTowerStackApplicationHistory levels base nextSeed
  let resetSuffix := callback :: tail :: pending :: outerSeed ::
    outerPredecessor :: suffix
  have hUnfold := archiveActive_positive_zero_payload_unfold_lo_exact
    1 2 Bseed suffix
  have hPush := s_continuation_push_suffix_lo_exact frame
    (app B step) seed (tail :: pending :: outerSeed :: outerPredecessor :: suffix)
  have hActivate := archiveFrame_activate_suffix_lo_exact 2 seed callback
    (tail :: pending :: outerSeed :: outerPredecessor :: suffix)
  have hUnroll := archiveActive_towerStack_archived_seed_counter_unroll_lo_exact
    0 levels hpositive resetSuffix
  have hUnfold' :
      LOStepsExact 7
        (applyLOArguments (archiveActive 2 payload) suffix)
        (applyLOArguments (app (app Bseed tail) pending)
          (outerSeed :: outerPredecessor :: suffix)) := by
    exact hUnfold
  have hPush' :
      LOStepsExact 1
        (applyLOArguments (app (app Bseed tail) pending)
          (outerSeed :: outerPredecessor :: suffix))
        (applyLOArguments (app (app frame seed) callback)
          (tail :: pending :: outerSeed :: outerPredecessor :: suffix)) := by
    simpa [Bseed, step, callback, towerZeroIteratorTail,
      List.cons_append, List.append_assoc, applyLOArguments] using hPush
  have hActivate' :
      LOStepsExact 1
        (applyLOArguments (app (app frame seed) callback)
          (tail :: pending :: outerSeed :: outerPredecessor :: suffix))
        (applyLOArguments (archiveActive 2 seed) resetSuffix) := by
    simpa [frame, resetSuffix, archiveFrame, applyLOArguments_append,
      applyLOArguments, List.cons_append, List.append_assoc] using hActivate
  have hUnroll' :
      LOStepsExact (2 * levels.length + 6)
        (applyLOArguments (archiveActive 2 seed) resetSuffix)
        (applyLOArguments (archiveActive 2 predecessor)
          (app nextSeed predecessor :: stackHistory ++
            nextOuterPredecessor :: resetSuffix)) := by
    simpa [frame, base, seed, nextSeed, nextOuterPredecessor,
      predecessor, stackHistory, archiveSeed, archivePayload,
      archiveTowerStackApplicationHistory, archiveActive, archiveFrame,
      tower, B, List.append_assoc, List.cons_append] using hUnroll
  have htotal := loStepsExact_trans hUnfold'
    (loStepsExact_trans hPush' (loStepsExact_trans hActivate' hUnroll'))
  have hcount : 7 + (1 + (1 + (2 * levels.length + 6))) =
      2 * levels.length + 15 := by omega
  rw [hcount] at htotal
  simpa [frame, base, seed, step, Bseed, payload, tail, zeroPayload,
    outerSeed, outerPredecessor, pending, nextSeed, nextOuterPredecessor,
    predecessor, callback, stackHistory, resetSuffix,
    archiveZeroTowerStackBToNextAHistory,
    archiveTowerStackApplicationHistory, archiveSeed, archivePayload,
    archiveActive, archiveFrame, archiveTowerStack,
    towerZeroIteratorTail, tower, B, List.append_assoc, List.cons_append,
    Nat.reduceAdd] using htotal

#print axioms archiveActive_zero_towerStack_B_to_next_A_lo_exact

/-- Compose the zero-counter phases into a cycle. For stack length `r`,
the cycle costs `4r + 26` exact contractions. -/
theorem archiveActive_zero_towerStack_two_phase_cycle_lo_exact
    (levels : List Nat)
    (hpositive : ∀ level, level ∈ levels → 0 < level)
    (suffix : List Tpl) :
    let frame := archiveFrame 2
    let base := archiveSeed 0 frame
    let seed := archiveTowerStack levels base
    let nextSeed := app (tower 3) seed
    LOStepsExact (4 * levels.length + 26)
      (applyLOArguments (archiveActive 2 (archivePayload 0 2 seed)) suffix)
      (applyLOArguments (archiveActive 2 (archivePayload 0 2 nextSeed))
        (archiveZeroTowerStackTwoPhaseHistory levels ++ suffix)) := by
  dsimp only
  let frame := archiveFrame 2
  let base := archiveSeed 0 frame
  let seed := archiveTowerStack levels base
  let nextSeed := app (tower 3) seed
  let aHistory := archiveZeroTowerStackAToBHistory levels
  have hA := archiveActive_zero_towerStack_A_to_B_lo_exact
    levels hpositive suffix
  have hA' :
      LOStepsExact (2 * levels.length + 11)
        (applyLOArguments (archiveActive 2 (archivePayload 0 2 seed)) suffix)
        (applyLOArguments
          (archiveActive 2 (archivePayload 0 2
            (towerZeroIteratorTail (app s frame) seed)))
          (aHistory ++ suffix)) := by
    simpa [frame, base, seed, aHistory, archiveZeroTowerStackAToBHistory,
      archiveTowerStackApplicationHistory, archivePayload, archiveActive,
      archiveFrame, archiveSeed, archiveTowerStack, towerZeroIteratorTail,
      tower, B, List.append_assoc, List.cons_append] using hA
  have hB := archiveActive_zero_towerStack_B_to_next_A_lo_exact
    levels hpositive (aHistory ++ suffix)
  have hB' :
      LOStepsExact (2 * levels.length + 15)
        (applyLOArguments
          (archiveActive 2 (archivePayload 0 2
            (towerZeroIteratorTail (app s frame) seed)))
          (aHistory ++ suffix))
        (applyLOArguments (archiveActive 2 (archivePayload 0 2 nextSeed))
          (archiveZeroTowerStackBToNextAHistory levels ++ aHistory ++ suffix)) := by
    simpa [frame, base, seed, nextSeed, aHistory,
      archiveZeroTowerStackBToNextAHistory,
      archiveTowerStackApplicationHistory, archivePayload, archiveActive,
      archiveFrame, archiveSeed, archiveTowerStack, towerZeroIteratorTail,
      tower, B, List.append_assoc, List.cons_append] using hB
  have htotal := loStepsExact_trans hA' hB'
  have hcount : (2 * levels.length + 11) +
      (2 * levels.length + 15) = 4 * levels.length + 26 := by omega
  rw [hcount] at htotal
  simpa [frame, base, seed, nextSeed, aHistory,
    archiveZeroTowerStackTwoPhaseHistory,
    archiveZeroTowerStackAToBHistory,
    archiveZeroTowerStackBToNextAHistory,
    archiveTowerStackApplicationHistory, archivePayload, archiveActive,
    archiveFrame, archiveSeed, archiveTowerStack, towerZeroIteratorTail,
    tower, B, List.append_assoc, List.cons_append, Nat.reduceAdd] using htotal

#print axioms archiveActive_zero_towerStack_two_phase_cycle_lo_exact

/-- The zero invocation seed has the same indexed two-phase shape as the
positive seed orbit, with the count-zero payload retained throughout. Starting
from one tower-three wrapper, `rounds` cycles add `rounds` more wrappers at
exact cost `2*rounds^2 + 28*rounds`, preserving all histories and suffixes. -/
theorem archiveActive_zero_seed_two_phase_orbit_lo_exact
    (rounds : Nat) (suffix : List Tpl) :
    let frame := archiveFrame 2
    let base := archiveSeed 0 frame
    let initialSeed := archiveTowerStack [3] base
    let finalSeed := archiveTowerStack
      (archiveTowerStackIterLevels 2 [3] rounds) base
    LOStepsExact (2 * rounds ^ 2 + 28 * rounds)
      (applyLOArguments
        (archiveActive 2 (archivePayload 0 2 initialSeed)) suffix)
      (applyLOArguments
        (archiveActive 2 (archivePayload 0 2 finalSeed))
        (archiveZeroTowerStackTwoPhaseRunHistory rounds [3] ++ suffix)) := by
  induction rounds generalizing suffix with
  | zero =>
      exact LOStepsExact.refl _
  | succ rounds ih =>
      dsimp only
      let frame := archiveFrame 2
      let base := archiveSeed 0 frame
      let levels := archiveTowerStackIterLevels 2 [3] rounds
      let currentSeed := archiveTowerStack levels base
      let nextSeed := app (tower 3) currentSeed
      have hCycle := archiveActive_zero_towerStack_two_phase_cycle_lo_exact
        levels (archiveTowerStackIterLevels_initial_positive rounds)
        (archiveZeroTowerStackTwoPhaseRunHistory rounds [3] ++ suffix)
      have hCycle' :
          LOStepsExact (4 * levels.length + 26)
            (applyLOArguments
              (archiveActive 2 (archivePayload 0 2 currentSeed))
              (archiveZeroTowerStackTwoPhaseRunHistory rounds [3] ++ suffix))
            (applyLOArguments
              (archiveActive 2 (archivePayload 0 2 nextSeed))
              (archiveZeroTowerStackTwoPhaseHistory levels ++
                archiveZeroTowerStackTwoPhaseRunHistory rounds [3] ++ suffix)) := by
        simpa [frame, base, levels, currentSeed, nextSeed,
          archiveZeroTowerStackTwoPhaseHistory,
          archiveZeroTowerStackAToBHistory,
          archiveZeroTowerStackBToNextAHistory,
          archiveTowerStackApplicationHistory, archivePayload,
          archiveActive, archiveFrame, archiveSeed, archiveTowerStack,
          archiveTowerStackIterLevels, towerZeroIteratorTail, tower, B,
          List.append_assoc, List.cons_append] using hCycle
      have hPrevious := ih suffix
      have hPrevious' :
          LOStepsExact (2 * rounds ^ 2 + 28 * rounds)
            (applyLOArguments
              (archiveActive 2
                (archivePayload 0 2 (archiveTowerStack [3] base))) suffix)
            (applyLOArguments
              (archiveActive 2 (archivePayload 0 2 currentSeed))
              (archiveZeroTowerStackTwoPhaseRunHistory rounds [3] ++ suffix)) := by
        simpa [frame, base, levels, currentSeed, archiveTowerStackIterLevels,
          archiveTowerStack, archivePayload, archiveActive, archiveFrame,
          archiveSeed, tower, B, List.append_assoc] using hPrevious
      have htotal := loStepsExact_trans hPrevious' hCycle'
      have hlength := archiveTowerStackIterLevels_initial_length rounds
      have hcount :
          (2 * rounds ^ 2 + 28 * rounds) + (4 * levels.length + 26) =
            2 * (rounds + 1) ^ 2 + 28 * (rounds + 1) := by
        rw [hlength]
        ring
      rw [hcount] at htotal
      simpa [frame, base, levels, currentSeed, nextSeed,
        archiveZeroTowerStackTwoPhaseRunHistory,
        archiveZeroTowerStackTwoPhaseHistory,
        archiveZeroTowerStackAToBHistory,
        archiveZeroTowerStackBToNextAHistory,
        archiveTowerStackApplicationHistory, archiveTowerStackIterLevels,
        archiveTowerStack, archivePayload, archiveActive, archiveFrame,
        archiveSeed, towerZeroIteratorTail, tower, B,
        List.append_assoc, List.cons_append, Nat.reduceAdd] using htotal

#print axioms archiveActive_zero_seed_two_phase_orbit_lo_exact

/-- The first selected seed-tail reset closes a full 15-step route from the
zero counter boundary back to active counter mode. It is specialized to the
seed-tail family produced by the archived level-two seed; later seed shapes
still require their own closure proof. -/
theorem archiveActive_zero_seed_tail_counter_reentry_lo_exact (n : Nat)
    (suffix : List Tpl) :
    let frame := archiveFrame (n + 1)
    let step := app s frame
    let seed := archiveSeed 2 frame
    let handoffTail := towerZeroIteratorTail step seed
    let payload := archivePayload 0 (n + 1) handoffTail
    let outerSeed := app (tower (n + 2)) payload
    let outerPredecessor := app (app (tower n) payload) outerSeed
    let tail := towerZeroIteratorTail step handoffTail
    let pending := app (app step handoffTail) tail
    let updatedSeed := app (tower (n + 2)) seed
    let updatedPredecessor := archivePayload 2 (n + 1) updatedSeed
    let updatedOuterPredecessor :=
      app (app (tower n) seed) updatedSeed
    LOStepsExact 15
      (applyLOArguments (archiveActive (n + 1) payload) suffix)
      (applyLOArguments (archiveActive (n + 1) updatedPredecessor)
        (app updatedSeed updatedPredecessor :: updatedOuterPredecessor ::
          app (app B step) seed :: tail :: pending ::
            outerSeed :: outerPredecessor :: suffix)) := by
  dsimp only
  let frame := archiveFrame (n + 1)
  let step := app s frame
  let seed := archiveSeed 2 frame
  let handoffTail := towerZeroIteratorTail step seed
  let payload := archivePayload 0 (n + 1) handoffTail
  let outerSeed := app (tower (n + 2)) payload
  let outerPredecessor := app (app (tower n) payload) outerSeed
  let tail := towerZeroIteratorTail step handoffTail
  let pending := app (app step handoffTail) tail
  let updatedSeed := app (tower (n + 2)) seed
  let updatedPredecessor := archivePayload 2 (n + 1) updatedSeed
  let updatedOuterPredecessor := app (app (tower n) seed) updatedSeed
  let relaySuffix :=
    [app (app B step) seed, tail, pending, outerSeed, outerPredecessor] ++ suffix
  have hunfold := archiveActive_positive_zero_payload_unfold_lo_exact
    n (n + 1) handoffTail suffix
  have hs := s_continuation_push_suffix_lo_exact frame (app B step) seed
    (tail :: pending :: outerSeed :: outerPredecessor :: suffix)
  have hactivate := archiveFrame_activate_suffix_lo_exact (n + 1) seed
    (app (app B step) seed)
    (tail :: pending :: outerSeed :: outerPredecessor :: suffix)
  have hunfold' :
      LOStepsExact 7
        (applyLOArguments (archiveActive (n + 1) payload) suffix)
        (applyLOArguments
          (app (app handoffTail tail) pending)
          (outerSeed :: outerPredecessor :: suffix)) := by
    exact hunfold
  have hs' :
      LOStepsExact 1
        (applyLOArguments
          (app (app handoffTail tail) pending)
          (outerSeed :: outerPredecessor :: suffix))
        (applyLOArguments
          (app (app frame seed) (app (app B step) seed))
          (tail :: pending :: outerSeed :: outerPredecessor :: suffix)) := by
    exact hs
  have hactivate' :
      LOStepsExact 1
        (applyLOArguments
          (app (app frame seed) (app (app B step) seed))
          (tail :: pending :: outerSeed :: outerPredecessor :: suffix))
        (applyLOArguments (archiveActive (n + 1) seed) relaySuffix) := by
    exact hactivate
  have hunroll := archiveActive_archived_seed_counter_unroll_lo_exact n
    relaySuffix
  have htotal := loStepsExact_trans hunfold'
    (loStepsExact_trans hs' (loStepsExact_trans hactivate' hunroll))
  simpa [relaySuffix, updatedSeed, updatedPredecessor,
    updatedOuterPredecessor, applyLOArguments, List.cons_append,
    List.append_assoc, Nat.reduceAdd] using htotal

#print axioms archiveActive_zero_seed_tail_counter_reentry_lo_exact

/-- The count-one payload decrement is eleven exact selected contractions:
five zero-iterator steps, two positive-iterator steps, three dispatcher
steps, and one frame activation. All generated records and caller arguments
are retained. -/
theorem archiveActive_zero_payload_decrement_lo_exact (seed : Tpl)
    (suffix : List Tpl) :
    LOStepsExact 11
      (applyLOArguments
        (archiveActive 0 (archivePayload 1 0 seed)) suffix)
      (applyLOArguments
        (archiveActive 0 (archivePayload 0 0 seed))
        (archiveZeroPayloadHistory 0 seed ++ suffix)) := by
  let frame := archiveFrame 0
  let current := archivePayload 1 0 seed
  let predecessor := archivePayload 0 0 seed
  let outerSeed := app (tower 1) current
  let tail := towerZeroIteratorTail current outerSeed
  let outerPredecessor := app (app (tower 0) current) tail
  let selected := app (app current outerSeed) tail
  let retained := [tail, outerPredecessor, selected] ++ suffix
  have hzero := tower_zero_iterator_suffix_lo_exact current outerSeed suffix
  have hseed := archiveTower_positive_iterator_suffix_lo_exact 0 current tail
    (selected :: suffix)
  have hdispatch := archiveTower_positive_s_dispatch_suffix_lo_exact 0
    frame seed retained
  have hactivate := archiveFrame_activate_suffix_lo_exact 0 predecessor
    (app seed predecessor) retained
  have hzero' :
      LOStepsExact 5
        (applyLOArguments (archiveActive 0 current) suffix)
        (applyLOArguments (app (app outerSeed tail) selected) suffix) := by
    simpa [archiveActive, outerSeed, tail, selected, applyLOArguments] using hzero
  have hseed' :
      LOStepsExact 2
        (applyLOArguments (app (app outerSeed tail) selected) suffix)
        (applyLOArguments current
          (tail :: outerPredecessor :: selected :: suffix)) := by
    simpa [outerSeed, outerPredecessor, selected, applyLOArguments_append,
      applyLOArguments, List.cons_append, List.append_assoc] using hseed
  have hdispatch' :
      LOStepsExact 3
        (applyLOArguments current retained)
        (applyLOArguments
          (app (app frame predecessor) (app seed predecessor)) retained) := by
    simpa [archivePayload, frame, current, predecessor, retained,
      applyLOArguments_append, applyLOArguments, List.cons_append,
      List.append_assoc, tower, B] using hdispatch
  have hactivate' :
      LOStepsExact 1
        (applyLOArguments
          (app (app frame predecessor) (app seed predecessor)) retained)
        (applyLOArguments (archiveActive 0 predecessor)
          (app seed predecessor :: retained)) := by
    simpa [frame, applyLOArguments_append, applyLOArguments] using hactivate
  simpa [archivePayload, archiveZeroPayloadHistory, frame, current,
    predecessor, outerSeed, tail, outerPredecessor, selected, retained,
    archiveActive, applyLOArguments, List.append_assoc] using
      loStepsExact_trans hzero'
        (loStepsExact_trans hseed'
          (loStepsExact_trans hdispatch' hactivate'))

#print axioms archiveActive_zero_payload_decrement_lo_exact

/-- A count-one payload reaches the first B-power state in exactly 49 selected
contractions: the eleven-step decrement followed by the 38-step reset. -/
theorem archiveActive_positive_payload_to_BPower_one_lo_exact
    (suffix : List Tpl) :
    let frame := archiveFrame 0
    let firstSeed := app (tower 1) frame
    let firstTail := towerZeroIteratorTail frame firstSeed
    let firstEvent := app (app frame firstSeed) firstTail
    let firstGenerated := app (app (tower 0) frame) firstTail
    let innerStep := app s frame
    let innerTail := towerZeroIteratorTail innerStep frame
    let innerEvent := app (app innerStep frame) innerTail
    let relayValue := app B innerStep
    let innerOuterSeed := app (tower 1) innerTail
    let relayTail := towerZeroIteratorTail innerTail innerOuterSeed
    let relaySelected := app (app innerTail innerOuterSeed) relayTail
    let relayPredecessor := app (app (tower 0) innerTail) relayTail
    let payload := archivePayload 1 0 frame
    let zeroHistory := archiveZeroPayloadHistory 0 frame
    let outerSeed := app (tower 1) (archivePayload 0 0 frame)
    let outerTail := towerZeroIteratorTail (archivePayload 0 0 frame) outerSeed
    let selected := app (app (archivePayload 0 0 frame) outerSeed) outerTail
    let outerPredecessor := app (app (tower 0) (archivePayload 0 0 frame)) outerTail
    let secondTail := towerZeroIteratorTail firstTail (app (tower 1) firstTail)
    let secondEvent := app (app firstTail (app (tower 1) firstTail)) secondTail
    let secondGenerated := app (app (tower 0) firstTail) secondTail
    LOStepsExact 49
      (applyLOArguments (archiveActive 0 payload) suffix)
      (applyLOArguments (archiveActive 0 (app B frame))
        (firstSeed :: secondTail :: secondGenerated :: secondEvent ::
          firstGenerated :: firstEvent :: app relayValue frame :: relayTail ::
          relayPredecessor :: relaySelected :: innerEvent :: outerTail ::
          outerPredecessor :: selected :: zeroHistory ++ suffix)) := by
  dsimp only
  let frame := archiveFrame 0
  let payload := archivePayload 1 0 frame
  let zeroHistory := archiveZeroPayloadHistory 0 frame
  have hdecrement := archiveActive_zero_payload_decrement_lo_exact frame suffix
  have hreset := archiveActive_zero_payload_to_BPower_one_lo_exact
    (zeroHistory ++ suffix)
  simpa [frame, payload, zeroHistory, archiveActive, archivePayload,
    archiveZeroPayloadHistory, applyLOArguments, List.append_assoc] using
      loStepsExact_trans hdecrement hreset

#print axioms archiveActive_positive_payload_to_BPower_one_lo_exact

/-- The retained zero tower dispatches to its archived successor seed. -/
theorem archiveInvoke_zero_lo (x : Tpl) :
    LOSteps (archiveInvoke 0 x) (archiveZeroResidual x) := by
  have hframe := archiveInvoke_frame_lo 0 x
  have hzero := tower_zero_iterator_lo (app s x) (archiveSeed 0 x)
  exact loSteps_trans (LOSteps.next hframe (LOSteps.refl _)) hzero

/-- A positive archived tower exposes the explicit continuation while carrying
the predecessor and the archived successor seed in its residual. -/
theorem archiveInvoke_positive_lo (k : Nat) (x : Tpl) :
    LOSteps (archiveInvoke (k + 1) x) (archivePositiveResidual k x) := by
  have hframe := archiveInvoke_frame_lo (k + 1) x
  have hpositive := tower_positive_s_dispatch_lo k x (archiveSeed (k + 1) x)
  exact loSteps_trans (LOSteps.next hframe (LOSteps.refl _)) hpositive

/-- A positive archived dispatch preserves an arbitrary passive suffix,
including a second register, along the same selected LO trace. -/
theorem archiveInvoke_positive_suffix_lo (k : Nat) (x : Tpl)
    (suffix : List Tpl) :
    LOSteps
      (applyLOArguments (archiveInvoke (k + 1) x) suffix)
      (applyLOArguments (archivePositiveResidual k x) suffix) := by
  have hframe := archiveInvoke_frame_suffix_lo (k + 1) x suffix
  have hpositive := tower_positive_s_dispatch_suffix_lo k x
    (archiveSeed (k + 1) x) suffix
  simpa [archiveInvoke, archiveFrame, archivePositiveResidual, archiveSeed,
    applyLOArguments, tower, A, B] using loSteps_trans hframe hpositive

/-- An archive-frame continuation consumes the positive callback in one
additional native S contraction, opening another active tower pair. -/
theorem archivePositive_continuation_activate_lo (k n : Nat) :
    LOStep
      (archivePositiveResidual k (archiveFrame n))
      (applyLOArguments
        (archiveActive n
          (app (app (tower k) (app s (archiveFrame n)))
            (archiveSeed (k + 1) (archiveFrame n))))
        [app (archiveSeed (k + 1) (archiveFrame n))
          (app (app (tower k) (app s (archiveFrame n)))
            (archiveSeed (k + 1) (archiveFrame n)))]) := by
  let payload :=
    app (app (tower k) (app s (archiveFrame n)))
      (archiveSeed (k + 1) (archiveFrame n))
  have h := archiveFrame_activate_lo n payload
    (app (archiveSeed (k + 1) (archiveFrame n)) payload)
  simpa [archivePositiveResidual, archiveFrame, archiveSeed, archiveActive,
    applyLOArguments, payload, tower, A, B] using h

/-- The zero callback also invokes an archive-frame continuation. Its
recursive argument and both retained suffix components remain after the new
active tower pair is opened. -/
theorem archiveZeroCallback_continuation_activate_lo (n : Nat) :
    LOStep
      (archiveZeroCallbackResidual (archiveFrame n))
      (applyLOArguments
        (archiveActive n
          (app (app (tower 0) (app s (archiveFrame n)))
            (towerZeroIteratorTail (app s (archiveFrame n))
              (archiveSeed 0 (archiveFrame n)))))
        [app (towerZeroIteratorTail (app s (archiveFrame n))
            (archiveSeed 0 (archiveFrame n)))
          (app (app (tower 0) (app s (archiveFrame n)))
            (towerZeroIteratorTail (app s (archiveFrame n))
              (archiveSeed 0 (archiveFrame n)))),
          app (app (app s (archiveFrame n)) (archiveSeed 0 (archiveFrame n)))
            (towerZeroIteratorTail (app s (archiveFrame n))
              (archiveSeed 0 (archiveFrame n)))] ) := by
  let payload :=
    app (app (tower 0) (app s (archiveFrame n)))
      (towerZeroIteratorTail (app s (archiveFrame n))
        (archiveSeed 0 (archiveFrame n)))
  let recursiveArg :=
    app (towerZeroIteratorTail (app s (archiveFrame n))
      (archiveSeed 0 (archiveFrame n))) payload
  let copiedTail :=
    app (app (app s (archiveFrame n)) (archiveSeed 0 (archiveFrame n)))
      (towerZeroIteratorTail (app s (archiveFrame n))
        (archiveSeed 0 (archiveFrame n)))
  have h := archiveFrame_activate_one_trailing_lo n payload recursiveArg copiedTail
  simpa [archiveZeroCallbackResidual, archiveFrame, archiveSeed, archiveActive,
    towerZeroIteratorTail, applyLOArguments, payload, recursiveArg, copiedTail,
    tower, A, B] using h

/-- The zero residual re-enters the positive selector through its archived
successor tower and reaches the same continuation marker, retaining the
duplicated tail as an explicit trailing argument. -/
theorem archiveInvoke_zero_callback_lo (x : Tpl) :
    LOSteps (archiveInvoke 0 x) (archiveZeroCallbackResidual x) := by
  have hzero := archiveInvoke_zero_lo x
  have hcallback :
      LOSteps (archiveZeroResidual x) (archiveZeroCallbackResidual x) := by
    simpa [archiveZeroResidual, archiveZeroCallbackResidual, archiveSeed,
      towerZeroIteratorTail, applyLOArguments, tower, A, B] using
      tower_positive_s_dispatch_suffix_lo 0 x
        (towerZeroIteratorTail (app s x) (archiveSeed 0 x))
        [app (app (app s x) (archiveSeed 0 x))
          (towerZeroIteratorTail (app s x) (archiveSeed 0 x))]
  exact loSteps_trans hzero hcallback

/-- The zero dispatch and its positive-selector callback preserve any finite
suffix throughout the selected path. In particular, an independently
encoded second register can be carried outside the active counter prefix. -/
theorem archiveInvoke_zero_callback_suffix_lo (x : Tpl)
    (suffix : List Tpl) :
    LOSteps
      (applyLOArguments (archiveInvoke 0 x) suffix)
      (applyLOArguments (archiveZeroCallbackResidual x) suffix) := by
  have hframe := archiveInvoke_frame_suffix_lo 0 x suffix
  have hzero :
      LOSteps
        (applyLOArguments
          (app (app (tower 0) (app s x)) (archiveSeed 0 x)) suffix)
        (applyLOArguments (archiveZeroResidual x) suffix) := by
    simpa [archiveZeroResidual, archiveSeed, towerZeroIteratorTail,
      applyLOArguments, tower, A, B] using
      tower_zero_iterator_suffix_lo (app s x) (archiveSeed 0 x) suffix
  have hcallback :
      LOSteps (applyLOArguments (archiveZeroResidual x) suffix)
        (applyLOArguments (archiveZeroCallbackResidual x) suffix) := by
    let step := app s x
    let seed := archiveSeed 0 x
    let tail := towerZeroIteratorTail step seed
    let copiedTail := app (app step seed) tail
    have hdispatch := tower_positive_s_dispatch_suffix_lo 0 x tail
      (copiedTail :: suffix)
    simpa [archiveZeroResidual, archiveZeroCallbackResidual, archiveSeed,
      towerZeroIteratorTail, applyLOArguments_append, applyLOArguments,
      tower, A, B, step, seed, tail, copiedTail] using hdispatch
  exact loSteps_trans hframe (loSteps_trans hzero hcallback)

/-- Positive archive data reaches the active continuation while retaining the
copied successor as the first explicit argument and every caller suffix. -/
theorem archiveInvoke_positive_update_suffix_lo (k n : Nat)
    (suffix : List Tpl) :
    LOSteps
      (applyLOArguments (archiveInvoke (k + 1) (archiveFrame n)) suffix)
      (applyLOArguments
        (archiveActive n
          (app (app (tower k) (app s (archiveFrame n)))
            (archiveSeed (k + 1) (archiveFrame n))))
        (app (archiveSeed (k + 1) (archiveFrame n))
          (app (app (tower k) (app s (archiveFrame n)))
            (archiveSeed (k + 1) (archiveFrame n))) :: suffix)) := by
  have hdispatch := archiveInvoke_positive_suffix_lo k (archiveFrame n) suffix
  have hactivate := loSteps_lift_over_argument_suffix
    (archivePositive_continuation_activate_lo k n) (by
      simp [archivePositiveResidual, archiveFrame, archiveSeed, spineArgs]) suffix
  rw [applyLOArguments_append] at hactivate
  exact loSteps_trans hdispatch hactivate

/-- Exact-length form of the positive archived update. Dispatch and frame
activation take five contractions total and preserve the copied callback. -/
theorem archiveInvoke_positive_update_suffix_lo_exact (k n : Nat)
    (suffix : List Tpl) :
    LOStepsExact 5
      (applyLOArguments (archiveInvoke (k + 1) (archiveFrame n)) suffix)
      (applyLOArguments
        (archiveActive n
          (app (app (tower k) (app s (archiveFrame n)))
            (archiveSeed (k + 1) (archiveFrame n))))
        ([app (archiveSeed (k + 1) (archiveFrame n))
          (app (app (tower k) (app s (archiveFrame n)))
            (archiveSeed (k + 1) (archiveFrame n)))] ++ suffix)) := by
  have hframeStep := archiveInvoke_frame_lo (k + 1) (archiveFrame n)
  have hframeArgs :
      3 ≤ (spineArgs (archiveInvoke (k + 1) (archiveFrame n))).length := by
    simp [archiveInvoke, archiveFrame, spineArgs]
  have hframe :=
    loStep_lift_over_argument_suffix hframeStep hframeArgs suffix
  have hframeExact :=
    LOStepsExact.next hframe (LOStepsExact.refl _)
  have hdispatch := archiveTower_positive_s_dispatch_suffix_lo_exact k
    (archiveFrame n) (archiveSeed (k + 1) (archiveFrame n)) suffix
  have hdispatch' :
      LOStepsExact 3
        (applyLOArguments
          (app (app (tower (k + 1)) (app s (archiveFrame n)))
            (archiveSeed (k + 1) (archiveFrame n))) suffix)
        (applyLOArguments (archivePositiveResidual k (archiveFrame n)) suffix) := by
    simpa [archivePositiveResidual, archiveSeed, archiveFrame,
      applyLOArguments, tower, A, B] using hdispatch
  have hactivate := archivePositive_continuation_activate_lo k n
  have hactivateArgs :
      3 ≤ (spineArgs (archivePositiveResidual k (archiveFrame n))).length := by
    simp [archivePositiveResidual, archiveFrame, archiveSeed, spineArgs]
  have hactivate' :=
    loStep_lift_over_argument_suffix hactivate hactivateArgs suffix
  have hactivateExact :=
    LOStepsExact.next hactivate' (LOStepsExact.refl _)
  have htotal := loStepsExact_trans hframeExact
    (loStepsExact_trans hdispatch' hactivateExact)
  simpa [archiveInvoke, archiveFrame, archiveSeed,
    archivePositiveResidual, archiveActive, applyLOArguments,
    List.cons_append, List.append_assoc, tower, A, B,
    Nat.reduceAdd] using htotal

#print axioms archiveInvoke_positive_update_suffix_lo_exact

/-- Zero archive data takes the callback branch, opens the same active
continuation, and retains both callback registers before every caller suffix.
Together with `archiveInvoke_positive_update_suffix_lo`, this is a genuine
data-dependent branch update for the same continuation frame. -/
theorem archiveInvoke_zero_update_suffix_lo (n : Nat)
    (suffix : List Tpl) :
    LOSteps
      (applyLOArguments (archiveInvoke 0 (archiveFrame n)) suffix)
      (applyLOArguments
        (archiveActive n
          (app (app (tower 0) (app s (archiveFrame n)))
            (towerZeroIteratorTail (app s (archiveFrame n))
              (archiveSeed 0 (archiveFrame n)))))
        (app (towerZeroIteratorTail (app s (archiveFrame n))
            (archiveSeed 0 (archiveFrame n)))
          (app (app (tower 0) (app s (archiveFrame n)))
            (towerZeroIteratorTail (app s (archiveFrame n))
              (archiveSeed 0 (archiveFrame n)))) ::
          app (app (app s (archiveFrame n)) (archiveSeed 0 (archiveFrame n)))
            (towerZeroIteratorTail (app s (archiveFrame n))
              (archiveSeed 0 (archiveFrame n))) :: suffix)) := by
  have hdispatch := archiveInvoke_zero_callback_suffix_lo (archiveFrame n) suffix
  have hactivate := loSteps_lift_over_argument_suffix
    (archiveZeroCallback_continuation_activate_lo n) (by
      simp [archiveZeroCallbackResidual, archiveFrame, archiveSeed,
        towerZeroIteratorTail, spineArgs]) suffix
  rw [applyLOArguments_append] at hactivate
  exact loSteps_trans hdispatch hactivate

/-- The zero callback route has an exact nine-contraction dispatch: one
archive-frame opening, five zero-iterator contractions, and the three-step
positive selector dispatch, with the callback's copied tail retained. -/
theorem archiveInvoke_zero_callback_suffix_lo_exact (x : Tpl)
    (suffix : List Tpl) :
    LOStepsExact 9
      (applyLOArguments (archiveInvoke 0 x) suffix)
      (applyLOArguments (archiveZeroCallbackResidual x) suffix) := by
  let step := app s x
  let seed := archiveSeed 0 x
  let tail := towerZeroIteratorTail step seed
  let copiedTail := app (app step seed) tail
  have hframeStep := archiveInvoke_frame_lo 0 x
  have hframeArgs : 3 ≤ (spineArgs (archiveInvoke 0 x)).length := by
    simp [archiveInvoke, archiveFrame, spineArgs]
  have hframe := loStep_lift_over_argument_suffix
    hframeStep hframeArgs suffix
  have hframeExact := LOStepsExact.next hframe (LOStepsExact.refl _)
  have hzero := tower_zero_iterator_suffix_lo_exact step seed suffix
  have hdispatch := archiveTower_positive_s_dispatch_suffix_lo_exact 0 x tail
    (copiedTail :: suffix)
  have hdispatch' :
      LOStepsExact 3
        (applyLOArguments (archiveZeroResidual x) suffix)
        (applyLOArguments (archiveZeroCallbackResidual x) suffix) := by
    simpa [archiveZeroResidual, archiveZeroCallbackResidual, step, seed,
      tail, copiedTail, archiveSeed, towerZeroIteratorTail,
      applyLOArguments, List.append_assoc, List.cons_append,
      tower, A, B] using hdispatch
  have hzero' :
      LOStepsExact 5
        (applyLOArguments
          (app (app (tower 0) (app s x)) (archiveSeed 0 x)) suffix)
        (applyLOArguments (archiveZeroResidual x) suffix) := by
    simpa [archiveZeroResidual, step, seed, tail,
      archiveSeed, towerZeroIteratorTail] using hzero
  have hframe' :
      LOStepsExact 1
        (applyLOArguments (archiveInvoke 0 x) suffix)
        (applyLOArguments
          (app (app (tower 0) (app s x)) (archiveSeed 0 x)) suffix) := by
    simpa [archiveInvoke, archiveFrame, archiveSeed, tower, A, B] using
      hframeExact
  simpa [archiveZeroCallbackResidual, step, seed, tail,
    archiveSeed, towerZeroIteratorTail, applyLOArguments,
    List.append_assoc, tower, A, B] using
    loStepsExact_trans hframe'
      (loStepsExact_trans hzero' hdispatch')

/-- The complete zero-selector callback update takes exactly ten
contractions, including activation of the shared continuation. -/
theorem archiveInvoke_zero_update_suffix_lo_exact (n : Nat)
    (suffix : List Tpl) :
    LOStepsExact 10
      (applyLOArguments (archiveInvoke 0 (archiveFrame n)) suffix)
      (applyLOArguments
        (archiveActive n
          (app (app (tower 0) (app s (archiveFrame n)))
            (towerZeroIteratorTail (app s (archiveFrame n))
              (archiveSeed 0 (archiveFrame n)))))
        (app (towerZeroIteratorTail (app s (archiveFrame n))
            (archiveSeed 0 (archiveFrame n)))
          (app (app (tower 0) (app s (archiveFrame n)))
            (towerZeroIteratorTail (app s (archiveFrame n))
              (archiveSeed 0 (archiveFrame n)))) ::
          app (app (app s (archiveFrame n)) (archiveSeed 0 (archiveFrame n)))
            (towerZeroIteratorTail (app s (archiveFrame n))
              (archiveSeed 0 (archiveFrame n))) :: suffix)) := by
  have hcallback := archiveInvoke_zero_callback_suffix_lo_exact
    (archiveFrame n) suffix
  have hactivate := archiveZeroCallback_continuation_activate_lo n
  have hargs :
      3 ≤ (spineArgs (archiveZeroCallbackResidual (archiveFrame n))).length := by
    simp [archiveZeroCallbackResidual, archiveFrame, archiveSeed,
      towerZeroIteratorTail, spineArgs, tower, B]
  have hactivate' := loStep_lift_over_argument_suffix hactivate hargs suffix
  have hactivateExact := LOStepsExact.next hactivate' (LOStepsExact.refl _)
  simpa [archiveZeroCallbackResidual, archiveFrame, archiveSeed,
    towerZeroIteratorTail, archiveActive, applyLOArguments,
    List.cons_append, List.append_assoc, tower, A, B] using
    loStepsExact_trans hcallback hactivateExact

#print axioms archiveInvoke_zero_callback_suffix_lo_exact
#print axioms archiveInvoke_zero_update_suffix_lo_exact

/-- Appending callback lists of different lengths to one active tower pair
cannot make the resulting terms equal, regardless of the payloads or caller
suffix. This gives a syntax-level branch decoder for retained callback arity. -/
theorem archiveActive_different_callback_arity (n : Nat) (positivePayload
    zeroPayload : Tpl) (positiveArgs zeroArgs suffix : List Tpl)
    (hArity : positiveArgs.length + 1 = zeroArgs.length) :
    applyLOArguments (archiveActive n positivePayload)
        (positiveArgs ++ suffix) ≠
      applyLOArguments (archiveActive n zeroPayload) (zeroArgs ++ suffix) := by
  intro hEqual
  have hLength := congrArg (fun term => (spineArgs term).length) hEqual
  rw [archiveQueue_spineArgs_applyLOArguments,
    archiveQueue_spineArgs_applyLOArguments] at hLength
  have hCore :
      (spineArgs (archiveActive n positivePayload)).length =
        (spineArgs (archiveActive n zeroPayload)).length := by
    simp [archiveActive, spineArgs, List.length_append]
  simp only [List.length_append] at hLength
  rw [hCore] at hLength
  omega

/-- The two condition-selected updates from one continuation frame are
syntactically distinct: their active payloads may differ, but their retained
callback arities already separate the endpoints. -/
theorem archiveInvoke_update_branches_distinct (k n : Nat)
    (suffix : List Tpl) :
    applyLOArguments
        (archiveActive n
          (app (app (tower k) (app s (archiveFrame n)))
            (archiveSeed (k + 1) (archiveFrame n))))
        (app (archiveSeed (k + 1) (archiveFrame n))
          (app (app (tower k) (app s (archiveFrame n)))
            (archiveSeed (k + 1) (archiveFrame n))) :: suffix) ≠
      applyLOArguments
        (archiveActive n
          (app (app (tower 0) (app s (archiveFrame n)))
            (towerZeroIteratorTail (app s (archiveFrame n))
              (archiveSeed 0 (archiveFrame n)))))
        (app (towerZeroIteratorTail (app s (archiveFrame n))
            (archiveSeed 0 (archiveFrame n)))
          (app (app (tower 0) (app s (archiveFrame n)))
            (towerZeroIteratorTail (app s (archiveFrame n))
              (archiveSeed 0 (archiveFrame n)))) ::
          app (app (app s (archiveFrame n)) (archiveSeed 0 (archiveFrame n)))
            (towerZeroIteratorTail (app s (archiveFrame n))
              (archiveSeed 0 (archiveFrame n))) :: suffix) := by
  apply archiveActive_different_callback_arity n
    (app (app (tower k) (app s (archiveFrame n)))
      (archiveSeed (k + 1) (archiveFrame n)))
    (app (app (tower 0) (app s (archiveFrame n)))
      (towerZeroIteratorTail (app s (archiveFrame n))
        (archiveSeed 0 (archiveFrame n))))
    [app (archiveSeed (k + 1) (archiveFrame n))
      (app (app (tower k) (app s (archiveFrame n)))
        (archiveSeed (k + 1) (archiveFrame n)))]
    [app (towerZeroIteratorTail (app s (archiveFrame n))
        (archiveSeed 0 (archiveFrame n)))
        (app (app (tower 0) (app s (archiveFrame n)))
          (towerZeroIteratorTail (app s (archiveFrame n))
            (archiveSeed 0 (archiveFrame n)))),
      app (app (app s (archiveFrame n)) (archiveSeed 0 (archiveFrame n)))
        (towerZeroIteratorTail (app s (archiveFrame n))
          (archiveSeed 0 (archiveFrame n)))] suffix
  simp

/-- Data records for the common active-iterator continuation after a positive
branch. -/
def archiveInvokePositiveUpdatePayload (k n : Nat) : Tpl :=
  app (app (tower k) (app s (archiveFrame (n + 1))))
    (archiveSeed (k + 1) (archiveFrame (n + 1)))

def archiveInvokePositiveUpdateCallback (k n : Nat) : Tpl :=
  app (archiveSeed (k + 1) (archiveFrame (n + 1)))
    (archiveInvokePositiveUpdatePayload k n)

/-- Data records for the common active-iterator continuation after a zero
branch. -/
def archiveInvokeZeroUpdateTail (n : Nat) : Tpl :=
  towerZeroIteratorTail (app s (archiveFrame (n + 1)))
    (archiveSeed 0 (archiveFrame (n + 1)))

def archiveInvokeZeroUpdatePayload (n : Nat) : Tpl :=
  app (app (tower 0) (app s (archiveFrame (n + 1))))
    (archiveInvokeZeroUpdateTail n)

def archiveInvokeZeroUpdateCallback (n : Nat) : Tpl :=
  app (archiveInvokeZeroUpdateTail n) (archiveInvokeZeroUpdatePayload n)

def archiveInvokeZeroUpdateCopy (n : Nat) : Tpl :=
  app (app (app s (archiveFrame (n + 1)))
      (archiveSeed 0 (archiveFrame (n + 1))))
    (archiveInvokeZeroUpdateTail n)

/-- Output of the common positive iterator for arbitrary payload data. -/
def archiveActivePositiveIteratorOutput (n : Nat) (payload : Tpl) : Tpl :=
  app (app payload (app (tower (n + 2)) payload))
    (app (app (tower n) payload) (app (tower (n + 2)) payload))

/-- The positive branch endpoint composes with the same positive active
iterator used below the zero branch. It updates the payload and retains the
callback and caller suffix. -/
theorem archiveInvoke_positive_common_followup_suffix_lo (k n : Nat)
    (suffix : List Tpl) :
    LOSteps
      (applyLOArguments (archiveInvoke (k + 1) (archiveFrame (n + 1))) suffix)
      (applyLOArguments
        (archiveActivePositiveIteratorOutput n
          (archiveInvokePositiveUpdatePayload k n))
        (archiveInvokePositiveUpdateCallback k n :: suffix)) := by
  have hbranch := archiveInvoke_positive_update_suffix_lo k (n + 1) suffix
  have hfollow := archiveActive_positive_iterator_suffix_lo n
    (archiveInvokePositiveUpdatePayload k n)
    (archiveInvokePositiveUpdateCallback k n :: suffix)
  exact loSteps_trans
    (by simpa [archiveInvokePositiveUpdatePayload,
      archiveInvokePositiveUpdateCallback] using hbranch)
    (by simpa [archiveActivePositiveIteratorOutput,
      archiveInvokePositiveUpdatePayload,
      archiveInvokePositiveUpdateCallback] using hfollow)

/-- The zero callback also composes with that same positive active iterator.
Its two callback registers and every caller suffix survive the common update. -/
theorem archiveInvoke_zero_common_followup_suffix_lo (n : Nat)
    (suffix : List Tpl) :
    LOSteps
      (applyLOArguments (archiveInvoke 0 (archiveFrame (n + 1))) suffix)
      (applyLOArguments
        (archiveActivePositiveIteratorOutput n (archiveInvokeZeroUpdatePayload n))
        (archiveInvokeZeroUpdateCallback n :: archiveInvokeZeroUpdateCopy n ::
          suffix)) := by
  have hbranch := archiveInvoke_zero_update_suffix_lo (n + 1) suffix
  have hfollow := archiveActive_positive_iterator_suffix_lo n
    (archiveInvokeZeroUpdatePayload n)
    (archiveInvokeZeroUpdateCallback n :: archiveInvokeZeroUpdateCopy n :: suffix)
  exact loSteps_trans
    (by simpa [archiveInvokeZeroUpdateTail, archiveInvokeZeroUpdatePayload,
      archiveInvokeZeroUpdateCallback, archiveInvokeZeroUpdateCopy] using hbranch)
    (by simpa [archiveActivePositiveIteratorOutput,
      archiveInvokeZeroUpdatePayload, archiveInvokeZeroUpdateTail,
      archiveInvokeZeroUpdateCallback, archiveInvokeZeroUpdateCopy] using hfollow)

/-- The seed-call residual reached when a positive active counter is at zero.
Its pending frame callback is the second application argument. -/
def archiveActivePayloadZeroCall (m : Nat) (seed : Tpl) : Tpl :=
  let step := app s (archiveFrame (m + 1))
  let tail := towerZeroIteratorTail step seed
  app (app seed tail) (app (app step seed) tail)

/-- Two history entries emitted by the outer positive active iterator before
the zero counter hands control to its stored seed. -/
def archiveActivePayloadZeroCallPrefix (m : Nat) (seed : Tpl) : List Tpl :=
  let payload := archivePayload 0 (m + 1) seed
  let outerSeed := app (tower (m + 2)) payload
  let outerPredecessor := app (app (tower m) payload) outerSeed
  [outerSeed, outerPredecessor]

/-- A positive selector at level two initializes a unit payload counter and
its seed. The counter decrements to zero, then hands control to that seed;
the branch callback and arbitrary suffix remain in history. -/
theorem archiveInvoke_positive_seed_handoff_suffix_lo (n : Nat)
    (suffix : List Tpl) :
    let seed := archiveSeed 2 (archiveFrame (n + 1))
    LOSteps
      (applyLOArguments (archiveInvoke 2 (archiveFrame (n + 1))) suffix)
      (applyLOArguments (archiveActivePayloadZeroCall n seed)
        (archiveActivePayloadZeroCallPrefix n seed ++
          archivePositivePayloadHistory n 0 seed ++
          archiveInvokePositiveUpdateCallback 1 n :: suffix)) := by
  dsimp only
  let seed := archiveSeed 2 (archiveFrame (n + 1))
  have hbranch := archiveInvoke_positive_update_suffix_lo 1 (n + 1) suffix
  have hhandoff := archiveActive_positive_payload_decrement_to_zero_handoff_lo
    n seed (archiveInvokePositiveUpdateCallback 1 n :: suffix)
  exact loSteps_trans
    (by simpa [archiveInvokePositiveUpdatePayload, archivePayload, seed]
      using hbranch)
    (by simpa [archiveActivePayloadZeroCall,
      archiveActivePayloadZeroCallPrefix, archivePayload, seed,
      archiveInvokePositiveUpdatePayload, archiveInvokePositiveUpdateCallback,
      List.append_assoc] using hhandoff)

/-- Exact 18-contraction form of the positive branch's unit-counter handoff:
five update steps, six payload-decrement steps, and seven zero-unfold steps.
The selected seed, callback, emitted records, and caller suffix are retained. -/
theorem archiveInvoke_positive_seed_handoff_lo_exact (n : Nat)
    (suffix : List Tpl) :
    let seed := archiveSeed 2 (archiveFrame (n + 1))
    LOStepsExact 18
      (applyLOArguments (archiveInvoke 2 (archiveFrame (n + 1))) suffix)
      (applyLOArguments (archiveActivePayloadZeroCall n seed)
        (archiveActivePayloadZeroCallPrefix n seed ++
          archivePositivePayloadHistory n 0 seed ++
          archiveInvokePositiveUpdateCallback 1 n :: suffix)) := by
  dsimp only
  let seed := archiveSeed 2 (archiveFrame (n + 1))
  let callback := archiveInvokePositiveUpdateCallback 1 n
  let predecessor := archivePayload 1 (n + 1) seed
  let zeroPayload := archivePayload 0 (n + 1) seed
  let outerSeed := app (tower (n + 2)) zeroPayload
  let outerPredecessor := app (app (tower n) zeroPayload) outerSeed
  let counterHistory := archivePositivePayloadHistory n 0 seed
  have hbranch := archiveInvoke_positive_update_suffix_lo_exact 1
    (n + 1) suffix
  have hdecrement := archiveActive_positive_payload_decrement_lo_exact
    n 0 seed (callback :: suffix)
  have hunfold := archiveActive_positive_zero_payload_unfold_lo_exact
    n (n + 1) seed (counterHistory ++ callback :: suffix)
  have hbranch' :
      LOStepsExact 5
        (applyLOArguments (archiveInvoke 2 (archiveFrame (n + 1))) suffix)
        (applyLOArguments (archiveActive (n + 1) predecessor)
          (callback :: suffix)) := by
    simpa [seed, predecessor, callback, archiveInvokePositiveUpdatePayload,
      archivePayload, archiveSeed, archiveFrame, archiveActive,
      archiveInvokePositiveUpdateCallback, tower, A, B,
      applyLOArguments] using hbranch
  have hdecrement' :
      LOStepsExact 6
        (applyLOArguments (archiveActive (n + 1) predecessor)
          (callback :: suffix))
        (applyLOArguments (archiveActive (n + 1) zeroPayload)
          (counterHistory ++ callback :: suffix)) := by
    simpa [seed, predecessor, zeroPayload, callback, counterHistory,
      archivePayload, archiveActive, archivePositivePayloadHistory,
      List.append_assoc] using hdecrement
  have hunfold' :
      LOStepsExact 7
        (applyLOArguments (archiveActive (n + 1) zeroPayload)
          (counterHistory ++ callback :: suffix))
        (applyLOArguments (archiveActivePayloadZeroCall n seed)
          (outerSeed :: outerPredecessor :: counterHistory ++
            callback :: suffix)) := by
    simpa [seed, zeroPayload, outerSeed, outerPredecessor,
      archiveActivePayloadZeroCall, archivePayload, archiveFrame,
      archiveActive, List.append_assoc] using hunfold
  have htotal := loStepsExact_trans hbranch'
    (loStepsExact_trans hdecrement' hunfold')
  simpa [archiveActivePayloadZeroCallPrefix, seed, outerSeed,
    outerPredecessor, counterHistory, List.append_assoc,
    List.cons_append, applyLOArguments, Nat.reduceAdd] using htotal

#print axioms archiveInvoke_positive_seed_handoff_lo_exact

/-- The positive seed-call residual normalizes in exactly four selected
contractions to the same active payload-counter grammar. The seed is retained
as the new counter's arbitrary seed, and the pending callback plus caller
suffix remain after the emitted predecessor record. -/
theorem archiveInvoke_positive_seed_active_normalize_lo_exact (n : Nat)
    (suffix : List Tpl) :
    let frame := archiveFrame (n + 1)
    let seed := archiveSeed 2 frame
    let step := app s frame
    let tail := towerZeroIteratorTail step seed
    let pending := app (app step seed) tail
    let predecessor := archivePayload 2 (n + 1) tail
    LOStepsExact 4
      (applyLOArguments (archiveActivePayloadZeroCall n seed) suffix)
      (applyLOArguments (archiveActive (n + 1) predecessor)
        (app tail predecessor :: pending :: suffix)) := by
  dsimp only
  let frame := archiveFrame (n + 1)
  let seed := archiveSeed 2 frame
  let step := app s frame
  let tail := towerZeroIteratorTail step seed
  let pending := app (app step seed) tail
  let predecessor := archivePayload 2 (n + 1) tail
  have hdispatch := archiveTower_positive_s_dispatch_suffix_lo_exact 2
    frame tail (pending :: suffix)
  have hdispatch' :
      LOStepsExact 3
        (applyLOArguments (archiveActivePayloadZeroCall n seed) suffix)
        (applyLOArguments
          (app (app frame predecessor) (app tail predecessor))
          (pending :: suffix)) := by
    simpa [archiveActivePayloadZeroCall, archiveSeed, archivePayload,
      frame, seed, step, tail, predecessor, pending, tower, B,
      applyLOArguments, List.append_assoc] using hdispatch
  have hactivate := archiveFrame_activate_suffix_lo_exact (n + 1)
    predecessor (app tail predecessor) (pending :: suffix)
  have hactivate' :
      LOStepsExact 1
        (applyLOArguments
          (app (app frame predecessor) (app tail predecessor))
          (pending :: suffix))
        (applyLOArguments (archiveActive (n + 1) predecessor)
          (app tail predecessor :: pending :: suffix)) := by
    simpa [frame, archiveFrame, applyLOArguments_append,
      applyLOArguments, List.cons_append] using hactivate
  simpa [frame] using loStepsExact_trans hdispatch' hactivate'

#print axioms archiveInvoke_positive_seed_active_normalize_lo_exact

/-- After the positive seed call enters counter mode, two exact six-step
decrements take its count from two to zero. This composes with the four-step
normalization while carrying both the original callback and any caller
suffix. -/
theorem archiveInvoke_positive_seed_counter_round_lo_exact (n : Nat)
    (suffix : List Tpl) :
    let frame := archiveFrame (n + 1)
    let seed := archiveSeed 2 frame
    let step := app s frame
    let tail := towerZeroIteratorTail step seed
    let pending := app (app step seed) tail
    let predecessor := archivePayload 2 (n + 1) tail
    LOStepsExact 16
      (applyLOArguments (archiveActivePayloadZeroCall n seed) suffix)
      (applyLOArguments (archiveActive (n + 1)
        (archivePayload 0 (n + 1) tail))
        (archivePositivePayloadHistory n 0 tail ++
          archivePositivePayloadHistory n 1 tail ++
          app tail predecessor :: pending :: suffix)) := by
  dsimp only
  let frame := archiveFrame (n + 1)
  let seed := archiveSeed 2 frame
  let step := app s frame
  let tail := towerZeroIteratorTail step seed
  let pending := app (app step seed) tail
  let predecessor := archivePayload 2 (n + 1) tail
  let retained := app tail predecessor :: pending :: suffix
  let firstHistory := archivePositivePayloadHistory n 1 tail
  let secondHistory := archivePositivePayloadHistory n 0 tail
  have hnormalize := archiveInvoke_positive_seed_active_normalize_lo_exact n suffix
  have hdecrementOne := archiveActive_positive_payload_decrement_lo_exact
    n 1 tail retained
  have hdecrementTwo := archiveActive_positive_payload_decrement_lo_exact
    n 0 tail (firstHistory ++ retained)
  have hdecrementOne' :
      LOStepsExact 6
        (applyLOArguments (archiveActive (n + 1) predecessor) retained)
        (applyLOArguments
          (archiveActive (n + 1) (archivePayload 1 (n + 1) tail))
          (firstHistory ++ retained)) := by
    simpa [predecessor, retained, firstHistory, archivePayload,
      archiveActive, archivePositivePayloadHistory] using hdecrementOne
  have hdecrementTwo' :
      LOStepsExact 6
        (applyLOArguments
          (archiveActive (n + 1) (archivePayload 1 (n + 1) tail))
          (firstHistory ++ retained))
        (applyLOArguments
          (archiveActive (n + 1) (archivePayload 0 (n + 1) tail))
          (secondHistory ++ firstHistory ++ retained)) := by
    simpa [retained, firstHistory, secondHistory, archivePayload,
      archiveActive, archivePositivePayloadHistory] using hdecrementTwo
  have hnormalize' :
      LOStepsExact 4
        (applyLOArguments (archiveActivePayloadZeroCall n seed) suffix)
        (applyLOArguments (archiveActive (n + 1) predecessor) retained) := by
    simpa [frame, seed, step, tail, pending, predecessor, retained,
      archivePositivePayloadHistory] using hnormalize
  have htotal := loStepsExact_trans hnormalize'
    (loStepsExact_trans hdecrementOne' hdecrementTwo')
  simpa [retained, firstHistory, secondHistory, applyLOArguments,
    List.append_assoc, Nat.reduceAdd] using htotal

#print axioms archiveInvoke_positive_seed_counter_round_lo_exact

def archiveInvokePositiveSeedCounterHistory (n : Nat) : List Tpl :=
  let frame := archiveFrame (n + 1)
  let seed := archiveSeed 2 frame
  let step := app s frame
  let tail := towerZeroIteratorTail step seed
  let pending := app (app step seed) tail
  let predecessor := archivePayload 2 (n + 1) tail
  archivePositivePayloadHistory n 0 tail ++
    archivePositivePayloadHistory n 1 tail ++
    [app tail predecessor, pending]

def archiveInvokePositiveSeedResetHistory (n : Nat) : List Tpl :=
  let frame := archiveFrame (n + 1)
  let step := app s frame
  let seed := archiveSeed 2 frame
  let handoffTail := towerZeroIteratorTail step seed
  let payload := archivePayload 0 (n + 1) handoffTail
  let outerSeed := app (tower (n + 2)) payload
  let outerPredecessor := app (app (tower n) payload) outerSeed
  let tail := towerZeroIteratorTail step handoffTail
  let pending := app (app step handoffTail) tail
  let updatedSeed := app (tower (n + 2)) seed
  let updatedPredecessor := archivePayload 2 (n + 1) updatedSeed
  let updatedOuterPredecessor := app (app (tower n) seed) updatedSeed
  [app updatedSeed updatedPredecessor, updatedOuterPredecessor,
    app (app B step) seed, tail, pending, outerSeed, outerPredecessor]

/-- One fully factored positive seed-call cycle takes 31 exact contractions
from the call residual to the next active count-two payload. It normalizes in
four steps, decrements twice in twelve, and takes the specialized seed-tail
reset in fifteen. The update appends all generated records before any caller
suffix. -/
theorem archiveInvoke_positive_seed_next_counter_lo_exact (n : Nat)
    (suffix : List Tpl) :
    let frame := archiveFrame (n + 1)
    let seed := archiveSeed 2 frame
    let updatedSeed := app (tower (n + 2)) seed
    LOStepsExact 31
      (applyLOArguments (archiveActivePayloadZeroCall n seed) suffix)
      (applyLOArguments
        (archiveActive (n + 1)
          (archivePayload 2 (n + 1) updatedSeed))
        (archiveInvokePositiveSeedResetHistory n ++
          archiveInvokePositiveSeedCounterHistory n ++ suffix)) := by
  dsimp only
  let frame := archiveFrame (n + 1)
  let seed := archiveSeed 2 frame
  let handoffTail :=
    towerZeroIteratorTail (app s frame) seed
  let updatedSeed := app (tower (n + 2)) seed
  have hcountdown := archiveInvoke_positive_seed_counter_round_lo_exact n suffix
  have hreset := archiveActive_zero_seed_tail_counter_reentry_lo_exact n
    (archiveInvokePositiveSeedCounterHistory n ++ suffix)
  have hcountdown' :
      LOStepsExact 16
        (applyLOArguments (archiveActivePayloadZeroCall n seed) suffix)
        (applyLOArguments
          (archiveActive (n + 1)
            (archivePayload 0 (n + 1) handoffTail))
          (archiveInvokePositiveSeedCounterHistory n ++ suffix)) := by
    simpa [frame, seed, handoffTail, archiveInvokePositiveSeedCounterHistory,
      archivePayload, archivePositivePayloadHistory, List.append_assoc] using
        hcountdown
  have hreset' :
      LOStepsExact 15
        (applyLOArguments
          (archiveActive (n + 1)
            (archivePayload 0 (n + 1) handoffTail))
          (archiveInvokePositiveSeedCounterHistory n ++ suffix))
        (applyLOArguments
          (archiveActive (n + 1)
            (archivePayload 2 (n + 1) updatedSeed))
          (archiveInvokePositiveSeedResetHistory n ++
            archiveInvokePositiveSeedCounterHistory n ++ suffix)) := by
    simpa [frame, seed, handoffTail, updatedSeed,
      archiveInvokePositiveSeedCounterHistory,
      archiveInvokePositiveSeedResetHistory, archivePayload,
      archivePositivePayloadHistory, List.append_assoc] using hreset
  simpa [Nat.reduceAdd] using loStepsExact_trans hcountdown' hreset'

#print axioms archiveInvoke_positive_seed_next_counter_lo_exact

/-- From the same positive index-two invocation, the exact 18-step seed
handoff followed by one 31-step counter/reset cycle reaches the next active
count-two counter in 49 contractions. The complete generated history remains
before the caller suffix. -/
theorem archiveInvoke_positive_next_counter_lo_exact (n : Nat)
    (suffix : List Tpl) :
    let frame := archiveFrame (n + 1)
    let seed := archiveSeed 2 frame
    let updatedSeed := app (tower (n + 2)) seed
    let handoffHistory := archiveActivePayloadZeroCallPrefix n seed ++
      archivePositivePayloadHistory n 0 seed ++
      archiveInvokePositiveUpdateCallback 1 n :: suffix
    LOStepsExact 49
      (applyLOArguments (archiveInvoke 2 frame) suffix)
      (applyLOArguments
        (archiveActive (n + 1)
          (archivePayload 2 (n + 1) updatedSeed))
        (archiveInvokePositiveSeedResetHistory n ++
          archiveInvokePositiveSeedCounterHistory n ++ handoffHistory)) := by
  dsimp only
  let frame := archiveFrame (n + 1)
  let seed := archiveSeed 2 frame
  let updatedSeed := app (tower (n + 2)) seed
  let handoffHistory := archiveActivePayloadZeroCallPrefix n seed ++
    archivePositivePayloadHistory n 0 seed ++
    archiveInvokePositiveUpdateCallback 1 n :: suffix
  have hhandoff := archiveInvoke_positive_seed_handoff_lo_exact n suffix
  have hcycle := archiveInvoke_positive_seed_next_counter_lo_exact n
    handoffHistory
  have hhandoff' :
      LOStepsExact 18
        (applyLOArguments (archiveInvoke 2 frame) suffix)
        (applyLOArguments (archiveActivePayloadZeroCall n seed) handoffHistory) := by
    simpa [frame, seed, handoffHistory, archiveActivePayloadZeroCallPrefix,
      archivePositivePayloadHistory, archiveInvokePositiveUpdateCallback,
      archivePayload, archiveSeed, archiveFrame, List.append_assoc] using hhandoff
  have hcycle' :
      LOStepsExact 31
        (applyLOArguments (archiveActivePayloadZeroCall n seed) handoffHistory)
        (applyLOArguments
          (archiveActive (n + 1)
            (archivePayload 2 (n + 1) updatedSeed))
          (archiveInvokePositiveSeedResetHistory n ++
            archiveInvokePositiveSeedCounterHistory n ++ handoffHistory)) := by
    simpa [frame, seed, updatedSeed, handoffHistory, archivePayload,
      archiveSeed, archiveFrame, archiveActive, List.append_assoc] using hcycle
  have htotal := loStepsExact_trans hhandoff' hcycle'
  simpa [frame, seed, updatedSeed, handoffHistory,
    List.append_assoc, Nat.reduceAdd] using htotal

#print axioms archiveInvoke_positive_next_counter_lo_exact

/-- The positive invocation/update branch enters the indexed two-phase orbit
after its proved 49-step handoff. Any number of exact seed cycles then follow,
with invocation, branch, phase histories and caller suffix retained in order.
-/
theorem archiveInvoke_positive_seed_two_phase_orbit_lo_exact
    (rounds : Nat) (suffix : List Tpl) :
    let frame := archiveFrame 2
    let base := archiveSeed 2 frame
    let finalSeed := archiveTowerStack
      (archiveTowerStackIterLevels 2 [3] rounds) base
    let handoffPrefix := archiveActivePayloadZeroCallPrefix 1 base ++
      archivePositivePayloadHistory 1 0 base ++
      [archiveInvokePositiveUpdateCallback 1 1]
    let initialHistory := archiveInvokePositiveSeedResetHistory 1 ++
      archiveInvokePositiveSeedCounterHistory 1 ++ handoffPrefix
    LOStepsExact (2 * rounds ^ 2 + 52 * rounds + 49)
      (applyLOArguments (archiveInvoke 2 frame) suffix)
      (applyLOArguments
        (archiveActive 2 (archivePayload 2 2 finalSeed))
        (archiveTowerStackTwoPhaseRunHistory rounds [3] ++
          initialHistory ++ suffix)) := by
  dsimp only
  let frame := archiveFrame 2
  let base := archiveSeed 2 frame
  let finalSeed := archiveTowerStack
    (archiveTowerStackIterLevels 2 [3] rounds) base
  let handoffPrefix := archiveActivePayloadZeroCallPrefix 1 base ++
    archivePositivePayloadHistory 1 0 base ++
    [archiveInvokePositiveUpdateCallback 1 1]
  let initialHistory := archiveInvokePositiveSeedResetHistory 1 ++
    archiveInvokePositiveSeedCounterHistory 1 ++ handoffPrefix
  have hEntry := archiveInvoke_positive_next_counter_lo_exact 1 suffix
  have hOrbit := archiveActive_positive_seed_two_phase_orbit_lo_exact rounds
    (initialHistory ++ suffix)
  have hEntry' :
      LOStepsExact 49
        (applyLOArguments (archiveInvoke 2 frame) suffix)
        (applyLOArguments
          (archiveActive 2
            (archivePayload 2 2 (archiveTowerStack [3] base)))
          (initialHistory ++ suffix)) := by
    simpa [frame, base, handoffPrefix, initialHistory,
      archiveInvokePositiveSeedResetHistory,
      archiveInvokePositiveSeedCounterHistory,
      archiveActivePayloadZeroCallPrefix,
      archivePositivePayloadHistory, archiveInvokePositiveUpdateCallback,
      archivePayload, archiveActive, archiveFrame, archiveSeed,
      archiveTowerStack, towerZeroIteratorTail, tower, B,
      List.append_assoc, List.cons_append] using hEntry
  have hOrbit' :
      LOStepsExact (2 * rounds ^ 2 + 52 * rounds)
        (applyLOArguments
          (archiveActive 2
            (archivePayload 2 2 (archiveTowerStack [3] base)))
          (initialHistory ++ suffix))
        (applyLOArguments (archiveActive 2 (archivePayload 2 2 finalSeed))
          (archiveTowerStackTwoPhaseRunHistory rounds [3] ++
            initialHistory ++ suffix)) := by
    simpa [frame, base, finalSeed, initialHistory, archivePayload,
      archiveActive, archiveFrame, archiveSeed, archiveTowerStack,
      archiveTowerStackIterLevels, archiveTowerStackTwoPhaseRunHistory,
      tower, B, List.append_assoc] using hOrbit
  have htotal := loStepsExact_trans hEntry' hOrbit'
  have hcount : 49 + (2 * rounds ^ 2 + 52 * rounds) =
      2 * rounds ^ 2 + 52 * rounds + 49 := by omega
  rw [hcount] at htotal
  simpa [frame, base, finalSeed, handoffPrefix, initialHistory,
    archiveTowerStackTwoPhaseRunHistory, archivePayload, archiveActive,
    archiveFrame, archiveSeed, archiveTowerStack, archiveTowerStackIterLevels,
    archiveInvokePositiveSeedResetHistory,
    archiveInvokePositiveSeedCounterHistory,
    archiveActivePayloadZeroCallPrefix, archivePositivePayloadHistory,
    archiveInvokePositiveUpdateCallback, towerZeroIteratorTail, tower, B,
    List.append_assoc, List.cons_append, Nat.reduceAdd] using htotal

#print axioms archiveInvoke_positive_seed_two_phase_orbit_lo_exact

/-- The zero selector starts directly at a zero payload counter and hands
control to its callback seed. Its two selected data arguments and any caller
suffix survive that same seed-call residual. -/
theorem archiveInvoke_zero_seed_handoff_suffix_lo (n : Nat)
    (suffix : List Tpl) :
    let seed := archiveInvokeZeroUpdateTail n
    LOSteps
      (applyLOArguments (archiveInvoke 0 (archiveFrame (n + 1))) suffix)
      (applyLOArguments (archiveActivePayloadZeroCall n seed)
        (archiveActivePayloadZeroCallPrefix n seed ++
          archiveInvokeZeroUpdateCallback n ::
            archiveInvokeZeroUpdateCopy n :: suffix)) := by
  dsimp only
  let seed := archiveInvokeZeroUpdateTail n
  have hbranch := archiveInvoke_zero_update_suffix_lo (n + 1) suffix
  have hunfold := archiveActive_positive_zero_payload_unfold_lo n (n + 1)
    seed (archiveInvokeZeroUpdateCallback n ::
      archiveInvokeZeroUpdateCopy n :: suffix)
  exact loSteps_trans
    (by simpa [archiveInvokeZeroUpdatePayload, archiveInvokeZeroUpdateTail,
      archivePayload, seed] using hbranch)
    (by simpa [archiveActivePayloadZeroCall,
      archiveActivePayloadZeroCallPrefix, archivePayload,
      archiveInvokeZeroUpdateTail, archiveInvokeZeroUpdatePayload,
      archiveInvokeZeroUpdateCallback,
      archiveInvokeZeroUpdateCopy, seed, List.append_assoc] using hunfold)

/-- The first selected residual distinguishes zero from positive by its head:
positive exposes the supplied marker, zero exposes a closed tower head. -/
theorem archiveInvoke_head_signal (k : Nat) :
    headHole (archivePositiveResidual k (hole 0)) = some 0 ∧
      headHole (archiveZeroResidual (hole 0)) = none := by
  constructor
  · simp [archivePositiveResidual, archiveSeed, headHole]
  · simp [archiveZeroResidual, archiveSeed, towerZeroIteratorTail,
      headHole, tower, A, B]

theorem archiveInvoke_retains_marker (k : Nat) :
    0 < occurrences 0 (archivePositiveResidual k (hole 0)) ∧
      0 < occurrences 0 (archiveZeroResidual (hole 0)) := by
  constructor <;> simp [archivePositiveResidual, archiveZeroResidual,
    archiveSeed, towerZeroIteratorTail, occurrences, tower_has_no_holes]

/-- The positive callback adds exactly two applications above the supplied
continuation's left spine. -/
theorem archivePositive_residual_spineArgs (k : Nat) (x : Tpl) :
    spineArgs (archivePositiveResidual k x) =
      spineArgs x ++
        [app (app (tower k) (app s x)) (archiveSeed (k + 1) x),
          app (archiveSeed (k + 1) x)
            (app (app (tower k) (app s x)) (archiveSeed (k + 1) x))] := by
  simp [archivePositiveResidual, spineArgs, List.append_assoc]

/-- The zero callback adds three applications above the same continuation:
the predecessor, its recursive argument, and the retained suffix. -/
theorem archiveZeroCallback_residual_spineArgs (x : Tpl) :
    spineArgs (archiveZeroCallbackResidual x) =
      spineArgs x ++
        [app (app (tower 0) (app s x))
            (towerZeroIteratorTail (app s x) (archiveSeed 0 x)),
          app (towerZeroIteratorTail (app s x) (archiveSeed 0 x))
            (app (app (tower 0) (app s x))
              (towerZeroIteratorTail (app s x) (archiveSeed 0 x))),
          app (app (app s x) (archiveSeed 0 x))
            (towerZeroIteratorTail (app s x) (archiveSeed 0 x))] := by
  simp [archiveZeroCallbackResidual, archiveSeed, spineArgs, List.append_assoc]

/-- Relative spine arity structurally separates the positive callback from
the zero callback for the same continuation, even when that continuation is
itself an applied term. This is a decoder for these two residual families,
not a decoder for arbitrary reachable configurations. -/
theorem archivePositive_ne_zeroCallback (k : Nat) (x : Tpl) :
    archivePositiveResidual k x ≠ archiveZeroCallbackResidual x := by
  intro h
  have hlen := congrArg (fun t => (spineArgs t).length) h
  rw [archivePositive_residual_spineArgs, archiveZeroCallback_residual_spineArgs] at hlen
  simp at hlen

/-- One three-term record in the finite parameter-indexed snapshot schema. -/
def terminalSnapshotRecord (i : Nat) (a x : Tpl) : List Tpl :=
  let t0a := app (tower 0) a
  let t1a := app (tower 1) a
  let c := app (app (tower i) a) t1a
  let z := app t0a c
  let w := app (app x c) z
  let v := app (app x t1a) c
  [z, w, v]

/-- The candidate snapshot contains records indexed from 2 through `n-1`.
This definition formalizes the observed spine schema only; it does not assert
that the schema is reached by LO reduction or that increasing `n` is a
temporal transition. -/
def terminalSnapshotHistory : Nat → Tpl → Tpl → List Tpl
  | 0, _, _ => []
  | 1, _, _ => []
  | n + 2, a, x =>
      terminalSnapshotHistory (n + 1) a x ++ terminalSnapshotRecord (n + 1) a x

def terminalStagePrefix (a x : Tpl) : List Tpl :=
  let t0a := app (tower 0) a
  let t1a := app (tower 1) a
  let c0 := app t0a t1a
  let t1t1a := app t1a t1a
  let p5 := app t0a t1t1a
  [c0, app x c0, app t0a c0, app (app x t1a) c0,
    p5, app (app x t1t1a) p5, app (app x t1a) t1t1a]

def terminalStageSuffix (x y q cell : Tpl) : List Tpl :=
  let t0x := app (tower 0) x
  [y, app t0x cell, app (app q cell) (app t0x cell),
    app (app x y) cell, tower 0, hole 12]

def terminalSnapshotArgs (n : Nat) (a x y q cell : Tpl) : List Tpl :=
  terminalStagePrefix a x ++ terminalSnapshotHistory n a x ++
    terminalStageSuffix x y q cell

/-- Closed expression for the empirically observed parameter-indexed schema. -/
def terminalParameterSnapshot (n : Nat) (a x y q cell : Tpl) : Tpl :=
  applyLOArguments s (terminalSnapshotArgs n a x y q cell)

theorem terminalSnapshotHistory_succ (i : Nat) (a x : Tpl) (hi : 2 ≤ i) :
    terminalSnapshotHistory (i + 1) a x =
      terminalSnapshotHistory i a x ++ terminalSnapshotRecord i a x := by
  cases i with
  | zero => omega
  | succ i =>
    cases i with
    | zero => omega
    | succ i => rfl

theorem terminalSnapshotArgs_succ (i : Nat) (a x y q cell : Tpl)
    (hi : 2 ≤ i) :
    terminalSnapshotArgs (i + 1) a x y q cell =
      terminalStagePrefix a x ++ terminalSnapshotHistory i a x ++
        terminalSnapshotRecord i a x ++ terminalStageSuffix x y q cell := by
  simp [terminalSnapshotArgs, terminalSnapshotHistory_succ i a x hi,
    List.append_assoc]

theorem terminalSnapshot_spineArgs (n : Nat) (a x y q cell : Tpl) :
    spineArgs (terminalParameterSnapshot n a x y q cell) =
      terminalSnapshotArgs n a x y q cell := by
  rw [terminalParameterSnapshot, archiveQueue_spineArgs_applyLOArguments]
  simp [terminalSnapshotArgs, spineArgs]

theorem terminalSnapshot_spineArgs_succ (i : Nat) (a x y q cell : Tpl)
    (hi : 2 ≤ i) :
    spineArgs (terminalParameterSnapshot (i + 1) a x y q cell) =
      terminalStagePrefix a x ++ terminalSnapshotHistory i a x ++
        terminalSnapshotRecord i a x ++ terminalStageSuffix x y q cell := by
  rw [terminalSnapshot_spineArgs, terminalSnapshotArgs_succ i a x y q cell hi]

#print axioms archiveInvoke_frame_lo
#print axioms archiveInvoke_frame_suffix_lo
#print axioms archiveFrame_activate_lo
#print axioms archiveFrame_activate_suffix_lo
#print axioms archiveFrame_activate_one_trailing_lo
#print axioms archiveFrame_s_continuation_activate_lo
#print axioms archiveTower_positive_iterator_suffix_lo
#print axioms archiveTowerStack_frame_activate_suffix_lo
#print axioms archiveActive_positive_iterator_suffix_lo
#print axioms archiveActive_zero_iterator_suffix_lo
#print axioms archiveQueue_cell_dispatch_prefix_lo
#print axioms archiveQueue_cell_S_transition_lo
#print axioms archiveQueue_cell_B_transition_lo
#print axioms archiveQueue_tower_cell_decrement_lo
#print axioms archiveQueue_tower_countdown_lo
#print axioms archiveQueue_zero_cell_unfold_lo
#print axioms archiveQueue_zero_cell_control_handoff_lo
#print axioms archiveQueue_zero_cell_control_handoff_next_lo
#print axioms archiveQueue_B_control_post_handoff_fifteen_lo
#print axioms archiveQueue_s_spine_lo_step
#print axioms archiveQueue_control_call_s_spine_step
#print axioms archiveQueue_B_control_call_root_lo
#print axioms archiveQueue_S_control_call_spine_arity
#print axioms archiveQueue_S_control_call_not_root_redex
#print axioms archiveActive_positive_payload_decrement_lo
#print axioms applyLOArguments_suffix_left_injective
#print axioms archiveActivePositiveIteratorNext_injective
#print axioms archiveActiveZeroIteratorNext_injective
#print axioms archiveActivePositiveIteratorNext_suffix_injective
#print axioms archiveActiveZeroIteratorNext_suffix_injective
#print axioms archiveActive_positive_zero_payload_unfold_lo
#print axioms archiveActive_positive_zero_frame_handoff_lo
#print axioms archiveActive_handoff_tail_relay_lo
#print axioms archiveActive_zero_handoff_tail_relay_lo
#print axioms archiveActive_positive_frame_second_dispatch_lo
#print axioms archiveActive_positive_frame_second_dispatch_not_frame
#print axioms archiveActive_positive_frame_second_dispatch_spine_arity
#print axioms archiveActive_positive_frame_endpoint_shift_lo
#print axioms archiveActive_positive_frame_nested_endpoint_shift_lo
#print axioms archiveActive_positive_frame_two_endpoint_shifts_lo
#print axioms archiveActive_zero_endpoint_BP_four_lo
#print axioms archiveActive_zero_endpoint_BP_first_step_lo
#print axioms archiveActive_zero_endpoint_BP_second_step_lo
#print axioms archiveActive_zero_endpoint_BP_third_step_lo
#print axioms archiveActive_zero_endpoint_BP_fourth_step_lo
#print axioms archiveActive_zero_endpoint_BP_fifth_step_lo
#print axioms archiveActive_zero_endpoint_BP_sixth_step_lo
#print axioms archiveActive_zero_endpoint_BP_payload_call_exact
#print axioms archiveActive_positive_zero_two_frame_cycle_lo
#print axioms archiveActive_positive_zero_two_frame_cycle_reaches_decoded_state
#print axioms archiveActive_positive_frame_payload_step_lo
#print axioms archiveActive_positive_tower_stack_reentry_lo
#print axioms archiveActive_positive_tower_stack_iterated_lo
#print axioms archiveTowerStack_iterated_leaves
#print axioms archiveTowerStack_leaves_mono
#print axioms archiveBFrame_not_tower_stack
#print axioms archiveActive_positive_tower_stack_rounds_injective
#print axioms archiveTwoFramePositiveReentryState_injective
#print axioms archiveActive_positive_zero_two_frame_positive_reentry_lo
#print axioms archiveActive_injective
#print axioms archiveFrame_injective
#print axioms archiveTwoFrameCycleState_injective
#print axioms archiveActiveZeroIteratorNext_frame_injective
#print axioms archiveActive_zero_archiveFrame_reentry_lo
#print axioms archiveActive_zero_archiveTail_reentry_lo
#print axioms archiveActive_zero_archiveFrame_two_rounds_lo
#print axioms B_application_suffix_lo
#print axioms archiveActive_zero_BFrame_nine_lo
#print axioms archiveActive_zero_BPower_nine_lo
#print axioms archiveActive_zero_BFrame_thirteen_lo
#print axioms archiveActive_zero_BFrame_seventeen_lo
#print axioms archiveActive_zero_BFrame_eighteen_lo
#print axioms archiveActive_positive_zero_two_frame_zero_cycle_lo
#print axioms archiveActive_zero_payload_decrement_lo
#print axioms archiveActive_zero_payload_stage7_lo_exact
#print axioms archiveInvoke_zero_lo
#print axioms archiveInvoke_positive_lo
#print axioms archiveInvoke_positive_suffix_lo
#print axioms archivePositive_continuation_activate_lo
#print axioms archiveInvoke_zero_callback_lo
#print axioms archiveInvoke_zero_callback_suffix_lo
#print axioms archiveZeroCallback_continuation_activate_lo
#print axioms archiveInvoke_positive_update_suffix_lo
#print axioms archiveInvoke_zero_update_suffix_lo
#print axioms archiveActive_different_callback_arity
#print axioms archiveInvoke_update_branches_distinct
#print axioms archiveInvoke_positive_common_followup_suffix_lo
#print axioms archiveInvoke_zero_common_followup_suffix_lo
#print axioms archiveInvoke_positive_seed_handoff_suffix_lo
#print axioms archiveInvoke_zero_seed_handoff_suffix_lo

/-- Normalize the zero invocation's seed-call residual in eight exact LO
steps into the first zero-counter orbit state. The first two contractions
expose the archived level-zero seed as an active pair; the remaining six are
the empty-stack instance of the indexed archived-seed unroll. -/
theorem archiveInvoke_zero_seed_residual_normalize_lo_exact
    (suffix : List Tpl) :
    let frame := archiveFrame 2
    let step := app s frame
    let base := archiveSeed 0 frame
    let seed := towerZeroIteratorTail step base
    let tail := towerZeroIteratorTail step seed
    let pending := app (app step seed) tail
    let baseCallback := app (app B step) base
    let residualSuffix := archiveActivePayloadZeroCallPrefix 1 seed ++
      archiveInvokeZeroUpdateCallback 1 :: archiveInvokeZeroUpdateCopy 1 :: suffix
    let nextSeed := app (tower 3) base
    let predecessor := archivePayload 0 2 nextSeed
    let outerPredecessor := app (app (tower 1) base) nextSeed
    LOStepsExact 8
      (applyLOArguments (archiveActivePayloadZeroCall 1 seed) residualSuffix)
      (applyLOArguments (archiveActive 2 predecessor)
        (app nextSeed predecessor :: outerPredecessor :: baseCallback ::
          tail :: pending :: residualSuffix)) := by
  dsimp only
  let frame := archiveFrame 2
  let step := app s frame
  let base := archiveSeed 0 frame
  let seed := towerZeroIteratorTail step base
  let tail := towerZeroIteratorTail step seed
  let pending := app (app step seed) tail
  let baseCallback := app (app B step) base
  let residualSuffix := archiveActivePayloadZeroCallPrefix 1 seed ++
    archiveInvokeZeroUpdateCallback 1 :: archiveInvokeZeroUpdateCopy 1 :: suffix
  let nextSeed := app (tower 3) base
  let predecessor := archivePayload 0 2 nextSeed
  let outerPredecessor := app (app (tower 1) base) nextSeed
  have hFirstRoot :
      LOStep (app (app (app s frame) (app B step)) base)
        (app (app frame base) (app (app B step) base)) := by
    exact LOStep.root frame (app B step) base
  have hFirstArgs :
      3 ≤ (spineArgs (app (app (app s frame) (app B step)) base)).length := by
    simp [spineArgs]
  have hFirst := loStep_lift_over_argument_suffix hFirstRoot hFirstArgs
    (tail :: pending :: residualSuffix)
  have hSecondRoot :
      LOStep (app (app (app s (tower 2)) (tower 3)) base)
        (app (app (tower 2) base) (app (tower 3) base)) := by
    exact LOStep.root (tower 2) (tower 3) base
  have hSecondArgs :
      3 ≤ (spineArgs (app (app (app s (tower 2)) (tower 3)) base)).length := by
    simp [spineArgs]
  have hSecond := loStep_lift_over_argument_suffix hSecondRoot hSecondArgs
    (app (app B step) base :: tail :: pending :: residualSuffix)
  have hNormalize :
      LOStepsExact 2
        (applyLOArguments (archiveActivePayloadZeroCall 1 seed) residualSuffix)
        (applyLOArguments (archiveActive 2 base)
          (baseCallback :: tail :: pending :: residualSuffix)) := by
    have hFirst' :
        LOStep
          (applyLOArguments (archiveActivePayloadZeroCall 1 seed) residualSuffix)
          (applyLOArguments
            (app (app frame base) (app (app B step) base))
            (tail :: pending :: residualSuffix)) := by
      simpa [archiveActivePayloadZeroCall, frame, seed, tail, pending, step, base,
        archiveSeed, archiveFrame, towerZeroIteratorTail,
        applyLOArguments] using hFirst
    have hSecond' :
        LOStep
          (applyLOArguments
            (app (app frame base) (app (app B step) base))
            (tail :: pending :: residualSuffix))
          (applyLOArguments (archiveActive 2 base)
          (baseCallback :: tail :: pending :: residualSuffix)) := by
      simpa [frame, archiveFrame, archiveActive, applyLOArguments] using hSecond
    simpa using LOStepsExact.next hFirst'
      (LOStepsExact.next hSecond' (LOStepsExact.refl _))
  have hUnroll := archiveActive_towerStack_archived_seed_counter_unroll_lo_exact
    0 [] (by simp) (baseCallback :: tail :: pending :: residualSuffix)
  have hUnroll' :
      LOStepsExact 6
        (applyLOArguments (archiveActive 2 base)
          (baseCallback :: tail :: pending :: residualSuffix))
        (applyLOArguments (archiveActive 2 predecessor)
          (app nextSeed predecessor :: outerPredecessor :: baseCallback ::
            tail :: pending :: residualSuffix)) := by
    simpa [frame, base, nextSeed, predecessor, outerPredecessor,
      archiveSeed, archivePayload, archiveActive, archiveFrame,
      archiveTowerStack, archiveTowerStackApplicationHistory,
      applyLOArguments, tower, B, List.cons_append,
      List.append_assoc] using hUnroll
  have htotal := loStepsExact_trans hNormalize hUnroll'
  simpa [frame, step, base, seed, tail, pending, baseCallback, residualSuffix,
    nextSeed, predecessor, outerPredecessor, archiveActivePayloadZeroCall,
    archiveActivePayloadZeroCallPrefix, archiveInvokeZeroUpdateCallback,
    archiveInvokeZeroUpdateCopy, archiveInvokeZeroUpdateTail,
    archiveInvokeZeroUpdatePayload, archivePayload, archiveActive,
    archiveFrame, archiveSeed, archiveTowerStack,
    archiveTowerStackApplicationHistory, towerZeroIteratorTail, tower, B,
    List.append_assoc, List.cons_append, Nat.reduceAdd] using htotal

#print axioms archiveInvoke_zero_seed_residual_normalize_lo_exact

/-- Connect the zero invocation selector to the indexed count-zero orbit.
The branch's seed-call residual normalizes in eight contractions, then every
zero-counter phase cycle is covered by the indexed orbit theorem. -/
theorem archiveInvoke_zero_seed_two_phase_orbit_lo
    (rounds : Nat) (suffix : List Tpl) :
    let frame := archiveFrame 2
    let base := archiveSeed 0 frame
    let handoffSeed := archiveInvokeZeroUpdateTail 1
    let initialSeed := archiveTowerStack [3] base
    let finalSeed := archiveTowerStack
      (archiveTowerStackIterLevels 2 [3] rounds) base
    let handoffHistory := archiveActivePayloadZeroCallPrefix 1 handoffSeed ++
      archiveInvokeZeroUpdateCallback 1 :: archiveInvokeZeroUpdateCopy 1 :: suffix
    let step := app s frame
    let tail := towerZeroIteratorTail step handoffSeed
    let pending := app (app step handoffSeed) tail
    let baseCallback := app (app B step) base
    let initialPredecessor := archivePayload 0 2 initialSeed
    let outerPredecessor := app (app (tower 1) base) initialSeed
    let normalizationHistory :=
      app initialSeed initialPredecessor :: outerPredecessor :: baseCallback ::
        tail :: pending :: handoffHistory
    LOSteps
      (applyLOArguments (archiveInvoke 0 frame) suffix)
      (applyLOArguments
        (archiveActive 2 (archivePayload 0 2 finalSeed))
        (archiveZeroTowerStackTwoPhaseRunHistory rounds [3] ++
          normalizationHistory)) := by
  dsimp only
  let frame := archiveFrame 2
  let base := archiveSeed 0 frame
  let handoffSeed := archiveInvokeZeroUpdateTail 1
  let initialSeed := archiveTowerStack [3] base
  let finalSeed := archiveTowerStack
    (archiveTowerStackIterLevels 2 [3] rounds) base
  let handoffHistory := archiveActivePayloadZeroCallPrefix 1 handoffSeed ++
    archiveInvokeZeroUpdateCallback 1 :: archiveInvokeZeroUpdateCopy 1 :: suffix
  let step := app s frame
  let tail := towerZeroIteratorTail step handoffSeed
  let pending := app (app step handoffSeed) tail
  let baseCallback := app (app B step) base
  let initialPredecessor := archivePayload 0 2 initialSeed
  let outerPredecessor := app (app (tower 1) base) initialSeed
  let normalizationHistory :=
    app initialSeed initialPredecessor :: outerPredecessor :: baseCallback ::
      tail :: pending :: handoffHistory
  have hHandoff := archiveInvoke_zero_seed_handoff_suffix_lo 1 suffix
  have hNormalize := archiveInvoke_zero_seed_residual_normalize_lo_exact suffix
  have hOrbit := archiveActive_zero_seed_two_phase_orbit_lo_exact rounds
    normalizationHistory
  have hHandoff' :
      LOSteps
        (applyLOArguments (archiveInvoke 0 frame) suffix)
        (applyLOArguments
          (archiveActivePayloadZeroCall 1 handoffSeed) handoffHistory) := by
    simpa [frame, handoffSeed, handoffHistory,
      archiveInvokeZeroUpdateTail, archiveInvokeZeroUpdatePayload,
      archiveActivePayloadZeroCallPrefix, archiveInvokeZeroUpdateCallback,
      archiveInvokeZeroUpdateCopy, archiveActivePayloadZeroCall,
      archivePayload, archiveActive, archiveFrame, archiveSeed,
      towerZeroIteratorTail, tower, B, List.append_assoc,
      List.cons_append] using hHandoff
  have hNormalize' :
      LOStepsExact 8
        (applyLOArguments
          (archiveActivePayloadZeroCall 1 handoffSeed) handoffHistory)
        (applyLOArguments
          (archiveActive 2 (archivePayload 0 2 initialSeed))
          normalizationHistory) := by
    simpa [frame, base, handoffSeed, initialSeed, handoffHistory,
      normalizationHistory, step, tail, pending, baseCallback,
      initialPredecessor, outerPredecessor,
      archiveActivePayloadZeroCallPrefix, archiveInvokeZeroUpdateCallback,
      archiveInvokeZeroUpdateCopy, archiveInvokeZeroUpdateTail,
      archiveInvokeZeroUpdatePayload, archiveActivePayloadZeroCall,
      archivePayload, archiveActive, archiveFrame, archiveSeed,
      archiveTowerStack, towerZeroIteratorTail, tower, B,
      List.append_assoc, List.cons_append] using hNormalize
  have hOrbit' :
      LOStepsExact (2 * rounds ^ 2 + 28 * rounds)
        (applyLOArguments
          (archiveActive 2 (archivePayload 0 2 initialSeed))
          normalizationHistory)
        (applyLOArguments
          (archiveActive 2 (archivePayload 0 2 finalSeed))
          (archiveZeroTowerStackTwoPhaseRunHistory rounds [3] ++
            normalizationHistory)) := by
    simpa [frame, base, initialSeed, finalSeed, normalizationHistory,
      archiveZeroTowerStackTwoPhaseRunHistory,
      archiveTowerStackIterLevels, archiveTowerStack,
      archivePayload, archiveActive, archiveFrame, archiveSeed,
      tower, B, List.append_assoc] using hOrbit
  exact loSteps_trans hHandoff'
    (loSteps_trans (loStepsExact_to_loSteps hNormalize')
      (loStepsExact_to_loSteps hOrbit'))

#print axioms archiveInvoke_zero_seed_two_phase_orbit_lo
#print axioms archiveInvoke_head_signal
#print axioms archiveInvoke_retains_marker
#print axioms archivePositive_residual_spineArgs
#print axioms archiveZeroCallback_residual_spineArgs
#print axioms archivePositive_ne_zeroCallback
#print axioms terminalSnapshotHistory_succ
#print axioms terminalSnapshotArgs_succ
#print axioms terminalSnapshot_spineArgs
#print axioms terminalSnapshot_spineArgs_succ

/-- A second seed family returns from a zero payload in thirteen exact LO
steps. It is the direct `tower 3` wrapper around the archived level-two seed;
the resulting payload counter carries the zero-iterator tail as its seed. -/
theorem archiveActive_zero_nested_archive_seed_reentry_lo_exact
    (n : Nat) (suffix : List Tpl) :
    let frame := archiveFrame (n + 1)
    let base := archiveSeed 2 frame
    let seed := app (tower 3) base
    let step := app s frame
    let tail := towerZeroIteratorTail step seed
    let pending := app (app step seed) tail
    let payload := archivePayload 0 (n + 1) seed
    let outerSeed := app (tower (n + 2)) payload
    let outerPredecessor := app (app (tower n) payload) outerSeed
    let predecessor := archivePayload 2 (n + 1) tail
    let iteratorRecord := app (app (tower 2) base) tail
    LOStepsExact 13
      (applyLOArguments (archiveActive (n + 1) payload) suffix)
      (applyLOArguments (archiveActive (n + 1) predecessor)
        (app tail predecessor :: iteratorRecord :: pending ::
          outerSeed :: outerPredecessor :: suffix)) := by
  dsimp only
  let frame := archiveFrame (n + 1)
  let base := archiveSeed 2 frame
  let seed := app (tower 3) base
  let step := app s frame
  let tail := towerZeroIteratorTail step seed
  let pending := app (app step seed) tail
  let payload := archivePayload 0 (n + 1) seed
  let outerSeed := app (tower (n + 2)) payload
  let outerPredecessor := app (app (tower n) payload) outerSeed
  let predecessor := archivePayload 2 (n + 1) tail
  let iteratorRecord := app (app (tower 2) base) tail
  have hunfold := archiveActive_positive_zero_payload_unfold_lo_exact
    n (n + 1) seed suffix
  have hiterate := archiveTower_positive_iterator_suffix_lo_exact 2 base tail
    (pending :: outerSeed :: outerPredecessor :: suffix)
  have hdispatch := archiveTower_positive_s_dispatch_suffix_lo_exact 2
    frame tail (iteratorRecord :: pending :: outerSeed :: outerPredecessor :: suffix)
  have hactivate := archiveFrame_activate_suffix_lo_exact (n + 1)
    predecessor (app tail predecessor)
    (iteratorRecord :: pending :: outerSeed :: outerPredecessor :: suffix)
  have hunfold' :
      LOStepsExact 7
        (applyLOArguments (archiveActive (n + 1) payload) suffix)
        (applyLOArguments
          (app (app seed tail) pending)
          (outerSeed :: outerPredecessor :: suffix)) := by
    simpa [payload, seed, step, tail, pending, outerSeed,
      outerPredecessor, archiveActive, archivePayload,
      towerZeroIteratorTail, applyLOArguments, List.cons_append,
      List.append_assoc] using hunfold
  have hiterate' :
      LOStepsExact 2
        (applyLOArguments (app seed tail)
          (pending :: outerSeed :: outerPredecessor :: suffix))
        (applyLOArguments
          (app (app base tail) iteratorRecord)
          (pending :: outerSeed :: outerPredecessor :: suffix)) := by
    simpa [seed, base, iteratorRecord, tower, B, applyLOArguments] using hiterate
  have hdispatch' :
      LOStepsExact 3
        (applyLOArguments (app base tail)
          (iteratorRecord :: pending :: outerSeed :: outerPredecessor :: suffix))
        (applyLOArguments
          (app (app frame predecessor) (app tail predecessor))
          (iteratorRecord :: pending :: outerSeed :: outerPredecessor :: suffix)) := by
    simpa [frame, base, predecessor, iteratorRecord, archiveSeed,
      archivePayload, archiveFrame, tower, B,
      applyLOArguments] using hdispatch
  have hactivate' :
      LOStepsExact 1
        (applyLOArguments
          (app (app frame predecessor) (app tail predecessor))
          (iteratorRecord :: pending :: outerSeed :: outerPredecessor :: suffix))
        (applyLOArguments (archiveActive (n + 1) predecessor)
          (app tail predecessor :: iteratorRecord :: pending ::
            outerSeed :: outerPredecessor :: suffix)) := by
    simpa [frame, archiveFrame, applyLOArguments_append,
      applyLOArguments, List.cons_append] using hactivate
  have htotal := loStepsExact_trans hunfold'
    (loStepsExact_trans hiterate'
      (loStepsExact_trans hdispatch' hactivate'))
  simpa [frame, base, seed, step, tail, pending, payload, outerSeed,
    outerPredecessor, predecessor, iteratorRecord, List.cons_append,
    Nat.reduceAdd] using htotal

#print axioms archiveActive_zero_nested_archive_seed_reentry_lo_exact

/-- Starting at the first observed positive active counter seed, two exact
six-step decrements reach zero and the thirteen-step nested-seed return lands
back in counter mode. The complete generated history remains before any
caller suffix. -/
theorem archiveActive_positive_seed_A0_to_B0_lo_exact
    (n : Nat) (suffix : List Tpl) :
    let frame := archiveFrame (n + 1)
    let base := archiveSeed 2 frame
    let seed := app (tower 3) base
    let step := app s frame
    let tail := towerZeroIteratorTail step seed
    let payload := archivePayload 2 (n + 1) seed
    let zeroPayload := archivePayload 0 (n + 1) seed
    let outerSeed := app (tower (n + 2)) zeroPayload
    let outerPredecessor := app (app (tower n) zeroPayload) outerSeed
    let pending := app (app step seed) tail
    let iteratorRecord := app (app (tower 2) base) tail
    LOStepsExact 25
      (applyLOArguments (archiveActive (n + 1) payload) suffix)
      (applyLOArguments (archiveActive (n + 1)
        (archivePayload 2 (n + 1) tail))
        (app tail (archivePayload 2 (n + 1) tail) :: iteratorRecord ::
          pending :: outerSeed :: outerPredecessor ::
          archivePositivePayloadHistory n 0 seed ++
          archivePositivePayloadHistory n 1 seed ++ suffix)) := by
  dsimp only
  let frame := archiveFrame (n + 1)
  let base := archiveSeed 2 frame
  let seed := app (tower 3) base
  let step := app s frame
  let tail := towerZeroIteratorTail step seed
  let payload := archivePayload 2 (n + 1) seed
  let zeroPayload := archivePayload 0 (n + 1) seed
  let outerSeed := app (tower (n + 2)) zeroPayload
  let outerPredecessor := app (app (tower n) zeroPayload) outerSeed
  let pending := app (app step seed) tail
  let iteratorRecord := app (app (tower 2) base) tail
  let middlePayload := archivePayload 1 (n + 1) seed
  let firstHistory := archivePositivePayloadHistory n 1 seed
  let secondHistory := archivePositivePayloadHistory n 0 seed
  have hfirst := archiveActive_positive_payload_decrement_lo_exact
    n 1 seed suffix
  have hsecond := archiveActive_positive_payload_decrement_lo_exact
    n 0 seed (firstHistory ++ suffix)
  have hreset := archiveActive_zero_nested_archive_seed_reentry_lo_exact
    n (secondHistory ++ firstHistory ++ suffix)
  have hfirst' :
      LOStepsExact 6
        (applyLOArguments (archiveActive (n + 1) payload) suffix)
        (applyLOArguments (archiveActive (n + 1) middlePayload)
          (firstHistory ++ suffix)) := by
    simpa [payload, middlePayload, seed, archivePayload, archiveActive,
      firstHistory, archivePositivePayloadHistory] using hfirst
  have hsecond' :
      LOStepsExact 6
        (applyLOArguments (archiveActive (n + 1) middlePayload)
          (firstHistory ++ suffix))
        (applyLOArguments (archiveActive (n + 1) zeroPayload)
          (secondHistory ++ firstHistory ++ suffix)) := by
    simpa [middlePayload, zeroPayload, seed, archivePayload, archiveActive,
      firstHistory, secondHistory, archivePositivePayloadHistory] using hsecond
  have hreset' :
      LOStepsExact 13
        (applyLOArguments (archiveActive (n + 1) zeroPayload)
          (secondHistory ++ firstHistory ++ suffix))
        (applyLOArguments
          (archiveActive (n + 1) (archivePayload 2 (n + 1) tail))
          (app tail (archivePayload 2 (n + 1) tail) :: iteratorRecord ::
            pending :: outerSeed ::
            outerPredecessor :: secondHistory ++ firstHistory ++ suffix)) := by
    simpa [frame, base, seed, step, tail, pending, payload, zeroPayload,
      outerSeed, outerPredecessor, iteratorRecord, secondHistory,
      firstHistory, archivePayload, archivePositivePayloadHistory,
      archiveActive, List.append_assoc, List.cons_append] using hreset
  have htotal := loStepsExact_trans hfirst'
    (loStepsExact_trans hsecond' hreset')
  simpa [frame, base, seed, step, tail, payload, zeroPayload, outerSeed,
    outerPredecessor, pending, iteratorRecord, firstHistory, secondHistory,
    archivePositivePayloadHistory, List.append_assoc, List.cons_append,
    Nat.reduceAdd] using htotal

#print axioms archiveActive_positive_seed_A0_to_B0_lo_exact

/-- A seed that wraps the archived level-two seed one additional time takes
eight exact selected contractions to its next level-two counter. The proof
factors the two outer iterator steps, two nested-seed iterator steps, the
three-step archived dispatch, and frame activation. -/
theorem archiveActive_tower3_archived_seed_counter_unroll_lo_exact
    (n : Nat) (suffix : List Tpl) :
    let frame := archiveFrame (n + 1)
    let base := archiveSeed 2 frame
    let seed := app (tower 3) base
    let outerSeed := app (tower (n + 2)) seed
    let outerPredecessor := app (app (tower n) seed) outerSeed
    let nestedRecord := app (app (tower 2) base) outerSeed
    let predecessor := archivePayload 2 (n + 1) outerSeed
    LOStepsExact 8
      (applyLOArguments (archiveActive (n + 1) seed) suffix)
      (applyLOArguments (archiveActive (n + 1) predecessor)
        (app outerSeed predecessor :: nestedRecord ::
          outerPredecessor :: suffix)) := by
  dsimp only
  let frame := archiveFrame (n + 1)
  let base := archiveSeed 2 frame
  let seed := app (tower 3) base
  let outerSeed := app (tower (n + 2)) seed
  let outerPredecessor := app (app (tower n) seed) outerSeed
  let nestedRecord := app (app (tower 2) base) outerSeed
  let predecessor := archivePayload 2 (n + 1) outerSeed
  have hOuter := archiveTower_positive_iterator_suffix_lo_exact n seed
    outerSeed suffix
  have hOuter' :
      LOStepsExact 2
        (applyLOArguments (archiveActive (n + 1) seed) suffix)
        (applyLOArguments (app (app seed outerSeed) outerPredecessor) suffix) := by
    simpa [archiveActive, applyLOArguments] using hOuter
  have hNested := archiveTower_positive_iterator_suffix_lo_exact 2 base
    outerSeed (outerPredecessor :: suffix)
  have hNested' :
      LOStepsExact 2
        (applyLOArguments (app (app seed outerSeed) outerPredecessor) suffix)
        (applyLOArguments
          (app (app base outerSeed) nestedRecord)
          (outerPredecessor :: suffix)) := by
    simpa [seed, nestedRecord, tower, B, applyLOArguments,
      List.cons_append] using hNested
  have hDispatch := archiveTower_positive_s_dispatch_suffix_lo_exact 2
    frame outerSeed (nestedRecord :: outerPredecessor :: suffix)
  have hDispatch' :
      LOStepsExact 3
        (applyLOArguments
          (app (app base outerSeed) nestedRecord)
          (outerPredecessor :: suffix))
        (applyLOArguments
          (app (app frame predecessor) (app outerSeed predecessor))
          (nestedRecord :: outerPredecessor :: suffix)) := by
    simpa [base, predecessor, archiveSeed, archivePayload, frame,
      archiveFrame, tower, B, applyLOArguments, List.cons_append] using hDispatch
  have hActivate := archiveFrame_activate_suffix_lo_exact (n + 1)
    predecessor (app outerSeed predecessor)
    (nestedRecord :: outerPredecessor :: suffix)
  have hActivate' :
      LOStepsExact 1
        (applyLOArguments
          (app (app frame predecessor) (app outerSeed predecessor))
          (nestedRecord :: outerPredecessor :: suffix))
        (applyLOArguments (archiveActive (n + 1) predecessor)
          (app outerSeed predecessor :: nestedRecord ::
            outerPredecessor :: suffix)) := by
    simpa [frame, archiveFrame, applyLOArguments_append,
      applyLOArguments, List.cons_append, List.append_assoc] using hActivate
  have hTotal := loStepsExact_trans hOuter'
    (loStepsExact_trans hNested'
      (loStepsExact_trans hDispatch' hActivate'))
  simpa [frame, base, seed, outerSeed, outerPredecessor,
    nestedRecord, predecessor, archiveActive, archivePayload,
    archiveSeed, archiveFrame, tower, B, applyLOArguments,
    List.cons_append, List.append_assoc, Nat.reduceAdd] using hTotal

#print axioms archiveActive_tower3_archived_seed_counter_unroll_lo_exact

/-- The zero payload carrying the first B-phase seed returns to the next
counter seed in seventeen exact LO contractions: the generic seven-step zero
unfold, one S continuation, frame activation, and the eight-step nested-seed
counter unroll. All generated records precede an arbitrary caller suffix. -/
theorem archiveActive_zero_B0_to_A1_reentry_lo_exact
    (n : Nat) (suffix : List Tpl) :
    let frame := archiveFrame (n + 1)
    let base := archiveSeed 2 frame
    let A0 := app (tower 3) base
    let step := app s frame
    let B0 := app (app step (app B step)) A0
    let tail := towerZeroIteratorTail step B0
    let payload := archivePayload 0 (n + 1) B0
    let outerSeed := app (tower (n + 2)) payload
    let outerPredecessor := app (app (tower n) payload) outerSeed
    let pending := app (app step B0) tail
    let nextSeed := app (tower (n + 2)) A0
    let nextOuterPredecessor := app (app (tower n) A0) nextSeed
    let nestedRecord := app (app (tower 2) base) nextSeed
    let predecessor := archivePayload 2 (n + 1) nextSeed
    let callback := app (app B step) A0
    LOStepsExact 17
      (applyLOArguments (archiveActive (n + 1) payload) suffix)
      (applyLOArguments (archiveActive (n + 1) predecessor)
        (app nextSeed predecessor :: nestedRecord ::
          nextOuterPredecessor :: callback :: tail :: pending ::
          outerSeed :: outerPredecessor :: suffix)) := by
  dsimp only
  let frame := archiveFrame (n + 1)
  let base := archiveSeed 2 frame
  let A0 := app (tower 3) base
  let step := app s frame
  let B0 := app (app step (app B step)) A0
  let tail := towerZeroIteratorTail step B0
  let payload := archivePayload 0 (n + 1) B0
  let outerSeed := app (tower (n + 2)) payload
  let outerPredecessor := app (app (tower n) payload) outerSeed
  let pending := app (app step B0) tail
  let nextSeed := app (tower (n + 2)) A0
  let nextOuterPredecessor := app (app (tower n) A0) nextSeed
  let nestedRecord := app (app (tower 2) base) nextSeed
  let predecessor := archivePayload 2 (n + 1) nextSeed
  let callback := app (app B step) A0
  have hUnfold := archiveActive_positive_zero_payload_unfold_lo_exact
    n (n + 1) B0 suffix
  have hUnfold' :
      LOStepsExact 7
        (applyLOArguments (archiveActive (n + 1) payload) suffix)
        (applyLOArguments (app (app B0 tail) pending)
          (outerSeed :: outerPredecessor :: suffix)) := by
    simpa [payload, B0, step, tail, pending, outerSeed,
      outerPredecessor, archiveActive, archivePayload, towerZeroIteratorTail,
      applyLOArguments, List.cons_append, List.append_assoc, tower, B] using hUnfold
  have hPush := s_continuation_push_suffix_lo_exact frame
    (app B step) A0 (tail :: pending :: outerSeed :: outerPredecessor :: suffix)
  have hPush' :
      LOStepsExact 1
        (applyLOArguments (app (app B0 tail) pending)
          (outerSeed :: outerPredecessor :: suffix))
        (applyLOArguments (app (app frame A0) callback)
          (tail :: pending :: outerSeed :: outerPredecessor :: suffix)) := by
    simpa [B0, step, callback, applyLOArguments, List.cons_append,
      List.append_assoc] using hPush
  have hActivate := archiveFrame_activate_suffix_lo_exact (n + 1)
    A0 callback (tail :: pending :: outerSeed :: outerPredecessor :: suffix)
  have hActivate' :
      LOStepsExact 1
        (applyLOArguments (app (app frame A0) callback)
          (tail :: pending :: outerSeed :: outerPredecessor :: suffix))
        (applyLOArguments (archiveActive (n + 1) A0)
          (callback :: tail :: pending :: outerSeed :: outerPredecessor :: suffix)) := by
    simpa [frame, archiveFrame, applyLOArguments_append,
      applyLOArguments, List.cons_append] using hActivate
  have hUnroll := archiveActive_tower3_archived_seed_counter_unroll_lo_exact
    n (callback :: tail :: pending :: outerSeed :: outerPredecessor :: suffix)
  have hTotal := loStepsExact_trans hUnfold'
    (loStepsExact_trans hPush'
      (loStepsExact_trans hActivate' hUnroll))
  simpa [frame, base, A0, step, B0, tail, payload, outerSeed,
    outerPredecessor, pending, nextSeed, nextOuterPredecessor,
    nestedRecord, predecessor, callback, archiveSeed, archivePayload,
    archiveActive, towerZeroIteratorTail, archiveFrame, tower, B,
    applyLOArguments, List.cons_append, List.append_assoc, Nat.reduceAdd] using hTotal

#print axioms archiveActive_zero_B0_to_A1_reentry_lo_exact

/-- Starting at the first B-phase count-two counter, two exact decrements
followed by its seventeen-step nested-seed reentry reach the first A-phase
counter in 29 contractions. Generated history remains before the caller
suffix. -/
theorem archiveActive_positive_seed_B0_to_A1_lo_exact
    (n : Nat) (suffix : List Tpl) :
    let frame := archiveFrame (n + 1)
    let base := archiveSeed 2 frame
    let A0 := app (tower 3) base
    let step := app s frame
    let B0 := app (app step (app B step)) A0
    let payload := archivePayload 2 (n + 1) B0
    let middlePayload := archivePayload 1 (n + 1) B0
    let zeroPayload := archivePayload 0 (n + 1) B0
    let tail := towerZeroIteratorTail step B0
    let outerSeed := app (tower (n + 2)) zeroPayload
    let outerPredecessor := app (app (tower n) zeroPayload) outerSeed
    let pending := app (app step B0) tail
    let nextSeed := app (tower (n + 2)) A0
    let nextOuterPredecessor := app (app (tower n) A0) nextSeed
    let nestedRecord := app (app (tower 2) base) nextSeed
    let predecessor := archivePayload 2 (n + 1) nextSeed
    let callback := app (app B step) A0
    let firstHistory := archivePositivePayloadHistory n 1 B0
    let secondHistory := archivePositivePayloadHistory n 0 B0
    LOStepsExact 29
      (applyLOArguments (archiveActive (n + 1) payload) suffix)
      (applyLOArguments (archiveActive (n + 1) predecessor)
        (app nextSeed predecessor :: nestedRecord ::
          nextOuterPredecessor :: callback :: tail :: pending ::
          outerSeed :: outerPredecessor :: secondHistory ++
          firstHistory ++ suffix)) := by
  dsimp only
  let frame := archiveFrame (n + 1)
  let base := archiveSeed 2 frame
  let A0 := app (tower 3) base
  let step := app s frame
  let B0 := app (app step (app B step)) A0
  let payload := archivePayload 2 (n + 1) B0
  let middlePayload := archivePayload 1 (n + 1) B0
  let zeroPayload := archivePayload 0 (n + 1) B0
  let tail := towerZeroIteratorTail step B0
  let outerSeed := app (tower (n + 2)) zeroPayload
  let outerPredecessor := app (app (tower n) zeroPayload) outerSeed
  let pending := app (app step B0) tail
  let nextSeed := app (tower (n + 2)) A0
  let nextOuterPredecessor := app (app (tower n) A0) nextSeed
  let nestedRecord := app (app (tower 2) base) nextSeed
  let predecessor := archivePayload 2 (n + 1) nextSeed
  let callback := app (app B step) A0
  let firstHistory := archivePositivePayloadHistory n 1 B0
  let secondHistory := archivePositivePayloadHistory n 0 B0
  have hFirst := archiveActive_positive_payload_decrement_lo_exact
    n 1 B0 suffix
  have hSecond := archiveActive_positive_payload_decrement_lo_exact
    n 0 B0 (firstHistory ++ suffix)
  have hReset := archiveActive_zero_B0_to_A1_reentry_lo_exact n
    (secondHistory ++ firstHistory ++ suffix)
  have hFirst' :
      LOStepsExact 6
        (applyLOArguments (archiveActive (n + 1) payload) suffix)
        (applyLOArguments (archiveActive (n + 1) middlePayload)
          (firstHistory ++ suffix)) := by
    simpa [payload, middlePayload, archivePayload, archiveActive,
      firstHistory, archivePositivePayloadHistory] using hFirst
  have hSecond' :
      LOStepsExact 6
        (applyLOArguments (archiveActive (n + 1) middlePayload)
          (firstHistory ++ suffix))
        (applyLOArguments (archiveActive (n + 1) zeroPayload)
          (secondHistory ++ firstHistory ++ suffix)) := by
    simpa [middlePayload, zeroPayload, archivePayload, archiveActive,
      firstHistory, secondHistory, archivePositivePayloadHistory] using hSecond
  have hReset' :
      LOStepsExact 17
        (applyLOArguments (archiveActive (n + 1) zeroPayload)
          (secondHistory ++ firstHistory ++ suffix))
        (applyLOArguments (archiveActive (n + 1) predecessor)
          (app nextSeed predecessor :: nestedRecord :: nextOuterPredecessor ::
            callback :: tail :: pending :: outerSeed :: outerPredecessor ::
            secondHistory ++ firstHistory ++ suffix)) := by
    simpa [frame, base, A0, step, B0, tail, pending, payload,
      zeroPayload, outerSeed, outerPredecessor, nextSeed,
      nextOuterPredecessor, nestedRecord, predecessor, callback,
      secondHistory, firstHistory, archiveSeed, archivePayload,
      archivePositivePayloadHistory, archiveActive, archiveFrame,
      towerZeroIteratorTail, tower, B, List.append_assoc, List.cons_append] using hReset
  have hTotal := loStepsExact_trans hFirst'
    (loStepsExact_trans hSecond' hReset')
  simpa [frame, base, A0, step, B0, payload, middlePayload,
    zeroPayload, tail, outerSeed, outerPredecessor, pending,
    nextSeed, nextOuterPredecessor, nestedRecord, predecessor,
    callback, firstHistory, secondHistory, archiveSeed, archivePayload,
    archivePositivePayloadHistory, archiveActive, archiveFrame,
    towerZeroIteratorTail, tower, B, List.append_assoc, List.cons_append,
    Nat.reduceAdd] using hTotal

#print axioms archiveActive_positive_seed_B0_to_A1_lo_exact

/-- Compose the two proved base phases into one exact 54-contraction return
from the first A-seed counter to the next A-seed counter. Both phase histories
remain ahead of the arbitrary caller suffix. -/
theorem archiveActive_positive_seed_A0_to_A1_lo_exact
    (n : Nat) (suffix : List Tpl) :
    let frame := archiveFrame (n + 1)
    let base := archiveSeed 2 frame
    let A0 := app (tower 3) base
    let step := app s frame
    let B0 := app (app step (app B step)) A0
    let payload := archivePayload 2 (n + 1) A0
    let firstTail := towerZeroIteratorTail step A0
    let firstPayload := archivePayload 2 (n + 1) firstTail
    let firstZeroPayload := archivePayload 0 (n + 1) A0
    let firstOuterSeed := app (tower (n + 2)) firstZeroPayload
    let firstOuterPredecessor := app (app (tower n) firstZeroPayload) firstOuterSeed
    let firstPending := app (app step A0) firstTail
    let firstIteratorRecord := app (app (tower 2) base) firstTail
    let firstSuffix := app firstTail firstPayload :: firstIteratorRecord ::
      firstPending :: firstOuterSeed :: firstOuterPredecessor ::
      archivePositivePayloadHistory n 0 A0 ++
      archivePositivePayloadHistory n 1 A0 ++ suffix
    let secondPayload := archivePayload 2 (n + 1) B0
    let secondZeroPayload := archivePayload 0 (n + 1) B0
    let secondTail := towerZeroIteratorTail step B0
    let secondOuterSeed := app (tower (n + 2)) secondZeroPayload
    let secondOuterPredecessor := app (app (tower n) secondZeroPayload) secondOuterSeed
    let secondPending := app (app step B0) secondTail
    let A1 := app (tower (n + 2)) A0
    let secondNextOuterPredecessor := app (app (tower n) A0) A1
    let secondNestedRecord := app (app (tower 2) base) A1
    let secondPredecessor := archivePayload 2 (n + 1) A1
    let secondCallback := app (app B step) A0
    LOStepsExact 54
      (applyLOArguments (archiveActive (n + 1) payload) suffix)
      (applyLOArguments (archiveActive (n + 1) secondPredecessor)
        (app A1 secondPredecessor :: secondNestedRecord ::
          secondNextOuterPredecessor ::
          secondCallback :: secondTail :: secondPending :: secondOuterSeed ::
          secondOuterPredecessor ::
          archivePositivePayloadHistory n 0 B0 ++
          archivePositivePayloadHistory n 1 B0 ++ firstSuffix)) := by
  dsimp only
  let frame := archiveFrame (n + 1)
  let base := archiveSeed 2 frame
  let A0 := app (tower 3) base
  let step := app s frame
  let B0 := app (app step (app B step)) A0
  let payload := archivePayload 2 (n + 1) A0
  let firstTail := towerZeroIteratorTail step A0
  let firstPayload := archivePayload 2 (n + 1) firstTail
  let firstZeroPayload := archivePayload 0 (n + 1) A0
  let firstOuterSeed := app (tower (n + 2)) firstZeroPayload
  let firstOuterPredecessor := app (app (tower n) firstZeroPayload) firstOuterSeed
  let firstPending := app (app step A0) firstTail
  let firstIteratorRecord := app (app (tower 2) base) firstTail
  let firstSuffix := app firstTail firstPayload :: firstIteratorRecord ::
    firstPending :: firstOuterSeed :: firstOuterPredecessor ::
    archivePositivePayloadHistory n 0 A0 ++
    archivePositivePayloadHistory n 1 A0 ++ suffix
  let secondPayload := archivePayload 2 (n + 1) B0
  let secondZeroPayload := archivePayload 0 (n + 1) B0
  let secondTail := towerZeroIteratorTail step B0
  let secondOuterSeed := app (tower (n + 2)) secondZeroPayload
  let secondOuterPredecessor := app (app (tower n) secondZeroPayload) secondOuterSeed
  let secondPending := app (app step B0) secondTail
  let A1 := app (tower (n + 2)) A0
  let secondNextOuterPredecessor := app (app (tower n) A0) A1
  let secondNestedRecord := app (app (tower 2) base) A1
  let secondPredecessor := archivePayload 2 (n + 1) A1
  let secondCallback := app (app B step) A0
  have hFirst := archiveActive_positive_seed_A0_to_B0_lo_exact n suffix
  have hSecond := archiveActive_positive_seed_B0_to_A1_lo_exact n firstSuffix
  have h := loStepsExact_trans hFirst hSecond
  simpa [frame, base, A0, step, B0, payload, firstTail,
    firstPayload, firstZeroPayload, firstOuterSeed, firstOuterPredecessor,
    firstPending, firstIteratorRecord, firstSuffix, secondPayload,
    secondZeroPayload, secondTail, secondOuterSeed, secondOuterPredecessor,
    secondPending, A1, secondNextOuterPredecessor, secondNestedRecord,
    secondPredecessor, secondCallback, archiveSeed, archivePayload,
    archivePositivePayloadHistory, archiveActive, archiveFrame,
    towerZeroIteratorTail, tower, B, applyLOArguments, List.cons_append,
    List.append_assoc, Nat.reduceAdd] using h

#print axioms archiveActive_positive_seed_A0_to_A1_lo_exact

/-- Iteration of the explicit transition function can also be written with
the final transition outside the recursive call. This form is useful for
proving complete counter cycles from the one-step machine semantics. -/
theorem archiveCounterStackStateIterate_succ (state : ArchiveCounterStackState)
    (rounds : Nat) :
    archiveCounterStackStateIterate state (rounds + 1) =
      archiveCounterStackStateNext
        (archiveCounterStackStateIterate state rounds) := by
  induction rounds generalizing state with
  | zero => rfl
  | succ rounds ih =>
      change archiveCounterStackStateIterate
          (archiveCounterStackStateNext
            (archiveCounterStackStateNext state)) rounds =
        archiveCounterStackStateNext
          (archiveCounterStackStateIterate
            (archiveCounterStackStateNext state) rounds)
      simpa only [archiveCounterStackStateIterate] using
        ih (archiveCounterStackStateNext state)

theorem archiveCounterStackStateIterate_add (state : ArchiveCounterStackState)
    (first second : Nat) :
    archiveCounterStackStateIterate state (first + second) =
      archiveCounterStackStateIterate
        (archiveCounterStackStateIterate state first) second := by
  induction second with
  | zero => simp [archiveCounterStackStateIterate]
  | succ second ih =>
      rw [Nat.add_succ, archiveCounterStackStateIterate_succ,
        ih, archiveCounterStackStateIterate_succ]

/-- A run of exactly `counter` transitions drains a positive counter in
either phase, without changing the saved level or stack. -/
theorem archiveCounterStackState_countdown (phase : ArchiveCounterStackMode)
    (counter resetLevel : Nat) (levels : List Nat) :
    archiveCounterStackStateIterate
      ⟨phase, counter, resetLevel, levels⟩ counter =
        ⟨phase, 0, resetLevel, levels⟩ := by
  induction counter with
  | zero => rfl
  | succ counter ih =>
      change archiveCounterStackStateIterate
        (archiveCounterStackStateNext
          ⟨phase, counter + 1, resetLevel, levels⟩) counter =
          ⟨phase, 0, resetLevel, levels⟩
      cases phase <;>
        simpa [archiveCounterStackStateNext] using ih

/-- One complete explicit A/B machine cycle from a restored counter visits
A-zero, B at the saved count, and B-zero, then returns to A with that count
restored and one level `3` pushed. The number of transition macros is
`2 * resetLevel + 2`, independent of the stack depth. -/
theorem archiveCounterStackState_cycle_endpoint (resetLevel : Nat)
    (levels : List Nat) :
    archiveCounterStackStateIterate
      ⟨.phaseA, resetLevel, resetLevel, levels⟩
      (2 * resetLevel + 2) =
        ⟨.phaseA, resetLevel, resetLevel, 3 :: levels⟩ := by
  have hA := archiveCounterStackState_countdown .phaseA resetLevel
    resetLevel levels
  have hB := archiveCounterStackState_countdown .phaseB resetLevel
    resetLevel levels
  rw [show 2 * resetLevel + 2 = (resetLevel + 1) + (resetLevel + 1) by omega]
  rw [archiveCounterStackStateIterate_add]
  have hAthenB :
      archiveCounterStackStateIterate
        ⟨.phaseA, resetLevel, resetLevel, levels⟩ (resetLevel + 1) =
        ⟨.phaseB, resetLevel, resetLevel, levels⟩ := by
    rw [archiveCounterStackStateIterate_succ, hA]
    rfl
  rw [hAthenB]
  rw [archiveCounterStackStateIterate_succ, hB]
  rfl

#print axioms archiveCounterStackStateIterate_succ
#print axioms archiveCounterStackStateIterate_add
#print axioms archiveCounterStackState_countdown
#print axioms archiveCounterStackState_cycle_endpoint

/-- The closed A/B state cycle is realized by an exact strict-LO path in the
original combinator term. Its generated trace is the complete finite-run
history, placed before every caller-supplied suffix. -/
theorem archiveCounterStackState_cycle_lo_exact (resetLevel : Nat)
    (levels : List Nat)
    (hpositive : ∀ level, level ∈ levels → 0 < level)
    (suffix : List Tpl) :
    let initial : ArchiveCounterStackState :=
      ⟨.phaseA, resetLevel, resetLevel, levels⟩
    let final : ArchiveCounterStackState :=
      ⟨.phaseA, resetLevel, resetLevel, 3 :: levels⟩
    LOStepsExact
      (archiveCounterStackStateRunCost initial (2 * resetLevel + 2))
      (archiveCounterStackStateTerm initial suffix)
      (archiveCounterStackStateTerm final
        (archiveCounterStackStateRunHistory initial
          (2 * resetLevel + 2) ++ suffix)) := by
  dsimp only
  have hrun := archiveCounterStackState_finite_run_lo_exact
    (2 * resetLevel + 2)
    ⟨.phaseA, resetLevel, resetLevel, levels⟩ hpositive suffix
  rw [archiveCounterStackState_cycle_endpoint] at hrun
  exact hrun

#print axioms archiveCounterStackState_cycle_lo_exact

/-- Two concrete selector outcomes that enter the common counter/stack
transition grammar. The zero selector uses reset level zero; the positive
selector at index two uses reset level two. -/
inductive ArchiveCounterStackInvocationBranch where
  | zeroBranch
  | positiveBranch
  deriving DecidableEq, Repr

def archiveCounterStackInvocationIndex : ArchiveCounterStackInvocationBranch → Nat
  | .zeroBranch => 0
  | .positiveBranch => 2

def archiveCounterStackInvocationState : ArchiveCounterStackInvocationBranch →
    ArchiveCounterStackState
  | .zeroBranch => ⟨.phaseA, 0, 0, [3]⟩
  | .positiveBranch => ⟨.phaseA, 2, 2, [3]⟩

def archiveCounterStackZeroInvocationHistory : List Tpl :=
  let frame := archiveFrame 2
  let base := archiveSeed 0 frame
  let handoffSeed := archiveInvokeZeroUpdateTail 1
  let initialSeed := archiveTowerStack [3] base
  let step := app s frame
  let tail := towerZeroIteratorTail step handoffSeed
  let pending := app (app step handoffSeed) tail
  let baseCallback := app (app B step) base
  let initialPredecessor := archivePayload 0 2 initialSeed
  let outerPredecessor := app (app (tower 1) base) initialSeed
  [app initialSeed initialPredecessor, outerPredecessor, baseCallback,
    tail, pending] ++ archiveActivePayloadZeroCallPrefix 1 handoffSeed ++
      [archiveInvokeZeroUpdateCallback 1, archiveInvokeZeroUpdateCopy 1]

def archiveCounterStackInvocationHistory : ArchiveCounterStackInvocationBranch →
    List Tpl
  | .zeroBranch => archiveCounterStackZeroInvocationHistory
  | .positiveBranch =>
      let frame := archiveFrame 2
      let base := archiveSeed 2 frame
      archiveInvokePositiveSeedResetHistory 1 ++
        archiveInvokePositiveSeedCounterHistory 1 ++
          archiveActivePayloadZeroCallPrefix 1 base ++
            archivePositivePayloadHistory 1 0 base ++
              [archiveInvokePositiveUpdateCallback 1 1]

/-- Both stored selector outcomes enter the same Lean-verified transition
grammar, with their branch-specific initial histories preceding any caller
suffix. -/
theorem archiveInvoke_counterStack_entry_lo
    (branch : ArchiveCounterStackInvocationBranch) (suffix : List Tpl) :
    LOSteps
      (applyLOArguments
        (archiveInvoke (archiveCounterStackInvocationIndex branch)
          (archiveFrame 2)) suffix)
      (archiveCounterStackStateTerm
        (archiveCounterStackInvocationState branch)
        (archiveCounterStackInvocationHistory branch ++ suffix)) := by
  cases branch with
  | zeroBranch =>
      have h := archiveInvoke_zero_seed_two_phase_orbit_lo 0 suffix
      simpa [archiveCounterStackStateTerm, archiveCounterStackStateSeed,
        archiveCounterStackInvocationState, archiveCounterStackInvocationIndex,
        archiveCounterStackInvocationHistory,
        archiveCounterStackZeroInvocationHistory,
        archiveActivePayloadZeroCall, archiveActivePayloadZeroCallPrefix,
        archiveInvokeZeroUpdateTail, archiveInvokeZeroUpdatePayload,
        archiveInvokeZeroUpdateCallback, archiveInvokeZeroUpdateCopy,
        archiveZeroTowerStackTwoPhaseRunHistory,
        archiveTowerStackIterLevels, archiveTowerStack,
        archivePayload, archiveActive, archiveSeed, archiveFrame,
        towerZeroIteratorTail, tower, B, List.append_assoc,
        List.cons_append] using h
  | positiveBranch =>
      have h := loStepsExact_to_loSteps
        (archiveInvoke_positive_seed_two_phase_orbit_lo_exact 0 suffix)
      simpa [archiveCounterStackStateTerm, archiveCounterStackStateSeed,
        archiveCounterStackInvocationState, archiveCounterStackInvocationIndex,
        archiveCounterStackInvocationHistory,
        archiveActivePayloadZeroCall, archiveActivePayloadZeroCallPrefix,
        archiveInvokePositiveUpdateCallback,
        archiveTowerStackTwoPhaseRunHistory, archiveTowerStackIterLevels,
        archiveTowerStack, archivePayload, archiveActive, archiveSeed,
        archiveFrame, towerZeroIteratorTail, tower, B,
        List.append_assoc, List.cons_append] using h

/-- After either selector entry, any finite number of transitions from the
same counter/stack grammar composes into one strict-LO path. The selected
branch's complete initialization history and the original caller suffix are
preserved. -/
theorem archiveInvoke_counterStack_finite_run_lo
    (branch : ArchiveCounterStackInvocationBranch) (steps : Nat)
    (suffix : List Tpl) :
    LOSteps
      (applyLOArguments
        (archiveInvoke (archiveCounterStackInvocationIndex branch)
          (archiveFrame 2)) suffix)
      (archiveCounterStackStateTerm
        (archiveCounterStackStateIterate
          (archiveCounterStackInvocationState branch) steps)
        (archiveCounterStackStateRunHistory
          (archiveCounterStackInvocationState branch) steps ++
            archiveCounterStackInvocationHistory branch ++ suffix)) := by
  have hentry := archiveInvoke_counterStack_entry_lo branch suffix
  have hrun := archiveCounterStackState_finite_run_lo_exact steps
    (archiveCounterStackInvocationState branch) (by
      intro level hmem
      cases branch <;> simp_all [archiveCounterStackInvocationState])
    (archiveCounterStackInvocationHistory branch ++ suffix)
  have h := loSteps_trans hentry (loStepsExact_to_loSteps hrun)
  simpa [List.append_assoc] using h

/-- The zero invocation reaches the common counter/stack grammar in exactly
25 strict-LO contractions: ten for callback selection and activation, seven
to expose the seed call, and eight to normalize that residual to the level-0
initial state. -/
theorem archiveInvoke_zero_counterStack_entry_lo_exact (suffix : List Tpl) :
    LOStepsExact 25
      (applyLOArguments (archiveInvoke 0 (archiveFrame 2)) suffix)
      (archiveCounterStackStateTerm
        (archiveCounterStackInvocationState .zeroBranch)
        (archiveCounterStackZeroInvocationHistory ++ suffix)) := by
  let frame := archiveFrame 2
  let base := archiveSeed 0 frame
  let handoffSeed := archiveInvokeZeroUpdateTail 1
  let step := app s frame
  let tail := towerZeroIteratorTail step handoffSeed
  let callback := archiveInvokeZeroUpdateCallback 1
  let copy := archiveInvokeZeroUpdateCopy 1
  let residualSuffix := archiveActivePayloadZeroCallPrefix 1 handoffSeed ++
    callback :: copy :: suffix
  let initialSeed := archiveTowerStack [3] base
  let predecessor := archivePayload 0 2 initialSeed
  let outerPredecessor := app (app (tower 1) base) initialSeed
  let pending := app (app step handoffSeed) tail
  let baseCallback := app (app B step) base
  let generated :=
    [app initialSeed predecessor, outerPredecessor, baseCallback,
      tail, pending] ++ archiveActivePayloadZeroCallPrefix 1 handoffSeed ++
        [callback, copy]
  have hUpdate := archiveInvoke_zero_update_suffix_lo_exact 2 suffix
  have hUnfold := archiveActive_positive_zero_payload_unfold_lo_exact
    1 2 handoffSeed (callback :: copy :: suffix)
  have hNormalize := archiveInvoke_zero_seed_residual_normalize_lo_exact suffix
  have hUnfold' :
      LOStepsExact 7
        (applyLOArguments
          (archiveActive 2 (archivePayload 0 2 handoffSeed))
          (callback :: copy :: suffix))
        (applyLOArguments (archiveActivePayloadZeroCall 1 handoffSeed)
          residualSuffix) := by
    simpa [frame, handoffSeed, residualSuffix, callback, copy,
      archiveInvokeZeroUpdateTail, archiveInvokeZeroUpdateCallback,
      archiveInvokeZeroUpdateCopy, archiveActivePayloadZeroCallPrefix,
      archiveActivePayloadZeroCall, archivePayload, archiveActive,
      archiveFrame, archiveSeed, towerZeroIteratorTail,
      applyLOArguments, List.append_assoc, List.cons_append,
      tower, A, B] using hUnfold
  have hNormalize' :
      LOStepsExact 8
        (applyLOArguments (archiveActivePayloadZeroCall 1 handoffSeed)
          residualSuffix)
        (archiveCounterStackStateTerm
          (archiveCounterStackInvocationState .zeroBranch)
          (generated ++ suffix)) := by
    simpa [frame, base, handoffSeed, step, tail, callback, copy,
      residualSuffix, initialSeed, predecessor, outerPredecessor,
      pending, baseCallback, generated,
      archiveCounterStackStateTerm, archiveCounterStackStateSeed,
      archiveCounterStackInvocationState,
      archiveActivePayloadZeroCallPrefix, archiveActivePayloadZeroCall,
      archiveInvokeZeroUpdateTail, archiveInvokeZeroUpdateCallback,
      archiveInvokeZeroUpdateCopy, archivePayload, archiveActive,
      archiveTowerStack, archiveSeed, archiveFrame,
      towerZeroIteratorTail, tower, B, applyLOArguments,
      List.append_assoc, List.cons_append] using hNormalize
  have hUpdate' :
      LOStepsExact 10
        (applyLOArguments (archiveInvoke 0 frame) suffix)
        (applyLOArguments
          (archiveActive 2 (archivePayload 0 2 handoffSeed))
          (callback :: copy :: suffix)) := by
    simpa [frame, handoffSeed, callback, copy,
      archiveInvokeZeroUpdateTail, archiveInvokeZeroUpdatePayload,
      archiveInvokeZeroUpdateCallback, archiveInvokeZeroUpdateCopy,
      archivePayload, archiveActive, archiveSeed, archiveFrame,
      towerZeroIteratorTail, applyLOArguments, tower, A, B,
      List.cons_append] using hUpdate
  have htotal := loStepsExact_trans hUpdate'
    (loStepsExact_trans hUnfold' hNormalize')
  have hHistory : generated = archiveCounterStackZeroInvocationHistory := by
    simp [generated, archiveCounterStackZeroInvocationHistory, frame, base,
      handoffSeed, step, tail, pending, baseCallback, initialSeed,
      predecessor, outerPredecessor, callback, copy,
      archiveActivePayloadZeroCallPrefix, archiveInvokeZeroUpdateTail,
      archiveInvokeZeroUpdateCallback, archiveInvokeZeroUpdateCopy,
      archivePayload, archiveTowerStack, archiveSeed, archiveFrame,
      towerZeroIteratorTail, tower, B, List.append_assoc,
      List.cons_append]
  rw [hHistory] at htotal
  simpa [archiveCounterStackInvocationState,
    archiveCounterStackInvocationHistory] using htotal

def archiveCounterStackInvocationEntryCost :
    ArchiveCounterStackInvocationBranch → Nat
  | .zeroBranch => 25
  | .positiveBranch => 49

/-- Both selector outcomes enter the same explicit state grammar with exact
costs: 25 contractions for zero and 49 for positive index two. Their complete
branch histories and arbitrary caller suffix are retained. -/
theorem archiveInvoke_counterStack_entry_lo_exact
    (branch : ArchiveCounterStackInvocationBranch) (suffix : List Tpl) :
    LOStepsExact (archiveCounterStackInvocationEntryCost branch)
      (applyLOArguments
        (archiveInvoke (archiveCounterStackInvocationIndex branch)
          (archiveFrame 2)) suffix)
      (archiveCounterStackStateTerm
        (archiveCounterStackInvocationState branch)
        (archiveCounterStackInvocationHistory branch ++ suffix)) := by
  cases branch with
  | zeroBranch =>
      simpa [archiveCounterStackInvocationEntryCost,
        archiveCounterStackInvocationIndex, archiveCounterStackInvocationState,
        archiveCounterStackInvocationHistory,
        archiveCounterStackZeroInvocationHistory] using
        archiveInvoke_zero_counterStack_entry_lo_exact suffix
  | positiveBranch =>
      have h := archiveInvoke_positive_seed_two_phase_orbit_lo_exact 0 suffix
      simpa [archiveCounterStackInvocationEntryCost,
        archiveCounterStackInvocationIndex, archiveCounterStackInvocationState,
        archiveCounterStackInvocationHistory,
        archiveCounterStackStateTerm, archiveCounterStackStateSeed,
        archiveTowerStackTwoPhaseRunHistory, archiveTowerStackIterLevels,
        archiveTowerStack, archivePayload, archiveActive, archiveSeed,
        archiveFrame, towerZeroIteratorTail, tower, B,
        List.append_assoc, List.cons_append] using h

/-- The exact branch entry composes with any finite run in the common
state-transition grammar. The total cost is the exact branch-entry cost plus
the sum of the state-macro costs; both histories and the caller suffix stay
in their required order. -/
theorem archiveInvoke_counterStack_finite_run_lo_exact
    (branch : ArchiveCounterStackInvocationBranch) (steps : Nat)
    (suffix : List Tpl) :
    LOStepsExact
      (archiveCounterStackInvocationEntryCost branch +
        archiveCounterStackStateRunCost
          (archiveCounterStackInvocationState branch) steps)
      (applyLOArguments
        (archiveInvoke (archiveCounterStackInvocationIndex branch)
          (archiveFrame 2)) suffix)
      (archiveCounterStackStateTerm
        (archiveCounterStackStateIterate
          (archiveCounterStackInvocationState branch) steps)
        (archiveCounterStackStateRunHistory
          (archiveCounterStackInvocationState branch) steps ++
            archiveCounterStackInvocationHistory branch ++ suffix)) := by
  have hentry := archiveInvoke_counterStack_entry_lo_exact branch suffix
  have hrun := archiveCounterStackState_finite_run_lo_exact steps
    (archiveCounterStackInvocationState branch) (by
      intro level hmem
      cases branch <;> simp_all [archiveCounterStackInvocationState])
    (archiveCounterStackInvocationHistory branch ++ suffix)
  have h := loStepsExact_trans hentry hrun
  simpa [List.append_assoc] using h

#print axioms archiveInvoke_counterStack_entry_lo
#print axioms archiveInvoke_counterStack_finite_run_lo
#print axioms archiveInvoke_zero_counterStack_entry_lo_exact
#print axioms archiveInvoke_counterStack_entry_lo_exact
#print axioms archiveInvoke_counterStack_finite_run_lo_exact

/-- Every explicit state transition preserves the archived reset level, so
all finite iterates retain its original value. -/
theorem archiveCounterStackStateIterate_resetLevel
    (state : ArchiveCounterStackState) (rounds : Nat) :
    (archiveCounterStackStateIterate state rounds).resetLevel =
      state.resetLevel := by
  induction rounds generalizing state with
  | zero => rfl
  | succ rounds ih =>
      change (archiveCounterStackStateIterate
        (archiveCounterStackStateNext state) rounds).resetLevel =
          state.resetLevel
      rw [ih]
      cases state with
      | mk mode counter resetLevel levels =>
          cases mode <;> cases counter <;> rfl

theorem archiveTowerStack_injective (levels : List Nat) {left right : Tpl}
    (h : archiveTowerStack levels left = archiveTowerStack levels right) :
    left = right := by
  induction levels with
  | nil => simpa [archiveTowerStack] using h
  | cons level rest ih =>
      exact ih (Tpl.app.inj h).2

theorem archiveSeed_level_injective (frame : Tpl) {left right : Nat}
    (h : archiveSeed left frame = archiveSeed right frame) :
    left = right := by
  have hLeaves := congrArg tplLeaves h
  simp [archiveSeed, tplLeaves, tower_tpl_leaves] at hLeaves
  omega

/-- For a fixed mode, working counter, and stack, the concrete active term
uniquely determines the archived reset level. Thus a different reset value
cannot be hidden by reinterpreting the same encoded configuration. -/
theorem archiveCounterStackStateTerm_resetLevel_injective
    (mode : ArchiveCounterStackMode) (counter : Nat) (levels : List Nat)
    (suffix : List Tpl) {left right : Nat}
    (h : archiveCounterStackStateTerm
        ⟨mode, counter, left, levels⟩ suffix =
      archiveCounterStackStateTerm
        ⟨mode, counter, right, levels⟩ suffix) :
    left = right := by
  have hCore := applyLOArguments_suffix_left_injective _ _ suffix h
  have hPayload := (archiveActive_injective hCore).2
  have hSeed := (Tpl.app.inj hPayload).2
  cases mode with
  | phaseA =>
      exact archiveSeed_level_injective (archiveFrame 2)
        (archiveTowerStack_injective levels hSeed)
  | phaseB =>
      have hStack :
          archiveTowerStack levels (archiveSeed left (archiveFrame 2)) =
            archiveTowerStack levels (archiveSeed right (archiveFrame 2)) := by
        simpa [archiveCounterStackStateBSeed, archiveCounterStackStateSeed,
          towerZeroIteratorTail] using (Tpl.app.inj hSeed).2
      exact archiveSeed_level_injective (archiveFrame 2)
        (archiveTowerStack_injective levels hStack)

/-- A finite run cannot end at another reset-level encoding while keeping
the decoded mode, working count, and stack fixed. This is the exact boundary
of the present state grammar's archived-level control. -/
theorem archiveCounterStackState_run_no_reset_recode
    (state : ArchiveCounterStackState) (rounds : Nat) (suffix : List Tpl)
    (candidateLevel : Nat)
    (hterm : archiveCounterStackStateTerm
        (archiveCounterStackStateIterate state rounds) suffix =
      archiveCounterStackStateTerm
        { archiveCounterStackStateIterate state rounds with
          resetLevel := candidateLevel } suffix) :
    candidateLevel = state.resetLevel := by
  have hdecoded := archiveCounterStackStateTerm_resetLevel_injective
    (archiveCounterStackStateIterate state rounds).mode
    (archiveCounterStackStateIterate state rounds).counter
    (archiveCounterStackStateIterate state rounds).levels suffix hterm
  rw [archiveCounterStackStateIterate_resetLevel] at hdecoded
  exact hdecoded.symm

#print axioms archiveCounterStackStateIterate_resetLevel
#print axioms archiveTowerStack_injective
#print axioms archiveSeed_level_injective
#print axioms archiveCounterStackStateTerm_resetLevel_injective
#print axioms archiveCounterStackState_run_no_reset_recode

/-- The target-labelled stack-growth phase has no shared active-state
encoding with the explicit counter/stack machine. After stripping any common
caller suffix and the outer active pair, their payload spine arities are
disjoint: two or three for a tower stack over a frame, four for a payload
counter. -/
theorem archiveMixedControl_stackGrowth_ne_counterStackState
    (stack : ArchivePositiveStackMode) (state : ArchiveCounterStackState)
    (suffix : List Tpl) :
    applyLOArguments (archiveMixedControlTerm (.stackGrowth stack)) suffix ≠
      archiveCounterStackStateTerm state suffix := by
  intro h
  have hbase := applyLOArguments_suffix_left_injective _ _ suffix h
  have hactive :
      archiveActive (stack.target + 1)
          (archiveTowerStack stack.levels (archiveFrame (stack.target + 1))) =
        archiveActive 2
          (archivePayload state.counter 2
            (match state.mode with
            | .phaseA => archiveCounterStackStateSeed state
            | .phaseB => archiveCounterStackStateBSeed state)) := by
    simpa [archiveMixedControlTerm, archiveCounterStackStateTerm] using hbase
  have hpayload := (archiveActive_injective hactive).2
  have hlength := congrArg (fun term => (spineArgs term).length) hpayload
  have hstack := archiveTowerStack_frame_spineArgs_length
    stack.levels (stack.target + 1)
  have hcounter := archivePayload_spineArgs_length state.counter 2
    (match state.mode with
    | .phaseA => archiveCounterStackStateSeed state
    | .phaseB => archiveCounterStackStateBSeed state)
  rcases hstack with htwo | hthree
  · rw [htwo, hcounter] at hlength
    omega
  · rw [hthree, hcounter] at hlength
    omega

#print axioms archiveMixedControl_stackGrowth_ne_counterStackState

/-- Consequently, no endpoint represented by a finite run of the current
counter/stack machine can also be decoded as a target-labelled stack-growth
state, even when both carry the same complete generated history and caller
suffix. -/
theorem archiveCounterStackState_run_not_stackGrowth
    (state : ArchiveCounterStackState) (rounds : Nat)
    (stack : ArchivePositiveStackMode) (suffix : List Tpl) :
    archiveCounterStackStateTerm
        (archiveCounterStackStateIterate state rounds)
        (archiveCounterStackStateRunHistory state rounds ++ suffix) ≠
      applyLOArguments (archiveMixedControlTerm (.stackGrowth stack))
        (archiveCounterStackStateRunHistory state rounds ++ suffix) := by
  exact (archiveMixedControl_stackGrowth_ne_counterStackState stack
    (archiveCounterStackStateIterate state rounds)
    (archiveCounterStackStateRunHistory state rounds ++ suffix)).symm

#print axioms archiveCounterStackState_run_not_stackGrowth

/-- Input cases for a selector-controlled entry into the shared machine. The
zero branch initializes the explicit zero-state orbit; every positive input
`counter + 1` initializes working count `counter` and archived level
`counter + 1`. -/
inductive ArchiveCounterStackInput where
  | zero
  | positive (counter : Nat)
  deriving DecidableEq, Repr

def archiveCounterStackInputIndex : ArchiveCounterStackInput → Nat
  | .zero => 0
  | .positive counter => counter + 1

def archiveCounterStackInputState : ArchiveCounterStackInput →
    ArchiveCounterStackState
  | .zero => ⟨.phaseA, 0, 0, [3]⟩
  | .positive counter => ⟨.phaseA, counter, counter + 1, []⟩

def archiveCounterStackInputHistory : ArchiveCounterStackInput → List Tpl
  | .zero => archiveCounterStackZeroInvocationHistory
  | .positive counter => [archiveInvokePositiveUpdateCallback counter 1]

def archiveCounterStackInputEntryCost : ArchiveCounterStackInput → Nat
  | .zero => 25
  | .positive _ => 5

/-- Zero and every positive selector value enter one common state grammar.
The positive case initializes an arbitrary saved level in five contractions;
the zero case takes the exact 25-step callback and normalization route. -/
theorem archiveInvoke_counterStack_input_entry_lo_exact
    (input : ArchiveCounterStackInput) (suffix : List Tpl) :
    LOStepsExact (archiveCounterStackInputEntryCost input)
      (applyLOArguments
        (archiveInvoke (archiveCounterStackInputIndex input)
          (archiveFrame 2)) suffix)
      (archiveCounterStackStateTerm
        (archiveCounterStackInputState input)
        (archiveCounterStackInputHistory input ++ suffix)) := by
  cases input with
  | zero =>
      simpa [archiveCounterStackInputEntryCost,
        archiveCounterStackInputIndex, archiveCounterStackInputState,
        archiveCounterStackInputHistory,
        archiveCounterStackInvocationState,
        archiveCounterStackInvocationHistory] using
        archiveInvoke_zero_counterStack_entry_lo_exact suffix
  | positive counter =>
      have h := archiveInvoke_positive_update_suffix_lo_exact counter 2 suffix
      simpa [archiveCounterStackInputEntryCost,
        archiveCounterStackInputIndex, archiveCounterStackInputState,
        archiveCounterStackInputHistory, archiveCounterStackStateTerm,
        archiveCounterStackStateSeed, archiveInvokePositiveUpdateCallback,
        archiveInvokePositiveUpdatePayload, archivePayload, archiveActive,
        archiveTowerStack, archiveSeed, archiveFrame, tower, B,
        List.append_assoc, List.cons_append] using h

/-- Every selector-initialized state may be followed by an arbitrary finite
run of the common machine. The exact total is the branch-specific entry
cost plus the state-run cost, with complete history and caller suffix intact.
-/
theorem archiveInvoke_counterStack_input_finite_run_lo_exact
    (input : ArchiveCounterStackInput) (steps : Nat) (suffix : List Tpl) :
    LOStepsExact
      (archiveCounterStackInputEntryCost input +
        archiveCounterStackStateRunCost
          (archiveCounterStackInputState input) steps)
      (applyLOArguments
        (archiveInvoke (archiveCounterStackInputIndex input)
          (archiveFrame 2)) suffix)
      (archiveCounterStackStateTerm
        (archiveCounterStackStateIterate
          (archiveCounterStackInputState input) steps)
        (archiveCounterStackStateRunHistory
          (archiveCounterStackInputState input) steps ++
            archiveCounterStackInputHistory input ++ suffix)) := by
  have hentry := archiveInvoke_counterStack_input_entry_lo_exact input suffix
  have hrun := archiveCounterStackState_finite_run_lo_exact steps
    (archiveCounterStackInputState input) (by
      intro level hmem
      cases input <;> simp_all [archiveCounterStackInputState])
    (archiveCounterStackInputHistory input ++ suffix)
  have h := loStepsExact_trans hentry hrun
  simpa [List.append_assoc] using h

/-- Starting at an arbitrary working count `c` with archived level `d`, one
complete A/B reset cycle takes `c+d+2` state transitions and returns to A at
count `d`, preserving the saved level and pushing one stack layer. -/
theorem archiveCounterStackState_reset_cycle_endpoint
    (counter resetLevel : Nat) (levels : List Nat) :
    archiveCounterStackStateIterate
      ⟨.phaseA, counter, resetLevel, levels⟩ (counter + resetLevel + 2) =
        ⟨.phaseA, resetLevel, resetLevel, 3 :: levels⟩ := by
  have hA := archiveCounterStackState_countdown .phaseA counter
    resetLevel levels
  have hB := archiveCounterStackState_countdown .phaseB resetLevel
    resetLevel levels
  rw [show counter + resetLevel + 2 =
    (counter + 1) + (resetLevel + 1) by omega]
  rw [archiveCounterStackStateIterate_add]
  have hAthenB :
      archiveCounterStackStateIterate
        ⟨.phaseA, counter, resetLevel, levels⟩ (counter + 1) =
        ⟨.phaseB, resetLevel, resetLevel, levels⟩ := by
    rw [archiveCounterStackStateIterate_succ, hA]
    rfl
  rw [hAthenB, archiveCounterStackStateIterate_succ, hB]
  rfl

/-- Term-level form of the parameterized reset cycle, with all transition
histories and the arbitrary caller suffix preserved exactly. -/
theorem archiveCounterStackState_reset_cycle_lo_exact
    (counter resetLevel : Nat) (levels : List Nat)
    (hpositive : ∀ level, level ∈ levels → 0 < level)
    (suffix : List Tpl) :
    let initial : ArchiveCounterStackState :=
      ⟨.phaseA, counter, resetLevel, levels⟩
    let final : ArchiveCounterStackState :=
      ⟨.phaseA, resetLevel, resetLevel, 3 :: levels⟩
    LOStepsExact
      (archiveCounterStackStateRunCost initial (counter + resetLevel + 2))
      (archiveCounterStackStateTerm initial suffix)
      (archiveCounterStackStateTerm final
        (archiveCounterStackStateRunHistory initial
          (counter + resetLevel + 2) ++ suffix)) := by
  dsimp only
  have hrun := archiveCounterStackState_finite_run_lo_exact
    (counter + resetLevel + 2)
    ⟨.phaseA, counter, resetLevel, levels⟩ hpositive suffix
  rw [archiveCounterStackState_reset_cycle_endpoint] at hrun
  exact hrun

/-- Every positive selector input `c+1` uses its archived successor level to
perform one exact counter update `c → c+1`, while pushing the first stack
layer. The callback and arbitrary caller suffix are retained. -/
theorem archiveInvoke_positive_counterStack_increment_lo_exact
    (counter : Nat) (suffix : List Tpl) :
    let initial := archiveCounterStackInputState (.positive counter)
    let final : ArchiveCounterStackState :=
      ⟨.phaseA, counter + 1, counter + 1, [3]⟩
    LOStepsExact
      (5 + archiveCounterStackStateRunCost initial (2 * counter + 3))
      (applyLOArguments
        (archiveInvoke (counter + 1) (archiveFrame 2)) suffix)
      (archiveCounterStackStateTerm final
        (archiveCounterStackStateRunHistory initial (2 * counter + 3) ++
          [archiveInvokePositiveUpdateCallback counter 1] ++ suffix)) := by
  dsimp only
  have h := archiveInvoke_counterStack_input_finite_run_lo_exact
    (.positive counter) (2 * counter + 3) suffix
  simp only [archiveCounterStackInputState] at h
  have hiter :
      archiveCounterStackStateIterate
        ⟨.phaseA, counter, counter + 1, []⟩ (2 * counter + 3) =
          ⟨.phaseA, counter + 1, counter + 1, [3]⟩ := by
    rw [show 2 * counter + 3 = counter + (counter + 1) + 2 by omega]
    exact archiveCounterStackState_reset_cycle_endpoint counter
      (counter + 1) []
  rw [hiter] at h
  simpa [archiveCounterStackInputEntryCost,
    archiveCounterStackInputIndex, archiveCounterStackInputState,
    archiveCounterStackInputHistory, List.append_assoc] using h

#print axioms archiveInvoke_counterStack_input_entry_lo_exact
#print axioms archiveInvoke_counterStack_input_finite_run_lo_exact
#print axioms archiveCounterStackState_reset_cycle_endpoint
#print axioms archiveCounterStackState_reset_cycle_lo_exact
#print axioms archiveInvoke_positive_counterStack_increment_lo_exact

/-- Split the recursively accumulated macro cost at any intermediate state. -/
theorem archiveCounterStackStateRunCost_add
    (state : ArchiveCounterStackState) (first second : Nat) :
    archiveCounterStackStateRunCost state (first + second) =
      archiveCounterStackStateRunCost state first +
        archiveCounterStackStateRunCost
          (archiveCounterStackStateIterate state first) second := by
  induction first generalizing state with
  | zero => simp [archiveCounterStackStateRunCost,
      archiveCounterStackStateIterate]
  | succ first ih =>
      rw [show Nat.succ first + second = (first + second) + 1 by omega]
      simp only [archiveCounterStackStateRunCost,
        archiveCounterStackStateIterate]
      rw [ih]
      omega

/-- Draining a positive working counter costs six contractions per unit in
either phase; the zero-boundary transition is accounted for separately. -/
theorem archiveCounterStackStateRunCost_countdown
    (mode : ArchiveCounterStackMode) (counter resetLevel : Nat)
    (levels : List Nat) :
    archiveCounterStackStateRunCost
      ⟨mode, counter, resetLevel, levels⟩ counter = 6 * counter := by
  induction counter generalizing mode resetLevel levels with
  | zero => rfl
  | succ counter ih =>
      cases mode <;>
        simp [archiveCounterStackStateRunCost,
          archiveCounterStackStateStepCost,
          archiveCounterStackStateNext, ih, Nat.mul_succ] <;> omega

/-- Closed contraction cost for an arbitrary A-phase reset cycle. -/
theorem archiveCounterStackState_reset_cycle_cost
    (counter resetLevel : Nat) (levels : List Nat) :
    archiveCounterStackStateRunCost
      ⟨.phaseA, counter, resetLevel, levels⟩
      (counter + resetLevel + 2) =
        6 * counter + 6 * resetLevel + 4 * levels.length + 26 := by
  let initial : ArchiveCounterStackState :=
    ⟨.phaseA, counter, resetLevel, levels⟩
  have hAcount := archiveCounterStackState_countdown
    .phaseA counter resetLevel levels
  have hBcount := archiveCounterStackState_countdown
    .phaseB resetLevel resetLevel levels
  have hAdrain : archiveCounterStackStateRunCost initial counter =
      6 * counter := by
    simpa [initial] using archiveCounterStackStateRunCost_countdown
      .phaseA counter resetLevel levels
  have hBdrain : archiveCounterStackStateRunCost
      ⟨.phaseB, resetLevel, resetLevel, levels⟩ resetLevel =
      6 * resetLevel :=
    archiveCounterStackStateRunCost_countdown
      .phaseB resetLevel resetLevel levels
  have hAstate :
      archiveCounterStackStateIterate initial (counter + 1) =
        ⟨.phaseB, resetLevel, resetLevel, levels⟩ := by
    rw [archiveCounterStackStateIterate_succ, hAcount]
    rfl
  have hAcost : archiveCounterStackStateRunCost initial (counter + 1) =
      6 * counter + (2 * levels.length + 11) := by
    rw [archiveCounterStackStateRunCost_add]
    rw [hAcount]
    rw [hAdrain]
    simp [archiveCounterStackStateRunCost,
      archiveCounterStackStateStepCost]
  have hBcost : archiveCounterStackStateRunCost
      ⟨.phaseB, resetLevel, resetLevel, levels⟩ (resetLevel + 1) =
        6 * resetLevel + (2 * levels.length + 15) := by
    rw [archiveCounterStackStateRunCost_add]
    rw [hBcount]
    rw [hBdrain]
    simp [archiveCounterStackStateRunCost,
      archiveCounterStackStateStepCost]
  rw [show counter + resetLevel + 2 = (counter + 1) + (resetLevel + 1) by
    omega, archiveCounterStackStateRunCost_add, hAstate, hAcost, hBcost]
  omega

#print axioms archiveCounterStackStateRunCost_add
#print axioms archiveCounterStackStateRunCost_countdown
#print axioms archiveCounterStackState_reset_cycle_cost

/-- Closed-cost form of the selector-qualified one-cycle increment. -/
theorem archiveInvoke_positive_counterStack_increment_closed_cost_lo_exact
    (counter : Nat) (suffix : List Tpl) :
    let initial := archiveCounterStackInputState (.positive counter)
    let final : ArchiveCounterStackState :=
      ⟨.phaseA, counter + 1, counter + 1, [3]⟩
    LOStepsExact
      (12 * counter + 37)
      (applyLOArguments
        (archiveInvoke (counter + 1) (archiveFrame 2)) suffix)
      (archiveCounterStackStateTerm final
        (archiveCounterStackStateRunHistory initial (2 * counter + 3) ++
          [archiveInvokePositiveUpdateCallback counter 1] ++ suffix)) := by
  dsimp only
  have h := archiveInvoke_positive_counterStack_increment_lo_exact
    counter suffix
  have hcost : archiveCounterStackStateRunCost
      ⟨.phaseA, counter, counter + 1, []⟩ (2 * counter + 3) =
        12 * counter + 32 := by
    have hcycle := archiveCounterStackState_reset_cycle_cost
      counter (counter + 1) []
    rw [show counter + (counter + 1) + 2 = 2 * counter + 3 by omega] at hcycle
    calc
      archiveCounterStackStateRunCost
          ⟨.phaseA, counter, counter + 1, []⟩ (2 * counter + 3) =
        6 * counter + 6 * (counter + 1) + 4 * [].length + 26 := hcycle
      _ = 12 * counter + 32 := by simp; omega
  simp only [archiveCounterStackInputState] at h ⊢
  rw [hcost] at h
  have hnum : 12 * counter + 37 = 5 + (12 * counter + 32) := by omega
  rw [hnum]
  exact h

#print axioms archiveInvoke_positive_counterStack_increment_closed_cost_lo_exact

/-- The archived seed beneath any finite positive stack has strictly more
leaves than the bare callback application. This separates the empty-stack
base case from a stack wrapper when decoding the concrete syntax. -/
theorem archiveTowerStack_archivedSeed_leaf_gt (frame : Tpl)
    (levels : List Nat) (resetLevel : Nat) :
    tplLeaves (app s frame) <
      tplLeaves (archiveTowerStack levels (archiveSeed resetLevel frame)) := by
  induction levels with
  | nil =>
      simp [archiveTowerStack, archiveSeed, tplLeaves, tower_tpl_leaves] <;> omega
  | cons level rest ih =>
      have htower : 0 < tplLeaves (tower level) := by
        rw [tower_tpl_leaves]
        omega
      simp only [archiveTowerStack, tplLeaves] at ih ⊢
      rw [tower_tpl_leaves] at htower
      omega

/-- The concrete seed syntax uniquely determines both its positive wrapper
stack and archived reset level. This rules out trading a different stack for
a different saved level while retaining the same seed term. -/
theorem archiveTowerStack_archivedSeed_injective (frame : Tpl)
    {levelsLeft levelsRight : List Nat} {left right : Nat}
    (h : archiveTowerStack levelsLeft (archiveSeed left frame) =
      archiveTowerStack levelsRight (archiveSeed right frame)) :
    levelsLeft = levelsRight ∧ left = right := by
  induction levelsLeft generalizing levelsRight left right with
  | nil =>
      cases levelsRight with
      | nil => exact ⟨rfl, archiveSeed_level_injective frame h⟩
      | cons level rest =>
          have hparts := Tpl.app.inj h
          have hleafEq := congrArg tplLeaves hparts.2
          have hleafGt := archiveTowerStack_archivedSeed_leaf_gt
            frame rest right
          omega
  | cons level rest ih =>
      cases levelsRight with
      | nil =>
          have hparts := Tpl.app.inj h
          have hleafEq := congrArg tplLeaves hparts.2
          have hleafGt := archiveTowerStack_archivedSeed_leaf_gt
            frame rest left
          omega
      | cons nextLevel nextRest =>
          have hparts := Tpl.app.inj h
          have hlevelEq : level = nextLevel := by
            have hleaves := congrArg tplLeaves hparts.1
            rw [tower_tpl_leaves, tower_tpl_leaves] at hleaves
            omega
          subst nextLevel
          obtain ⟨hlevels, hreset⟩ := ih hparts.2
          exact ⟨by simp [hlevels], hreset⟩

/-- At a fixed phase and working counter, the active configuration uniquely
decodes the pair `(stack, resetLevel)`, even when both are allowed to vary. -/
theorem archiveCounterStackStateTerm_stack_reset_injective
    (mode : ArchiveCounterStackMode) (counter : Nat) (suffix : List Tpl)
    {leftLevels rightLevels : List Nat} {leftReset rightReset : Nat}
    (h : archiveCounterStackStateTerm
        ⟨mode, counter, leftReset, leftLevels⟩ suffix =
      archiveCounterStackStateTerm
        ⟨mode, counter, rightReset, rightLevels⟩ suffix) :
    leftLevels = rightLevels ∧ leftReset = rightReset := by
  have hCore := applyLOArguments_suffix_left_injective _ _ suffix h
  have hPayload := (archiveActive_injective hCore).2
  have hSeed := (Tpl.app.inj hPayload).2
  cases mode with
  | phaseA =>
      exact archiveTowerStack_archivedSeed_injective (archiveFrame 2) hSeed
  | phaseB =>
      have hStack :
          archiveTowerStack leftLevels (archiveSeed leftReset (archiveFrame 2)) =
            archiveTowerStack rightLevels (archiveSeed rightReset (archiveFrame 2)) := by
        simpa [archiveCounterStackStateBSeed, archiveCounterStackStateSeed,
          towerZeroIteratorTail] using (Tpl.app.inj hSeed).2
      exact archiveTowerStack_archivedSeed_injective (archiveFrame 2) hStack

/-- No finite machine run can be reinterpreted at its endpoint with a
different saved level or a different positive stack while keeping the same
decoded mode and working counter. -/
theorem archiveCounterStackState_run_no_stack_reset_recode
    (state : ArchiveCounterStackState) (rounds : Nat) (suffix : List Tpl)
    (candidateLevels : List Nat) (candidateReset : Nat)
    (hterm : archiveCounterStackStateTerm
        (archiveCounterStackStateIterate state rounds) suffix =
      archiveCounterStackStateTerm
        { archiveCounterStackStateIterate state rounds with
          resetLevel := candidateReset, levels := candidateLevels } suffix) :
    candidateLevels = (archiveCounterStackStateIterate state rounds).levels ∧
      candidateReset = state.resetLevel := by
  have hdecoded := archiveCounterStackStateTerm_stack_reset_injective
    (archiveCounterStackStateIterate state rounds).mode
    (archiveCounterStackStateIterate state rounds).counter suffix hterm
  rw [archiveCounterStackStateIterate_resetLevel] at hdecoded
  exact ⟨hdecoded.1.symm, hdecoded.2.symm⟩

/-- The selector-1 endpoint cannot also be the next selector's initial
counter/stack state: their saved levels and stack parses differ. -/
theorem archiveCounterStack_selector_increment_endpoint_ne_next_entry
    (suffix : List Tpl) :
    archiveCounterStackStateTerm ⟨.phaseA, 1, 1, [3]⟩ suffix ≠
      archiveCounterStackStateTerm
        (archiveCounterStackInputState (.positive 1)) suffix := by
  intro h
  have hdecoded := archiveCounterStackStateTerm_stack_reset_injective
    .phaseA 1 suffix h
  simp [archiveCounterStackInputState] at hdecoded

/-- An A-phase archived stack seed cannot equal a B-phase seed: the former's
left child is some tower (odd leaf count), while the latter's fixed dispatcher
left child has even leaf count. -/
theorem archiveCounterStack_A_seed_ne_B_seed (frame : Tpl)
    (leftLevels : List Nat) (leftReset : Nat)
    (rightLevels : List Nat) (rightReset : Nat) :
    archiveTowerStack leftLevels (archiveSeed leftReset frame) ≠
      towerZeroIteratorTail (app s frame)
        (archiveTowerStack rightLevels (archiveSeed rightReset frame)) := by
  intro h
  simp only [towerZeroIteratorTail] at h
  cases leftLevels with
  | nil =>
      simp only [archiveTowerStack, archiveSeed] at h
      have hparts := Tpl.app.inj h
      have hleaves := congrArg tplLeaves hparts.1
      rw [tower_tpl_leaves] at hleaves
      simp [tplLeaves, B] at hleaves
      omega
  | cons level rest =>
      simp only [archiveTowerStack] at h
      have hparts := Tpl.app.inj h
      have hleaves := congrArg tplLeaves hparts.1
      rw [tower_tpl_leaves] at hleaves
      simp [tplLeaves, B] at hleaves
      omega

theorem archivePayload_counter_seed_injective
    {left right : Nat} {leftSeed rightSeed : Tpl}
    (h : archivePayload left 2 leftSeed = archivePayload right 2 rightSeed) :
    left = right ∧ leftSeed = rightSeed := by
  have hparts := Tpl.app.inj h
  have hcounterParts := Tpl.app.inj hparts.1
  have hcounter : left = right := by
    have hleaves := congrArg tplLeaves hcounterParts.1
    rw [tower_tpl_leaves, tower_tpl_leaves] at hleaves
    omega
  exact ⟨hcounter, hparts.2⟩

/-- The full state syntax is injective: its active term determines phase,
working counter, stack, and archived reset level. -/
theorem archiveCounterStackStateTerm_fields_injective
    (suffix : List Tpl)
    {leftMode rightMode : ArchiveCounterStackMode}
    {leftCounter rightCounter leftReset rightReset : Nat}
    {leftLevels rightLevels : List Nat}
    (h : archiveCounterStackStateTerm
        ⟨leftMode, leftCounter, leftReset, leftLevels⟩ suffix =
      archiveCounterStackStateTerm
        ⟨rightMode, rightCounter, rightReset, rightLevels⟩ suffix) :
    leftMode = rightMode ∧ leftCounter = rightCounter ∧
      leftLevels = rightLevels ∧ leftReset = rightReset := by
  have hCore := applyLOArguments_suffix_left_injective _ _ suffix h
  have hPayload := (archiveActive_injective hCore).2
  have ⟨hcounter, hseed⟩ := archivePayload_counter_seed_injective hPayload
  cases leftMode <;> cases rightMode
  · have hdecoded := archiveTowerStack_archivedSeed_injective
      (archiveFrame 2) (by simpa [archiveCounterStackStateSeed] using hseed)
    exact ⟨rfl, hcounter, hdecoded.1, hdecoded.2⟩
  · have hneq := archiveCounterStack_A_seed_ne_B_seed (archiveFrame 2)
      leftLevels leftReset rightLevels rightReset
    exact False.elim (hneq (by
      simpa [archiveCounterStackStateSeed, archiveCounterStackStateBSeed] using hseed))
  · have hneq := archiveCounterStack_A_seed_ne_B_seed (archiveFrame 2)
      rightLevels rightReset leftLevels leftReset
    exact False.elim (hneq (by
      simpa [archiveCounterStackStateSeed, archiveCounterStackStateBSeed] using hseed.symm))
  · have hstack :
        archiveTowerStack leftLevels (archiveSeed leftReset (archiveFrame 2)) =
          archiveTowerStack rightLevels (archiveSeed rightReset (archiveFrame 2)) := by
      simpa [archiveCounterStackStateBSeed, archiveCounterStackStateSeed,
        towerZeroIteratorTail] using (Tpl.app.inj hseed).2
    have hdecoded := archiveTowerStack_archivedSeed_injective
      (archiveFrame 2) hstack
    exact ⟨rfl, hcounter, hdecoded.1, hdecoded.2⟩

/-- A finite-run endpoint has no alternative state parse at any phase or
working counter; its saved level is the one chosen at initialization. -/
theorem archiveCounterStackState_run_endpoint_decode
    (state candidate : ArchiveCounterStackState) (rounds : Nat)
    (suffix : List Tpl)
    (hterm : archiveCounterStackStateTerm
        (archiveCounterStackStateIterate state rounds) suffix =
      archiveCounterStackStateTerm candidate suffix) :
    candidate.mode = (archiveCounterStackStateIterate state rounds).mode ∧
      candidate.counter = (archiveCounterStackStateIterate state rounds).counter ∧
      candidate.levels = (archiveCounterStackStateIterate state rounds).levels ∧
      candidate.resetLevel = state.resetLevel := by
  have hdecoded := archiveCounterStackStateTerm_fields_injective suffix hterm
  rw [archiveCounterStackStateIterate_resetLevel] at hdecoded
  exact ⟨hdecoded.1.symm, hdecoded.2.1.symm,
    hdecoded.2.2.1.symm, hdecoded.2.2.2.symm⟩

#print axioms archiveTowerStack_archivedSeed_leaf_gt
#print axioms archiveTowerStack_archivedSeed_injective
#print axioms archiveCounterStackStateTerm_stack_reset_injective
#print axioms archiveCounterStackState_run_no_stack_reset_recode
#print axioms archiveCounterStack_selector_increment_endpoint_ne_next_entry
#print axioms archiveCounterStack_A_seed_ne_B_seed
#print axioms archivePayload_counter_seed_injective
#print axioms archiveCounterStackStateTerm_fields_injective
#print axioms archiveCounterStackState_run_endpoint_decode

theorem archiveReplicate_three_stack_succ (rounds : Nat) :
    List.replicate rounds 3 ++ [3] =
      List.replicate (rounds + 1) 3 := by
  induction rounds with
  | zero => rfl
  | succ rounds ih =>
      rw [List.replicate_succ, List.replicate_succ, List.cons_append, ih]

/-- Repeating the A/B cycle at a fixed saved level pushes exactly one `3`
onto the positive tower stack per cycle. -/
theorem archiveCounterStackStateIterate_cycles (resetLevel : Nat)
    (levels : List Nat) (rounds : Nat) :
    archiveCounterStackStateIterate
      ⟨.phaseA, resetLevel, resetLevel, levels⟩
      (rounds * (2 * resetLevel + 2)) =
        ⟨.phaseA, resetLevel, resetLevel,
          List.replicate rounds 3 ++ levels⟩ := by
  induction rounds with
  | zero => simp [archiveCounterStackStateIterate]
  | succ rounds ih =>
      have hmul : (rounds + 1) * (2 * resetLevel + 2) =
          rounds * (2 * resetLevel + 2) + (2 * resetLevel + 2) := by
        rw [Nat.succ_mul]
      rw [hmul, archiveCounterStackStateIterate_add, ih,
        archiveCounterStackState_cycle_endpoint]
      simp [List.replicate_succ, List.append_assoc]

/-- Closed contraction cost for any number of repeated fixed-level cycles.
The initial stack has length `r`; each round adds four cost units per
previously accumulated stack layer. -/
theorem archiveCounterStackStateRunCost_cycles (resetLevel : Nat)
    (levels : List Nat) (rounds : Nat) :
    archiveCounterStackStateRunCost
      ⟨.phaseA, resetLevel, resetLevel, levels⟩
      (rounds * (2 * resetLevel + 2)) =
        2 * rounds ^ 2 +
          (12 * resetLevel + 4 * levels.length + 24) * rounds := by
  induction rounds with
  | zero => simp [archiveCounterStackStateRunCost]
  | succ rounds ih =>
      let state : ArchiveCounterStackState :=
        ⟨.phaseA, resetLevel, resetLevel, levels⟩
      have hmul : (rounds + 1) * (2 * resetLevel + 2) =
          rounds * (2 * resetLevel + 2) + (2 * resetLevel + 2) := by
        rw [Nat.succ_mul]
      have hiterate := archiveCounterStackStateIterate_cycles
        resetLevel levels rounds
      have hcycleCost : archiveCounterStackStateRunCost
          (archiveCounterStackStateIterate state
            (rounds * (2 * resetLevel + 2)))
          (2 * resetLevel + 2) =
            12 * resetLevel + 4 * (rounds + levels.length) + 26 := by
        rw [hiterate]
        rw [show 2 * resetLevel + 2 =
          resetLevel + resetLevel + 2 by omega]
        rw [archiveCounterStackState_reset_cycle_cost]
        simp only [List.length_append, List.length_replicate]
        omega
      rw [hmul, archiveCounterStackStateRunCost_add, ih,
        hcycleCost]
      ring

/-- A positive selector performs one `c -> c+1` update, then any number of
additional stack cycles at the selected saved level. The closed total cost
is `2k^2 + (12c+40)k + 12c+37`; later cycles grow only the stack and keep
the counter fixed. -/
theorem archiveInvoke_positive_counterStack_increment_orbit_lo_exact
    (counter rounds : Nat) (suffix : List Tpl) :
    let initial : ArchiveCounterStackState :=
      ⟨.phaseA, counter, counter + 1, []⟩
    let final : ArchiveCounterStackState :=
      ⟨.phaseA, counter + 1, counter + 1,
        List.replicate (rounds + 1) 3⟩
    let runSteps := 2 * counter + 3 + rounds * (2 * counter + 4)
    LOStepsExact
      (2 * rounds ^ 2 + (12 * counter + 40) * rounds + 12 * counter + 37)
      (applyLOArguments
        (archiveInvoke (counter + 1) (archiveFrame 2)) suffix)
      (archiveCounterStackStateTerm final
        (archiveCounterStackStateRunHistory initial runSteps ++
          [archiveInvokePositiveUpdateCallback counter 1] ++ suffix)) := by
  dsimp only
  let initial : ArchiveCounterStackState :=
    ⟨.phaseA, counter, counter + 1, []⟩
  let firstSteps := 2 * counter + 3
  let orbitSteps := rounds * (2 * counter + 4)
  let runSteps := firstSteps + orbitSteps
  have hfirstState : archiveCounterStackStateIterate initial firstSteps =
      ⟨.phaseA, counter + 1, counter + 1, [3]⟩ := by
    have h := archiveCounterStackState_reset_cycle_endpoint counter
      (counter + 1) []
    rw [show counter + (counter + 1) + 2 = firstSteps by omega] at h
    simpa [initial, firstSteps] using h
  have hfirstState' : archiveCounterStackStateIterate initial
      (2 * counter + 3) = ⟨.phaseA, counter + 1, counter + 1, [3]⟩ := by
    simpa [firstSteps] using hfirstState
  have hOrbitState := archiveCounterStackStateIterate_cycles
    (counter + 1) [3] rounds
  have hlevels : List.replicate rounds 3 ++ [3] =
      List.replicate (rounds + 1) 3 :=
    archiveReplicate_three_stack_succ rounds
  have hfinalState : archiveCounterStackStateIterate initial runSteps =
      ⟨.phaseA, counter + 1, counter + 1,
        List.replicate (rounds + 1) 3⟩ := by
    dsimp only [runSteps, firstSteps, orbitSteps]
    rw [show 2 * counter + 3 + rounds * (2 * counter + 4) =
        (2 * counter + 3) + rounds * (2 * (counter + 1) + 2) by ring,
      archiveCounterStackStateIterate_add, hfirstState, hOrbitState]
    simpa [hlevels]
  have hfirstCost : archiveCounterStackStateRunCost initial firstSteps =
      12 * counter + 32 := by
    have h := archiveCounterStackState_reset_cycle_cost counter
      (counter + 1) []
    rw [show counter + (counter + 1) + 2 = firstSteps by omega] at h
    have hnum : 6 * counter + 6 * (counter + 1) + 26 =
        12 * counter + 32 := by omega
    simp only [List.length_nil] at h
    rw [hnum] at h
    simpa [initial, firstSteps] using h
  have hOrbitCost := archiveCounterStackStateRunCost_cycles
    (counter + 1) [3] rounds
  simp only [List.length_singleton] at hOrbitCost
  have hrunCost : archiveCounterStackStateRunCost initial runSteps =
      2 * rounds ^ 2 + (12 * counter + 40) * rounds +
        12 * counter + 32 := by
    dsimp only [runSteps, firstSteps, orbitSteps]
    rw [show 2 * counter + 3 + rounds * (2 * counter + 4) =
        (2 * counter + 3) + rounds * (2 * (counter + 1) + 2) by ring,
      archiveCounterStackStateRunCost_add, hfirstCost]
    rw [hfirstState']
    rw [hOrbitCost]
    ring
  have hrun := archiveInvoke_counterStack_input_finite_run_lo_exact
    (.positive counter) runSteps suffix
  simp only [archiveCounterStackInputEntryCost,
    archiveCounterStackInputIndex, archiveCounterStackInputState,
    archiveCounterStackInputHistory] at hrun
  rw [hfinalState, hrunCost] at hrun
  have hcost : 5 +
      (2 * rounds ^ 2 + (12 * counter + 40) * rounds +
        12 * counter + 32) =
        2 * rounds ^ 2 + (12 * counter + 40) * rounds +
          12 * counter + 37 := by ring
  rw [hcost] at hrun
  simpa [initial, runSteps] using hrun

#print axioms archiveCounterStackStateIterate_cycles
#print axioms archiveCounterStackStateRunCost_cycles
#print axioms archiveInvoke_positive_counterStack_increment_orbit_lo_exact

/-- History produced when a zero payload whose seed is the zero-iterator tail
of `seed` immediately reactivates `seed`. -/
def archiveActiveZeroSeedTailReentryHistory (seed : Tpl) : List Tpl :=
  let frame := archiveFrame 2
  let step := app s frame
  let handoffTail := towerZeroIteratorTail step seed
  let payload := archivePayload 0 2 handoffTail
  let outerSeed := app (tower 3) payload
  let outerPredecessor := app (app (tower 1) payload) outerSeed
  let tail := towerZeroIteratorTail step handoffTail
  let pending := app (app step handoffTail) tail
  app (app B step) seed :: tail :: pending :: outerSeed :: outerPredecessor :: []

/-- The second zero boundary closes the handoff from a tail-wrapped seed to
that seed itself in nine exact LO steps. -/
theorem archiveActive_zero_seed_tail_reentry_lo_exact (seed : Tpl)
    (suffix : List Tpl) :
    let frame := archiveFrame 2
    let step := app s frame
    let handoffTail := towerZeroIteratorTail step seed
    let payload := archivePayload 0 2 handoffTail
    LOStepsExact 9
      (applyLOArguments (archiveActive 2 payload) suffix)
      (applyLOArguments (archiveActive 2 seed)
        (archiveActiveZeroSeedTailReentryHistory seed ++ suffix)) := by
  dsimp only
  let frame := archiveFrame 2
  let step := app s frame
  let handoffTail := towerZeroIteratorTail step seed
  let payload := archivePayload 0 2 handoffTail
  let outerSeed := app (tower 3) payload
  let outerPredecessor := app (app (tower 1) payload) outerSeed
  let tail := towerZeroIteratorTail step handoffTail
  let pending := app (app step handoffTail) tail
  let callback := app (app B step) seed
  have hUnfold := archiveActive_positive_zero_payload_unfold_lo_exact
    1 2 handoffTail suffix
  have hPush := s_continuation_push_suffix_lo_exact frame
    (app B step) seed (tail :: pending :: outerSeed :: outerPredecessor :: suffix)
  have hActivate := archiveFrame_activate_suffix_lo_exact 2 seed callback
    (tail :: pending :: outerSeed :: outerPredecessor :: suffix)
  have hPush' :
      LOStepsExact 1
        (applyLOArguments
          (app (app handoffTail tail) pending)
          (outerSeed :: outerPredecessor :: suffix))
        (applyLOArguments
          (app (app frame seed) callback)
          (tail :: pending :: outerSeed :: outerPredecessor :: suffix)) := by
    simpa [handoffTail, tail, pending, step, frame,
      callback, towerZeroIteratorTail, B, applyLOArguments, List.cons_append,
      List.append_assoc] using hPush
  have hActivate' :
      LOStepsExact 1
        (applyLOArguments
          (app (app frame seed) callback)
          (tail :: pending :: outerSeed :: outerPredecessor :: suffix))
        (applyLOArguments (archiveActive 2 seed)
          (callback :: tail :: pending :: outerSeed :: outerPredecessor :: suffix)) := by
    simpa [frame, callback, archiveFrame, applyLOArguments_append,
      applyLOArguments, List.cons_append, List.append_assoc] using hActivate
  have hUnfold' :
      LOStepsExact 7
        (applyLOArguments (archiveActive 2 payload) suffix)
        (applyLOArguments
          (app (app handoffTail tail) pending)
          (outerSeed :: outerPredecessor :: suffix)) := by
    simpa [payload, frame, step, handoffTail, outerSeed,
      outerPredecessor, tail, pending, archivePayload, archiveActive,
      archiveFrame, towerZeroIteratorTail, tower, B, applyLOArguments,
      List.cons_append, List.append_assoc] using hUnfold
  have htotal := loStepsExact_trans hUnfold'
    (loStepsExact_trans hPush' hActivate')
  simpa [frame, step, handoffTail, payload, outerSeed, outerPredecessor,
    tail, pending, callback, archiveActiveZeroSeedTailReentryHistory,
    archivePayload, archiveActive, archiveFrame, towerZeroIteratorTail,
    tower, B, applyLOArguments, List.cons_append, List.append_assoc] using htotal

/-- Exact selected-path pop for a counter-encoded positive stack head. The
head value counts down, the archived reset count is drained, and the zero
callback reactivates the residual tower stack. All records and the caller
suffix are retained. This is a pop macro, not yet a closed machine with a
matching push and state-label discipline. -/
theorem archiveActive_counterStack_pop_lo_exact
    (head resetLevel : Nat) (levels : List Nat)
    (hpositive : ∀ level, level ∈ levels → 0 < level)
    (suffix : List Tpl) :
    let frame := archiveFrame 2
    let base := archiveSeed resetLevel frame
    let seed := archiveTowerStack levels base
    let handoffTail := towerZeroIteratorTail (app s frame) seed
    LOStepsExact
      (6 * head + 6 * resetLevel + 2 * levels.length + 20)
      (applyLOArguments
        (archiveActive 2 (archivePayload head 2 seed)) suffix)
      (applyLOArguments (archiveActive 2 seed)
        (archiveActiveZeroSeedTailReentryHistory seed ++
          archivePositivePayloadCountdownHistory 1 resetLevel handoffTail ++
          (app handoffTail (archivePayload resetLevel 2 handoffTail) ::
            archiveTowerStackApplicationHistory levels base handoffTail ++
              app (app (app s frame) seed) handoffTail ::
                app (tower 3) (archivePayload 0 2 seed) ::
                  app (app (tower 1) (archivePayload 0 2 seed))
                    (app (tower 3) (archivePayload 0 2 seed)) ::
                    archivePositivePayloadCountdownHistory 1 head seed) ++ suffix)) := by
  dsimp only
  let frame := archiveFrame 2
  let base := archiveSeed resetLevel frame
  let seed := archiveTowerStack levels base
  let step := app s frame
  let handoffTail := towerZeroIteratorTail step seed
  let zeroPayload := archivePayload 0 2 seed
  let outerSeed := app (tower 3) zeroPayload
  let outerPredecessor := app (app (tower 1) zeroPayload) outerSeed
  let pending := app (app step seed) handoffTail
  let resetPayload := archivePayload resetLevel 2 handoffTail
  let stackHistory := app handoffTail resetPayload ::
    archiveTowerStackApplicationHistory levels base handoffTail ++
      pending :: outerSeed :: outerPredecessor :: []
  let headHistory := archivePositivePayloadCountdownHistory 1 head seed
  let resetHistory := archivePositivePayloadCountdownHistory 1 resetLevel handoffTail
  let tailHistory := archiveActiveZeroSeedTailReentryHistory seed
  have hHead := archiveActive_positive_payload_countdown_lo_exact
    1 head seed suffix
  have hStack := archiveActive_zero_towerStack_archived_seed_reentry_lo_exact
    resetLevel levels hpositive (headHistory ++ suffix)
  have hReset := archiveActive_positive_payload_countdown_lo_exact
    1 resetLevel handoffTail (stackHistory ++ headHistory ++ suffix)
  have hTail := archiveActive_zero_seed_tail_reentry_lo_exact seed
    (resetHistory ++ stackHistory ++ headHistory ++ suffix)
  have hHead' :
      LOStepsExact (6 * head)
        (applyLOArguments
          (archiveActive 2 (archivePayload head 2 seed)) suffix)
        (applyLOArguments (archiveActive 2 zeroPayload)
          (headHistory ++ suffix)) := by
    simpa [zeroPayload, archivePayload, archiveActive,
      archivePositivePayloadCountdownHistory,
      archivePositivePayloadHistory, Nat.reduceAdd] using hHead
  have hStack' :
      LOStepsExact (2 * levels.length + 11)
        (applyLOArguments (archiveActive 2 zeroPayload)
          (headHistory ++ suffix))
        (applyLOArguments (archiveActive 2 resetPayload)
          (stackHistory ++ headHistory ++ suffix)) := by
    simpa [frame, base, seed, step, handoffTail, zeroPayload, outerSeed,
      outerPredecessor, pending, resetPayload, stackHistory,
      archiveSeed, archivePayload, archiveActive, archiveFrame,
      archiveTowerStackApplicationHistory, towerZeroIteratorTail,
      tower, B, List.append_assoc, List.cons_append] using hStack
  have hReset' :
      LOStepsExact (6 * resetLevel)
        (applyLOArguments (archiveActive 2 resetPayload)
          (stackHistory ++ headHistory ++ suffix))
        (applyLOArguments (archiveActive 2 (archivePayload 0 2 handoffTail))
          (resetHistory ++ stackHistory ++ headHistory ++ suffix)) := by
    simpa [resetPayload, archivePayload, archiveActive,
      archivePositivePayloadCountdownHistory,
      archivePositivePayloadHistory, Nat.reduceAdd] using hReset
  have hTail' :
      LOStepsExact 9
        (applyLOArguments (archiveActive 2 (archivePayload 0 2 handoffTail))
          (resetHistory ++ stackHistory ++ headHistory ++ suffix))
        (applyLOArguments (archiveActive 2 seed)
          (tailHistory ++ resetHistory ++ stackHistory ++ headHistory ++ suffix)) := by
    simpa [frame, step, handoffTail, zeroPayload, tailHistory,
      archivePayload, archiveActive, archiveFrame,
      archiveActiveZeroSeedTailReentryHistory, towerZeroIteratorTail,
      tower, B, List.append_assoc, List.cons_append] using hTail
  have htotal := loStepsExact_trans hHead'
    (loStepsExact_trans hStack' (loStepsExact_trans hReset' hTail'))
  have hcost : 6 * head + (2 * levels.length + 11 +
      (6 * resetLevel + 9)) =
        6 * head + 6 * resetLevel + 2 * levels.length + 20 := by omega
  rw [hcost] at htotal
  simpa [frame, base, seed, step, handoffTail, zeroPayload,
    outerSeed, outerPredecessor, pending, resetPayload, stackHistory,
    headHistory, resetHistory, tailHistory,
    archiveActiveZeroSeedTailReentryHistory, archivePositivePayloadCountdownHistory,
    archivePositivePayloadHistory, archiveTowerStackApplicationHistory,
    archiveSeed, archivePayload, archiveActive, archiveFrame,
    archiveTowerStack, towerZeroIteratorTail, tower, B,
    List.append_assoc, List.cons_append, Nat.reduceAdd] using htotal

#print axioms archiveActive_zero_seed_tail_reentry_lo_exact
#print axioms archiveActive_counterStack_pop_lo_exact

/-- The counter-encoded pop is followed by the archived-stack unroll. For a
legal A state, this factors the known reset cycle through a bare active stack
term; the continuation then reloads the saved level and pushes a `3` layer. -/
theorem archiveCounterStackState_reset_cycle_pop_unroll_lo_exact
    (head resetLevel : Nat) (levels : List Nat)
    (hpositive : ∀ level, level ∈ levels → 0 < level)
    (suffix : List Tpl) :
    let initial : ArchiveCounterStackState :=
      ⟨.phaseA, head, resetLevel, levels⟩
    let final : ArchiveCounterStackState :=
      ⟨.phaseA, resetLevel, resetLevel, 3 :: levels⟩
    ∃ popHistory unrollHistory,
      LOStepsExact
        (6 * head + 6 * resetLevel + 2 * levels.length + 20)
        (archiveCounterStackStateTerm initial suffix)
        (applyLOArguments
          (archiveActive 2
            (archiveTowerStack levels
              (archiveSeed resetLevel (archiveFrame 2))))
          (popHistory ++ suffix)) ∧
      LOStepsExact (2 * levels.length + 6)
        (applyLOArguments
          (archiveActive 2
            (archiveTowerStack levels
              (archiveSeed resetLevel (archiveFrame 2))))
          (popHistory ++ suffix))
        (archiveCounterStackStateTerm final
          (unrollHistory ++ popHistory ++ suffix)) := by
  dsimp only
  let frame := archiveFrame 2
  let base := archiveSeed resetLevel frame
  let seed := archiveTowerStack levels base
  let step := app s frame
  let handoffTail := towerZeroIteratorTail step seed
  let zeroPayload := archivePayload 0 2 seed
  let outerSeed := app (tower 3) zeroPayload
  let outerPredecessor := app (app (tower 1) zeroPayload) outerSeed
  let pending := app (app step seed) handoffTail
  let resetPayload := archivePayload resetLevel 2 handoffTail
  let stackHistory := app handoffTail resetPayload ::
    archiveTowerStackApplicationHistory levels base handoffTail ++
      pending :: outerSeed :: outerPredecessor :: []
  let headHistory := archivePositivePayloadCountdownHistory 1 head seed
  let resetHistory := archivePositivePayloadCountdownHistory 1 resetLevel handoffTail
  let tailHistory := archiveActiveZeroSeedTailReentryHistory seed
  let popHistory := tailHistory ++ resetHistory ++ stackHistory ++ headHistory
  let unrollOuterSeed := app (tower 3) seed
  let unrollPredecessor := archivePayload resetLevel 2 unrollOuterSeed
  let unrollOuterPredecessor :=
    app (app (tower 1) seed) unrollOuterSeed
  let unrollHistory := app unrollOuterSeed unrollPredecessor ::
    archiveTowerStackApplicationHistory levels base unrollOuterSeed ++
      unrollOuterPredecessor :: []
  have hPop := archiveActive_counterStack_pop_lo_exact
    head resetLevel levels hpositive suffix
  have hUnroll := archiveActive_towerStack_archived_seed_counter_unroll_lo_exact
    resetLevel levels hpositive (popHistory ++ suffix)
  refine ⟨popHistory, unrollHistory, ?_, ?_⟩
  · simpa [frame, base, seed, step, handoffTail, zeroPayload,
      outerSeed, outerPredecessor, pending, resetPayload, stackHistory,
      headHistory, resetHistory, tailHistory, popHistory,
      archiveCounterStackStateTerm, archiveCounterStackStateSeed,
      archiveActiveZeroSeedTailReentryHistory,
      archivePositivePayloadCountdownHistory,
      archivePositivePayloadHistory, archiveTowerStackApplicationHistory,
      archiveSeed, archivePayload, archiveActive, archiveFrame,
      archiveTowerStack, towerZeroIteratorTail, tower, B,
      List.append_assoc, List.cons_append, Nat.reduceAdd] using hPop
  · simpa [frame, base, seed, unrollOuterSeed,
      unrollPredecessor, unrollOuterPredecessor, unrollHistory,
      archiveCounterStackStateTerm, archiveCounterStackStateSeed,
      archiveSeed, archivePayload, archiveActive, archiveFrame,
      archiveTowerStack, tower, B, List.append_assoc,
      List.cons_append, Nat.reduceAdd] using hUnroll

#print axioms archiveCounterStackState_reset_cycle_pop_unroll_lo_exact

/-- The four records retained while a positive active pair closes its own
zero-iterator tail. -/
def archiveActiveTowerStackOneReentryHistory (levels : List Nat) : List Tpl :=
  let seed := archiveTowerStack levels (archiveFrame 2)
  let step := app s (archiveFrame 2)
  let tail := towerZeroIteratorTail step seed
  let next := app (tower 3) tail
  let callback := app (app (tower 1) tail) next
  let zeroPayload := archivePayload 0 2 seed
  let outerSeed := app (tower 3) zeroPayload
  let outerPredecessor := app (app (tower 1) zeroPayload) outerSeed
  let pending := app (app step seed) tail
  [app (app B step) seed, next, callback] ++
    archiveTowerStackApplicationHistory levels (archiveFrame 2) tail ++
      [pending, outerSeed, outerPredecessor] ++
        archivePositivePayloadHistory 1 0 seed

/-- A positive level-two active pair applied to its zero-iterator tail
re-enters the original seed in four exact contractions. -/
theorem archiveActive_towerZeroIteratorTail_reentry_lo_exact
    (seed : Tpl) (suffix : List Tpl) :
    let frame := archiveFrame 2
    let step := app s frame
    let tail := towerZeroIteratorTail step seed
    let next := app (tower 3) tail
    let callback := app (app (tower 1) tail) next
    LOStepsExact 4
      (applyLOArguments (archiveActive 2 tail) suffix)
      (applyLOArguments (archiveActive 2 seed)
        ([app (app B step) seed, next, callback] ++ suffix)) := by
  dsimp only
  let frame := archiveFrame 2
  let step := app s frame
  let tail := towerZeroIteratorTail step seed
  let next := app (tower 3) tail
  let callback := app (app (tower 1) tail) next
  let copied := app (app B step) seed
  have hiterate := archiveTower_positive_iterator_suffix_lo_exact
    1 tail next suffix
  have hpush := s_continuation_push_suffix_lo_exact frame
    (app B step) seed (next :: callback :: suffix)
  have hactivate := archiveFrame_activate_suffix_lo_exact 2 seed copied
    (next :: callback :: suffix)
  have hpush' :
      LOStepsExact 1
        (applyLOArguments (app (app tail next) callback) suffix)
        (applyLOArguments (app (app frame seed) copied)
          (next :: callback :: suffix)) := by
    simpa [tail, step, frame, copied, towerZeroIteratorTail, B,
      applyLOArguments, List.cons_append, List.append_assoc] using hpush
  have hactivate' :
      LOStepsExact 1
        (applyLOArguments (app (app frame seed) copied)
          (next :: callback :: suffix))
        (applyLOArguments (archiveActive 2 seed)
          (copied :: next :: callback :: suffix)) := by
    simpa [frame, copied, archiveFrame, applyLOArguments,
      List.cons_append, List.append_assoc] using hactivate
  have htotal := loStepsExact_trans hiterate
    (loStepsExact_trans hpush' hactivate')
  simpa [frame, step, tail, next, callback, copied,
    archiveActive, archiveFrame, towerZeroIteratorTail,
    archiveTower_positive_iterator_suffix_lo_exact,
    applyLOArguments, List.cons_append, List.append_assoc,
    tower, B] using htotal

/-- A level-two count-one branch whose seed is itself a positive tower stack
over the matching frame re-enters the same stack. The stack is exposed with
two contractions per layer; the final four contractions close the generated
zero-iterator tail. Exact history and arbitrary caller suffix are retained. -/
theorem archiveActive_counter_one_towerStack_reentry_lo_exact
    (levels : List Nat)
    (hpositive : ∀ level, level ∈ levels → 0 < level)
    (suffix : List Tpl) :
    let frame := archiveFrame 2
    let seed := archiveTowerStack levels frame
    let payload := archivePayload 1 2 seed
    ∃ history, history = archiveActiveTowerStackOneReentryHistory levels ∧
      LOStepsExact (18 + 2 * levels.length)
      (applyLOArguments (archiveActive 2 payload) suffix)
      (applyLOArguments (archiveActive 2 seed) (history ++ suffix)) := by
  dsimp only
  let frame := archiveFrame 2
  let seed := archiveTowerStack levels frame
  let payload := archivePayload 1 2 seed
  let zeroPayload := archivePayload 0 2 seed
  let firstHistory := archivePositivePayloadHistory 1 0 seed
  let outerSeed := app (tower 3) zeroPayload
  let outerPredecessor := app (app (tower 1) zeroPayload) outerSeed
  let step := app s frame
  let tail := towerZeroIteratorTail step seed
  let pending := app (app step seed) tail
  let stackHistory := archiveTowerStackApplicationHistory levels frame tail
  let next := app (tower 3) tail
  let callback := app (app (tower 1) tail) next
  let copied := app (app B step) seed
  let returnHistory := [copied, next, callback]
  let history := returnHistory ++ stackHistory ++
    [pending, outerSeed, outerPredecessor] ++ firstHistory
  have hdecrement := archiveActive_positive_payload_decrement_lo_exact
    1 0 seed suffix
  have hunfold := archiveActive_positive_zero_payload_unfold_lo_exact
    1 2 seed (firstHistory ++ suffix)
  have hstack := archiveTowerStack_frame_activate_suffix_lo_exact
    2 levels hpositive tail pending
    (outerSeed :: outerPredecessor :: firstHistory ++ suffix)
  have hreturn := archiveActive_towerZeroIteratorTail_reentry_lo_exact
    seed (stackHistory ++
      (pending :: outerSeed :: outerPredecessor :: firstHistory ++ suffix))
  have hdecrement' :
      LOStepsExact 6
        (applyLOArguments (archiveActive 2 payload) suffix)
        (applyLOArguments (archiveActive 2 zeroPayload)
          (firstHistory ++ suffix)) := by
    simpa [payload, zeroPayload, firstHistory, archivePayload,
      archiveActive, archivePositivePayloadHistory] using hdecrement
  have hunfold' :
      LOStepsExact 7
        (applyLOArguments (archiveActive 2 zeroPayload)
          (firstHistory ++ suffix))
        (applyLOArguments (app (app seed tail) pending)
          (outerSeed :: outerPredecessor :: firstHistory ++ suffix)) := by
    simpa [zeroPayload, step, tail, pending, outerSeed, outerPredecessor,
      frame, firstHistory, archivePayload, archiveActive, towerZeroIteratorTail,
      tower, B, applyLOArguments, List.cons_append, List.append_assoc] using
        hunfold
  have hstack' :
      LOStepsExact (2 * levels.length + 1)
        (applyLOArguments (app seed tail)
          (pending :: outerSeed :: outerPredecessor :: firstHistory ++ suffix))
        (applyLOArguments (archiveActive 2 tail)
          (stackHistory ++ pending :: outerSeed :: outerPredecessor ::
            firstHistory ++ suffix)) := by
    simpa [seed, frame, stackHistory, archiveTowerStackHistory,
      archiveTowerStackApplicationHistory, archiveTowerStack,
      archiveTowerStackHistory_eq_applicationHistory,
      applyLOArguments, List.append_assoc] using hstack
  have hreturn' :
      LOStepsExact 4
        (applyLOArguments (archiveActive 2 tail)
          (stackHistory ++ pending :: outerSeed :: outerPredecessor ::
            firstHistory ++ suffix))
        (applyLOArguments (archiveActive 2 seed)
          (returnHistory ++ stackHistory ++ pending :: outerSeed ::
            outerPredecessor :: firstHistory ++ suffix)) := by
    simpa [tail, next, callback, returnHistory, step, frame,
      archiveActiveTowerStackOneReentryHistory, applyLOArguments,
      List.append_assoc] using hreturn
  have htotal := loStepsExact_trans hdecrement'
    (loStepsExact_trans hunfold'
      (loStepsExact_trans hstack' hreturn'))
  have hcost : 6 + (7 + ((2 * levels.length + 1) + 4)) =
      18 + 2 * levels.length := by omega
  rw [hcost] at htotal
  refine ⟨history, ?_, ?_⟩
  · simp [history, returnHistory, stackHistory, frame, seed, firstHistory, zeroPayload,
      step, tail, pending, outerSeed, outerPredecessor, next, callback, copied,
      archiveActiveTowerStackOneReentryHistory,
      archivePositivePayloadHistory]
  · simpa [history, returnHistory] using htotal

#print axioms archiveActive_towerZeroIteratorTail_reentry_lo_exact
#print axioms archiveActive_counter_one_towerStack_reentry_lo_exact

/-- A zero tower wrapper redirects the pending tail through its own
five-contraction iterator. The tail's S continuation then activates the
original seed in two more contractions, while preserving an arbitrary
caller suffix. -/
theorem archiveActive_zeroTowerStack_tail_reentry_lo_exact
    (inner seed : Tpl) (suffix : List Tpl) :
    let frame := archiveFrame 2
    let step := app s frame
    let tail := towerZeroIteratorTail step seed
    let tail' := towerZeroIteratorTail inner tail
    let innerCall := app (app inner tail) tail'
    let copied := app (app B step) seed
    LOStepsExact 7
      (applyLOArguments (app (app (tower 0) inner) tail)
        suffix)
      (applyLOArguments (archiveActive 2 seed)
        ([copied, tail', innerCall] ++ suffix)) := by
  dsimp only
  let frame := archiveFrame 2
  let step := app s frame
  let tail := towerZeroIteratorTail step seed
  let tail' := towerZeroIteratorTail inner tail
  let innerCall := app (app inner tail) tail'
  let copied := app (app B step) seed
  have hzero := tower_zero_iterator_suffix_lo_exact inner tail
    suffix
  have hzero' :
      LOStepsExact 5
        (applyLOArguments (app (app (tower 0) inner) tail)
          suffix)
        (applyLOArguments (app (app tail tail') innerCall)
          suffix) := by
    simpa [tail', innerCall, towerZeroIteratorTail,
      applyLOArguments, List.cons_append, List.append_assoc] using hzero
  have hpush := s_continuation_push_suffix_lo_exact frame
    (app B step) seed (tail' :: innerCall :: suffix)
  have hactivate := archiveFrame_activate_suffix_lo_exact 2 seed copied
    (tail' :: innerCall :: suffix)
  have hpush' :
      LOStepsExact 1
        (applyLOArguments (app (app tail tail') innerCall)
          suffix)
        (applyLOArguments (app (app frame seed) copied)
          (tail' :: innerCall :: suffix)) := by
    simpa [tail, tail', step, frame, copied, towerZeroIteratorTail,
      B, applyLOArguments, List.cons_append, List.append_assoc] using hpush
  have hactivate' :
      LOStepsExact 1
        (applyLOArguments (app (app frame seed) copied)
          (tail' :: innerCall :: suffix))
        (applyLOArguments (archiveActive 2 seed)
          (copied :: tail' :: innerCall :: suffix)) := by
    simpa [frame, copied, archiveFrame, applyLOArguments,
      List.cons_append, List.append_assoc] using hactivate
  simpa [frame, step, tail, tail', innerCall, copied,
    archiveActive, archiveFrame, towerZeroIteratorTail, tower, B,
    applyLOArguments, List.cons_append, List.append_assoc] using
      loStepsExact_trans hzero' (loStepsExact_trans hpush' hactivate')

#print axioms archiveActive_zeroTowerStack_tail_reentry_lo_exact

private theorem archiveTowerStack_append (left right : List Nat) (frame : Tpl) :
    archiveTowerStack (left ++ right) frame =
      archiveTowerStack left (archiveTowerStack right frame) := by
  induction left with
  | nil => rfl
  | cons level rest ih => simp [archiveTowerStack, ih]

/-- The target-one counter branch re-enters the same archived stack whenever
its first zero tower occurs after a positive prefix. The zero layer absorbs
the entire remaining stack into the continuation, so the cost depends on the
prefix only; every generated record and caller argument remains in order. -/
theorem archiveActive_counter_one_towerStack_firstZero_reentry_lo_exact
    (positivePrefix rest : List Nat)
    (hpositive : ∀ level, level ∈ positivePrefix → 0 < level)
    (suffix : List Tpl) :
    let frame := archiveFrame 2
    let levels := positivePrefix ++ (0 :: rest)
    let seed := archiveTowerStack levels frame
    let payload := archivePayload 1 2 seed
    let firstHistory := archivePositivePayloadHistory 1 0 seed
    let base := archiveTowerStack (0 :: rest) frame
    let step := app s frame
    let tail := towerZeroIteratorTail step seed
    let tail' := towerZeroIteratorTail (archiveTowerStack rest frame) tail
    let pending := app (app step seed) tail
    let innerCall := app (app (archiveTowerStack rest frame) tail) tail'
    let copied := app (app B step) seed
    let prefixHistory := archiveTowerStackApplicationHistory positivePrefix base tail
    let history := [copied, tail', innerCall] ++ prefixHistory ++
      pending :: app (tower 3) (archivePayload 0 2 seed) ::
        app (app (tower 1) (archivePayload 0 2 seed))
          (app (tower 3) (archivePayload 0 2 seed)) :: firstHistory
    ∃ generated, generated = history ∧
      LOStepsExact (20 + 2 * positivePrefix.length)
        (applyLOArguments (archiveActive 2 payload) suffix)
        (applyLOArguments (archiveActive 2 seed) (generated ++ suffix)) := by
  dsimp only
  let frame := archiveFrame 2
  let levels := positivePrefix ++ (0 :: rest)
  let seed := archiveTowerStack levels frame
  let payload := archivePayload 1 2 seed
  let zeroPayload := archivePayload 0 2 seed
  let firstHistory := archivePositivePayloadHistory 1 0 seed
  let base := archiveTowerStack (0 :: rest) frame
  let step := app s frame
  let tail := towerZeroIteratorTail step seed
  let tail' := towerZeroIteratorTail (archiveTowerStack rest frame) tail
  let pending := app (app step seed) tail
  let innerCall := app (app (archiveTowerStack rest frame) tail) tail'
  let copied := app (app B step) seed
  let outerSeed := app (tower 3) zeroPayload
  let outerPredecessor := app (app (tower 1) zeroPayload) outerSeed
  let prefixHistory := archiveTowerStackApplicationHistory positivePrefix base tail
  let history := [copied, tail', innerCall] ++ prefixHistory ++
    pending :: outerSeed :: outerPredecessor :: firstHistory
  have hdecrement := archiveActive_positive_payload_decrement_lo_exact
    1 0 seed suffix
  have hunfold := archiveActive_positive_zero_payload_unfold_lo_exact
    1 2 seed (firstHistory ++ suffix)
  have hpeel := archiveTowerStack_application_suffix_lo_exact
    positivePrefix base tail hpositive
    (pending :: outerSeed :: outerPredecessor :: firstHistory ++ suffix)
  have hzero := archiveActive_zeroTowerStack_tail_reentry_lo_exact
    (archiveTowerStack rest frame) seed
    (prefixHistory ++ pending :: outerSeed :: outerPredecessor ::
      firstHistory ++ suffix)
  have hdecrement' :
      LOStepsExact 6
        (applyLOArguments (archiveActive 2 payload) suffix)
        (applyLOArguments (archiveActive 2 zeroPayload)
          (firstHistory ++ suffix)) := by
    simpa [payload, zeroPayload, firstHistory, archivePayload,
      archiveActive, archivePositivePayloadHistory] using hdecrement
  have hunfold' :
      LOStepsExact 7
        (applyLOArguments (archiveActive 2 zeroPayload)
          (firstHistory ++ suffix))
        (applyLOArguments (app (app seed tail) pending)
          (outerSeed :: outerPredecessor :: firstHistory ++ suffix)) := by
    simpa [zeroPayload, step, tail, pending, outerSeed, outerPredecessor,
      frame, firstHistory, archivePayload, archiveActive,
      towerZeroIteratorTail, tower, B, applyLOArguments,
      List.cons_append, List.append_assoc] using hunfold
  have hpeel' :
      LOStepsExact (2 * positivePrefix.length)
        (applyLOArguments (app seed tail)
          (pending :: outerSeed :: outerPredecessor :: firstHistory ++ suffix))
        (applyLOArguments (app base tail)
          (prefixHistory ++ pending :: outerSeed :: outerPredecessor ::
            firstHistory ++ suffix)) := by
    simpa [seed, levels, base, prefixHistory, archiveTowerStack,
      archiveTowerStack_append,
      archiveTowerStackApplicationHistory, applyLOArguments,
      List.cons_append, List.append_assoc] using hpeel
  have hzero' :
      LOStepsExact 7
        (applyLOArguments
          (app (app (tower 0) (archiveTowerStack rest frame)) tail)
          (prefixHistory ++ pending :: outerSeed :: outerPredecessor ::
            firstHistory ++ suffix))
        (applyLOArguments (archiveActive 2 seed)
          ([copied, tail', innerCall] ++ prefixHistory ++
            pending :: outerSeed :: outerPredecessor :: firstHistory ++ suffix)) := by
    simpa [base, tail, tail', pending, innerCall, copied, step, frame,
      archiveTowerStack, archiveActive, archiveFrame,
      towerZeroIteratorTail, tower, B, applyLOArguments,
      List.cons_append, List.append_assoc] using hzero
  have htotal := loStepsExact_trans hdecrement'
    (loStepsExact_trans hunfold' (loStepsExact_trans hpeel' hzero'))
  have hcost : 6 + (7 + (2 * positivePrefix.length + 7)) =
      20 + 2 * positivePrefix.length := by omega
  rw [hcost] at htotal
  refine ⟨history, ?_, ?_⟩
  · rfl
  · simpa [history, outerSeed, outerPredecessor,
      List.append_assoc, List.cons_append] using htotal

#print axioms archiveActive_counter_one_towerStack_firstZero_reentry_lo_exact

/-- A positive payload count can be fully drained before the first zero stack
layer redirects control back to the same archived stack. Each extra count
unit costs six contractions; the first-zero corridor and its complete
generated history are preserved together with the caller suffix. -/
theorem archiveActive_counter_towerStack_firstZero_reentry_lo_exact
    (countMinusOne : Nat) (positivePrefix rest : List Nat)
    (hpositive : ∀ level, level ∈ positivePrefix → 0 < level)
    (suffix : List Tpl) :
    let frame := archiveFrame 2
    let levels := positivePrefix ++ (0 :: rest)
    let seed := archiveTowerStack levels frame
    ∃ history,
      LOStepsExact (6 * countMinusOne + 20 + 2 * positivePrefix.length)
        (applyLOArguments
          (archiveActive 2
            (archivePayload (countMinusOne + 1) 2 seed)) suffix)
        (applyLOArguments (archiveActive 2 seed) (history ++ suffix)) := by
  induction countMinusOne generalizing suffix with
  | zero =>
      obtain ⟨history, _, hpath⟩ :=
        archiveActive_counter_one_towerStack_firstZero_reentry_lo_exact
          positivePrefix rest hpositive suffix
      exact ⟨history, by simpa using hpath⟩
  | succ countMinusOne ih =>
      let frame := archiveFrame 2
      let levels := positivePrefix ++ (0 :: rest)
      let seed := archiveTowerStack levels frame
      let decrementHistory :=
        archivePositivePayloadHistory 1 (countMinusOne + 1) seed
      have hdecrement := archiveActive_positive_payload_decrement_lo_exact
        1 (countMinusOne + 1) seed suffix
      have hrest := ih
        (suffix := decrementHistory ++ suffix)
      obtain ⟨restHistory, hrestPath⟩ := hrest
      have hcost :
          6 + (6 * countMinusOne + 20 + 2 * positivePrefix.length) =
            6 * (countMinusOne + 1) + 20 + 2 * positivePrefix.length := by
        omega
      refine ⟨restHistory ++ decrementHistory, ?_⟩
      have htotal := loStepsExact_trans hdecrement hrestPath
      rw [hcost] at htotal
      simpa [frame, levels, seed, decrementHistory, archivePayload,
        applyLOArguments, List.append_assoc] using htotal

#print axioms archiveActive_counter_towerStack_firstZero_reentry_lo_exact

end Lemora.PureS.B06ArchiveDispatch
