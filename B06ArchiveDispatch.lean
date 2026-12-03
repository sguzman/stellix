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

def archivePositivePayloadHistory (m k : Nat) (seed : Tpl) : List Tpl :=
  let current := archivePayload (k + 1) (m + 1) seed
  let predecessor := archivePayload k (m + 1) seed
  let outerSeed := app (tower (m + 2)) current
  let outerPredecessor := app (app (tower m) current) outerSeed
  [app seed predecessor, outerSeed, outerPredecessor]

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

#print axioms archiveInvoke_frame_lo
#print axioms archiveInvoke_frame_suffix_lo
#print axioms archiveFrame_activate_lo
#print axioms archiveFrame_activate_suffix_lo
#print axioms archiveFrame_activate_one_trailing_lo
#print axioms archiveTower_positive_iterator_suffix_lo
#print axioms archiveActive_positive_iterator_suffix_lo
#print axioms archiveActive_zero_iterator_suffix_lo
#print axioms archiveActive_positive_payload_decrement_lo
#print axioms archiveActive_zero_payload_decrement_lo
#print axioms archiveInvoke_zero_lo
#print axioms archiveInvoke_positive_lo
#print axioms archiveInvoke_positive_suffix_lo
#print axioms archivePositive_continuation_activate_lo
#print axioms archiveInvoke_zero_callback_lo
#print axioms archiveInvoke_zero_callback_suffix_lo
#print axioms archiveZeroCallback_continuation_activate_lo
#print axioms archiveInvoke_head_signal
#print axioms archiveInvoke_retains_marker
#print axioms archivePositive_residual_spineArgs
#print axioms archiveZeroCallback_residual_spineArgs
#print axioms archivePositive_ne_zeroCallback

end Lemora.PureS.B06ArchiveDispatch
