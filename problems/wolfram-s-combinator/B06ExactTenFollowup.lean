import B06ArchiveDispatch

namespace Lemora.PureS.B06ArchiveDispatch

open Lemora.PureS.A01
open Tpl

/-!
The exact-ten two-level follow-up lives in a small B06 module because the
main archive file's existing private ninth-residual constructor is not
exported. This module states the residual locally and composes with the
public exact-nine theorem; no peer or shared foundation files are changed.
-/

private def positiveTwoLevelAfterNinth
    (predecessor tailLevel frameLabel : Nat) (payload : Tpl)
    (sourceSuffix : List Tpl) : Tpl :=
  let frame := archiveFrame frameLabel
  let x := app (tower 3) payload
  let q := app (app (tower tailLevel) frame) x
  let z := app (app (tower predecessor)
    (archiveTowerStack [tailLevel + 1] frame)) x
  let y := app (app (tower 1) payload) x
  match frameLabel with
  | 0 =>
      let a := app (tower 1) x
      applyLOArguments
        (app (app (app s (app B x)) (app x (app B x))) a)
        (q :: z :: y :: sourceSuffix)
  | k + 1 =>
      let a := app (tower (k + 2)) x
      applyLOArguments
        (app (app x a) (app (app (tower k) x) a))
        (q :: z :: y :: sourceSuffix)

private def positiveTwoLevelAfterTenth
    (predecessor tailLevel frameLabel : Nat) (payload : Tpl)
    (sourceSuffix : List Tpl) : Tpl :=
  let frame := archiveFrame frameLabel
  let x := app (tower 3) payload
  let q := app (app (tower tailLevel) frame) x
  let z := app (app (tower predecessor)
    (archiveTowerStack [tailLevel + 1] frame)) x
  let y := app (app (tower 1) payload) x
  match frameLabel with
  | 0 =>
      let a := app (tower 1) x
      applyLOArguments
        (app (app (app B x) a)
          (app (app x (app B x)) a))
        (q :: z :: y :: sourceSuffix)
  | k + 1 =>
      let a := app (tower (k + 2)) x
      let nextHead := app (app s payload)
        (app (tower 2) payload)
      applyLOArguments nextHead
        (a :: app (app (tower k) x) a :: q :: z :: y :: sourceSuffix)

private def positiveTwoLevelAfterEleventh
    (predecessor tailLevel frameLabel : Nat) (payload : Tpl)
    (sourceSuffix : List Tpl) : Tpl :=
  let frame := archiveFrame frameLabel
  let x := app (tower 3) payload
  let q := app (app (tower tailLevel) frame) x
  let z := app (app (tower predecessor)
    (archiveTowerStack [tailLevel + 1] frame)) x
  let y := app (app (tower 1) payload) x
  match frameLabel with
  | 0 =>
      let a := app (tower 1) x
      let nextHead := app (app s a) (app x a)
      let rest := app (app x (app B x)) a
      applyLOArguments nextHead (rest :: q :: z :: y :: sourceSuffix)
  | k + 1 =>
      let a := app (tower (k + 2)) x
      let nextHead := app (app payload a) (app (app (tower 2) payload) a)
      applyLOArguments nextHead
        (app (app (tower k) x) a :: q :: z :: y :: sourceSuffix)

theorem positiveTwoLevel_tenth_forced_LOStep
    (frameLabel predecessor tailLevel : Nat) (sourceSuffix : List Tpl) :
    LOStep
      (positiveTwoLevelAfterNinth predecessor tailLevel frameLabel
        (archiveTowerStack [predecessor + 1, tailLevel + 1]
          (archiveFrame frameLabel)) sourceSuffix)
      (positiveTwoLevelAfterTenth predecessor tailLevel frameLabel
        (archiveTowerStack [predecessor + 1, tailLevel + 1]
          (archiveFrame frameLabel)) sourceSuffix) := by
  let frame := archiveFrame frameLabel
  let payload := archiveTowerStack [predecessor + 1, tailLevel + 1] frame
  let x := app (tower 3) payload
  let q := app (app (tower tailLevel) frame) x
  let z := app (app (tower predecessor)
    (archiveTowerStack [tailLevel + 1] frame)) x
  let y := app (app (tower 1) payload) x
  cases frameLabel with
  | zero =>
      let a := app (tower 1) x
      have hroot : LOStep
          (app (app (app s (app B x)) (app x (app B x))) a)
          (app (app (app B x) a)
            (app (app x (app B x)) a)) :=
        LOStep.root (app B x) (app x (app B x)) a
      have hargs : 3 ≤
          (spineArgs
            (app (app (app s (app B x)) (app x (app B x))) a)).length := by
        simp [spineArgs]
      have hlift := loStep_lift_over_argument_suffix hroot hargs
        (q :: z :: y :: sourceSuffix)
      simpa [positiveTwoLevelAfterNinth,
        positiveTwoLevelAfterTenth, payload, frame, x, q, z, y, a,
        archiveTowerStack, archiveFrame, tower, A, B, applyLOArguments,
        List.append_assoc] using hlift
  | succ k =>
      let a := app (tower (k + 2)) x
      let nextHead := app (app s payload) (app (tower 2) payload)
      have hroot : LOStep x nextHead := by
        simpa [x, nextHead, tower, B] using
          (LOStep.root s (tower 2) payload)
      have hargs : 3 ≤ (spineArgs x).length := by
        simp [x, spineArgs, tower, B]
      have hlift := loStep_lift_over_argument_suffix hroot hargs
        (a :: app (app (tower k) x) a :: q :: z :: y :: sourceSuffix)
      simpa [positiveTwoLevelAfterNinth,
        positiveTwoLevelAfterTenth, payload, frame, x, q, z, y, a,
        nextHead, archiveTowerStack, archiveFrame, tower, A, B,
        applyLOArguments, List.append_assoc] using hlift

#print axioms positiveTwoLevel_tenth_forced_LOStep

theorem positiveTwoLevel_eleventh_forced_LOStep
    (frameLabel predecessor tailLevel : Nat) (sourceSuffix : List Tpl) :
    LOStep
      (positiveTwoLevelAfterTenth predecessor tailLevel frameLabel
        (archiveTowerStack [predecessor + 1, tailLevel + 1]
          (archiveFrame frameLabel)) sourceSuffix)
      (positiveTwoLevelAfterEleventh predecessor tailLevel frameLabel
        (archiveTowerStack [predecessor + 1, tailLevel + 1]
          (archiveFrame frameLabel)) sourceSuffix) := by
  let frame := archiveFrame frameLabel
  let payload := archiveTowerStack [predecessor + 1, tailLevel + 1] frame
  let x := app (tower 3) payload
  let q := app (app (tower tailLevel) frame) x
  let z := app (app (tower predecessor)
    (archiveTowerStack [tailLevel + 1] frame)) x
  let y := app (app (tower 1) payload) x
  cases frameLabel with
  | zero =>
      let a := app (tower 1) x
      let redex := app (app B x) a
      let nextHead := app (app s a) (app x a)
      let rest := app (app x (app B x)) a
      have hroot : LOStep redex nextHead := by
        simpa [redex, nextHead, B] using (LOStep.root s x a)
      have hargs : 3 ≤ (spineArgs redex).length := by
        simp [redex, spineArgs, B]
      have hlift := loStep_lift_over_argument_suffix hroot hargs
        (rest :: q :: z :: y :: sourceSuffix)
      simpa [positiveTwoLevelAfterTenth,
        positiveTwoLevelAfterEleventh, payload, frame, x, q, z, y, a,
        nextHead, rest, redex, archiveTowerStack, archiveFrame, tower,
        A, B, applyLOArguments, List.append_assoc] using hlift
  | succ k =>
      let a := app (tower (k + 2)) x
      let nextHead := app (app payload a) (app (app (tower 2) payload) a)
      have hroot : LOStep
          (app (app (app s payload) (app (tower 2) payload)) a)
          nextHead := by
        simpa [nextHead] using
          (LOStep.root payload (app (tower 2) payload) a)
      have hargs : 3 ≤
          (spineArgs
            (app (app (app s payload) (app (tower 2) payload)) a)).length := by
        simp [spineArgs]
      have hlift := loStep_lift_over_argument_suffix hroot hargs
        (app (app (tower k) x) a :: q :: z :: y :: sourceSuffix)
      simpa [positiveTwoLevelAfterTenth,
        positiveTwoLevelAfterEleventh, payload, frame, x, q, z, y, a,
        nextHead, archiveTowerStack, archiveFrame, tower, A, B,
        applyLOArguments, List.append_assoc] using hlift

#print axioms positiveTwoLevel_eleventh_forced_LOStep

theorem positiveTwoLevel_eleventh_zero_spine_prefix
    (predecessor tailLevel : Nat) (payload : Tpl)
    (sourceSuffix : List Tpl) :
    (spineArgs
      (positiveTwoLevelAfterEleventh predecessor tailLevel 0 payload
        sourceSuffix)).take 1 =
      [app (tower 1) (app (tower 3) payload)] := by
  simp [positiveTwoLevelAfterEleventh,
    terminalSpineArgs_applyLOArguments, spineArgs, B]

theorem positiveTwoLevel_eleventh_positive_spine_prefix
    (frameLabel predecessor tailLevel : Nat) (sourceSuffix : List Tpl) :
    (spineArgs
      (positiveTwoLevelAfterEleventh predecessor tailLevel (frameLabel + 1)
        (archiveTowerStack [predecessor + 1, tailLevel + 1]
          (archiveFrame (frameLabel + 1))) sourceSuffix)).take 3 =
      [s, tower predecessor,
        archiveTowerStack [tailLevel + 1] (archiveFrame (frameLabel + 1))] := by
  simp [positiveTwoLevelAfterEleventh,
    terminalSpineArgs_applyLOArguments, spineArgs, B,
    archiveTowerStack, archiveFrame, tower]

#print axioms positiveTwoLevel_eleventh_zero_spine_prefix
#print axioms positiveTwoLevel_eleventh_positive_spine_prefix

theorem positiveTwoLevel_ten_LOStepsExact
    (frameLabel predecessor tailLevel : Nat) (sourceSuffix : List Tpl) :
    LOStepsExact 10
      (applyLOArguments
        (archiveActive 2
          (archiveTowerStack [predecessor + 1, tailLevel + 1]
            (archiveFrame frameLabel))) sourceSuffix)
      (positiveTwoLevelAfterTenth predecessor tailLevel frameLabel
        (archiveTowerStack [predecessor + 1, tailLevel + 1]
          (archiveFrame frameLabel)) sourceSuffix) := by
  let payload := archiveTowerStack [predecessor + 1, tailLevel + 1]
    (archiveFrame frameLabel)
  let afterNinth := positiveTwoLevelAfterNinth predecessor tailLevel
    frameLabel payload sourceSuffix
  let afterTenth := positiveTwoLevelAfterTenth predecessor tailLevel
    frameLabel payload sourceSuffix
  have h9 := archiveActive_towerStack_positive_twolevel_nine_LOStepsExact
    frameLabel predecessor tailLevel sourceSuffix
  have h9' :
      LOStepsExact 9
        (applyLOArguments (archiveActive 2 payload) sourceSuffix)
        afterNinth := by
    change LOStepsExact 9
      (applyLOArguments (archiveActive 2 payload) sourceSuffix)
      (positiveTwoLevelAfterNinth predecessor tailLevel frameLabel payload
        sourceSuffix) at h9
    exact h9
  have h10 := positiveTwoLevel_tenth_forced_LOStep
    frameLabel predecessor tailLevel sourceSuffix
  have h10' : LOStepsExact 1 afterNinth afterTenth := by
    simpa [afterNinth, afterTenth, payload] using
      LOStepsExact.next h10 (LOStepsExact.refl afterTenth)
  have htotal := loStepsExact_trans h9' h10'
  simpa [afterTenth, payload] using htotal

#print axioms positiveTwoLevel_ten_LOStepsExact

theorem positiveTwoLevel_eleven_LOStepsExact
    (frameLabel predecessor tailLevel : Nat) (sourceSuffix : List Tpl) :
    LOStepsExact 11
      (applyLOArguments
        (archiveActive 2
          (archiveTowerStack [predecessor + 1, tailLevel + 1]
            (archiveFrame frameLabel))) sourceSuffix)
      (positiveTwoLevelAfterEleventh predecessor tailLevel frameLabel
        (archiveTowerStack [predecessor + 1, tailLevel + 1]
          (archiveFrame frameLabel)) sourceSuffix) := by
  let payload := archiveTowerStack [predecessor + 1, tailLevel + 1]
    (archiveFrame frameLabel)
  let afterTenth := positiveTwoLevelAfterTenth predecessor tailLevel
    frameLabel payload sourceSuffix
  let afterEleventh := positiveTwoLevelAfterEleventh predecessor tailLevel
    frameLabel payload sourceSuffix
  have h10 := positiveTwoLevel_ten_LOStepsExact
    frameLabel predecessor tailLevel sourceSuffix
  have h10' : LOStepsExact 10
      (applyLOArguments (archiveActive 2 payload) sourceSuffix) afterTenth := by
    change LOStepsExact 10
      (applyLOArguments (archiveActive 2 payload) sourceSuffix)
      (positiveTwoLevelAfterTenth predecessor tailLevel frameLabel payload
        sourceSuffix) at h10
    exact h10
  have h11 := positiveTwoLevel_eleventh_forced_LOStep
    frameLabel predecessor tailLevel sourceSuffix
  have h11' : LOStepsExact 1 afterTenth afterEleventh := by
    simpa [afterTenth, afterEleventh, payload] using
      LOStepsExact.next h11 (LOStepsExact.refl afterEleventh)
  have htotal := loStepsExact_trans h10' h11'
  simpa [afterEleventh, payload] using htotal

#print axioms positiveTwoLevel_eleven_LOStepsExact

theorem positiveTwoLevel_no_counter_reentry_ten
    (frameLabel predecessor tailLevel counter frameLevel : Nat) (seed : Tpl)
    (sourceSuffix targetSuffix : List Tpl) :
    ¬ LOStepsExact 10
      (applyLOArguments
        (archiveActive 2
          (archiveTowerStack [predecessor + 1, tailLevel + 1]
            (archiveFrame frameLabel))) sourceSuffix)
      (applyLOArguments
        (archiveActive 2 (archivePayload counter frameLevel seed))
        targetSuffix) := by
  let frame := archiveFrame frameLabel
  let payload := archiveTowerStack [predecessor + 1, tailLevel + 1] frame
  let x := app (tower 3) payload
  let targetPayload := archivePayload counter frameLevel seed
  let source := applyLOArguments (archiveActive 2 payload) sourceSuffix
  let target := applyLOArguments (archiveActive 2 targetPayload) targetSuffix
  let afterTenth := positiveTwoLevelAfterTenth predecessor tailLevel
    frameLabel payload sourceSuffix
  have hframe : 13 ≤ tplLeaves frame := by
    simp [frame, archiveFrame, tplLeaves, tower_tpl_leaves]
    omega
  have hpayload : 13 ≤ tplLeaves payload :=
    le_trans hframe (archiveTowerStack_leaves_mono
      [predecessor + 1, tailLevel + 1] frame)
  have hx : 19 ≤ tplLeaves x := by
    simp [x, tplLeaves, tower_tpl_leaves]
    omega
  have hforced : LOStepsExact 10 source afterTenth := by
    simpa [source, afterTenth, payload, frame] using
      positiveTwoLevel_ten_LOStepsExact
        frameLabel predecessor tailLevel sourceSuffix
  have htarget1 : (spineArgs target).take 1 = [s] := by
    rw [terminalSpineArgs_applyLOArguments]
    simp [targetPayload, archiveActive, spineArgs, tower, B]
  intro hreach
  have heq := loStepsExact_functional hforced hreach
  cases frameLabel with
  | zero =>
      have hsource2 : (spineArgs afterTenth).take 2 = [s, x] := by
        dsimp only [afterTenth, positiveTwoLevelAfterTenth]
        rw [terminalSpineArgs_applyLOArguments]
        simp [x, payload, frame, archiveTowerStack, archiveFrame,
          tower, A, B, spineArgs]
      have htarget2 : (spineArgs target).take 2 = [s, tower 1] := by
        rw [terminalSpineArgs_applyLOArguments]
        simp [targetPayload, archiveActive, spineArgs, tower, B]
      have hspine2 := congrArg (fun t => (spineArgs t).take 2) heq
      rw [hsource2, htarget2] at hspine2
      have hterm : x = tower 1 := by
        have htail := (List.cons.inj hspine2).2
        exact (List.cons.inj htail).1
      have hleaves := congrArg tplLeaves hterm
      simp [x, tplLeaves, tower_tpl_leaves] at hleaves
      omega
  | succ k =>
      have hsource1 : (spineArgs afterTenth).take 1 = [payload] := by
        dsimp only [afterTenth, positiveTwoLevelAfterTenth]
        rw [terminalSpineArgs_applyLOArguments]
        simp [payload, frame, archiveTowerStack, archiveFrame,
          tower, A, B, spineArgs]
      have hspine1 := congrArg (fun t => (spineArgs t).take 1) heq
      rw [hsource1, htarget1] at hspine1
      have hterm : payload = s := (List.cons.inj hspine1).1
      have hleaves := congrArg tplLeaves hterm
      simp [tplLeaves] at hleaves
      omega

private theorem tplLeaves_pos (term : Tpl) : 0 < tplLeaves term := by
  induction term with
  | s => simp [tplLeaves]
  | hole _ => simp [tplLeaves]
  | app left right ihLeft ihRight =>
      simp [tplLeaves, ihLeft, ihRight]

private theorem tower_one_applied_ne_s (x : Tpl) :
    app (tower 1) x ≠ s := by
  intro heq
  have hxpos := tplLeaves_pos x
  have hx : 1 ≤ tplLeaves x := by omega
  have hlarge : 8 ≤ tplLeaves (app (tower 1) x) := by
    change 8 ≤ tplLeaves (tower 1) + tplLeaves x
    rw [tower_tpl_leaves]
    omega
  have hleaves := congrArg tplLeaves heq
  have hsmall : tplLeaves (app (tower 1) x) = 1 := by
    simpa [tplLeaves] using hleaves
  omega

theorem positiveTwoLevel_no_counter_reentry_eleven
    (frameLabel predecessor tailLevel counter frameLevel : Nat) (seed : Tpl)
    (sourceSuffix targetSuffix : List Tpl) :
    ¬ LOStepsExact 11
      (applyLOArguments
        (archiveActive 2
          (archiveTowerStack [predecessor + 1, tailLevel + 1]
            (archiveFrame frameLabel))) sourceSuffix)
      (applyLOArguments
        (archiveActive 2 (archivePayload counter frameLevel seed))
        targetSuffix) := by
  let frame := archiveFrame frameLabel
  let tailStack := archiveTowerStack [tailLevel + 1] frame
  let payload := archiveTowerStack [predecessor + 1, tailLevel + 1] frame
  let x := app (tower 3) payload
  let targetPayload := archivePayload counter frameLevel seed
  let source := applyLOArguments (archiveActive 2 payload) sourceSuffix
  let target := applyLOArguments (archiveActive 2 targetPayload) targetSuffix
  let afterEleventh := positiveTwoLevelAfterEleventh predecessor tailLevel
    frameLabel payload sourceSuffix
  have hforced : LOStepsExact 11 source afterEleventh := by
    simpa [source, afterEleventh, payload, frame] using
      positiveTwoLevel_eleven_LOStepsExact
        frameLabel predecessor tailLevel sourceSuffix
  have htarget3 : (spineArgs target).take 3 =
      [s, tower 1, targetPayload] := by
    rw [terminalSpineArgs_applyLOArguments]
    simp [targetPayload, archiveActive, spineArgs, tower, B]
  intro hreach
  have heq := loStepsExact_functional hforced hreach
  cases frameLabel with
  | zero =>
      let a := app (tower 1) x
      have hsource1 : (spineArgs afterEleventh).take 1 = [a] := by
        simpa [a, afterEleventh] using
          positiveTwoLevel_eleventh_zero_spine_prefix
            predecessor tailLevel payload sourceSuffix
      have htarget1 : (spineArgs target).take 1 = [s] := by
        rw [terminalSpineArgs_applyLOArguments]
        simp [targetPayload, archiveActive, spineArgs, tower, B]
      have hspine1 := congrArg (fun t => (spineArgs t).take 1) heq
      rw [hsource1, htarget1] at hspine1
      have hterm : a = s := (List.cons.inj hspine1).1
      exact (tower_one_applied_ne_s x) hterm
  | succ k =>
      have hsource3 : (spineArgs afterEleventh).take 3 =
          [s, tower predecessor, tailStack] := by
        simpa [afterEleventh, tailStack, frame] using
          positiveTwoLevel_eleventh_positive_spine_prefix
            k predecessor tailLevel sourceSuffix
      have hspine3 := congrArg (fun t => (spineArgs t).take 3) heq
      rw [hsource3, htarget3] at hspine3
      have htail := (List.cons.inj hspine3).2
      have hsecondEq := (List.cons.inj htail).1
      have hthirdTail := (List.cons.inj htail).2
      have hthirdEq := (List.cons.inj hthirdTail).1
      have hlevels := congrArg tplLeaves hsecondEq
      rw [tower_tpl_leaves, tower_tpl_leaves] at hlevels
      have hpred : predecessor = 1 := by omega
      subst predecessor
      have hsourceLength : (spineArgs tailStack).length = 3 := by
        simp [tailStack, archiveTowerStack, frame, archiveFrame,
          spineArgs, tower, B]
      have htargetLength := archivePayload_spineArgs_length
        counter frameLevel seed
      have hlength := congrArg (fun t => (spineArgs t).length) hthirdEq
      rw [hsourceLength, htargetLength] at hlength
      omega

#print axioms positiveTwoLevel_no_counter_reentry_eleven
#print axioms positiveTwoLevel_no_counter_reentry_ten

private def firstZeroAfterNinth
    (tailStack payload : Tpl) (sourceSuffix : List Tpl) : Tpl :=
  let x := app (tower 3) payload
  let middle := app (app tailStack (app B tailStack)) x
  let y := app (app (tower 1) payload) x
  let nextX' := app (app payload middle)
    (app (app (tower 2) payload) middle)
  applyLOArguments
    (app (app nextX' (app (app tailStack x) middle)) y)
    sourceSuffix

private def firstZeroAfterTenth
    (tailStack payload : Tpl) (sourceSuffix : List Tpl) : Tpl :=
  let x := app (tower 3) payload
  let middle := app (app tailStack (app B tailStack)) x
  let y := app (app (tower 1) payload) x
  let reducedPayload := app (app B tailStack) (app B tailStack)
  let nextX' := app (app reducedPayload middle)
    (app (app (tower 2) payload) middle)
  applyLOArguments
    (app (app nextX' (app (app tailStack x) middle)) y)
    sourceSuffix

private def firstZeroAfterEleventh
    (tailStack payload : Tpl) (sourceSuffix : List Tpl) : Tpl :=
  let x := app (tower 3) payload
  let middle := app (app tailStack (app B tailStack)) x
  let y := app (app (tower 1) payload) x
  let reducedPayload :=
    app (app s (app B tailStack)) (app tailStack (app B tailStack))
  let nextX' := app (app reducedPayload middle)
    (app (app (tower 2) payload) middle)
  applyLOArguments
    (app (app nextX' (app (app tailStack x) middle)) y)
    sourceSuffix

theorem firstZero_eleventh_spine_prefix
    (tailStack payload : Tpl) (sourceSuffix : List Tpl) :
    (spineArgs
      (firstZeroAfterEleventh tailStack payload sourceSuffix)).take 2 =
        [app B tailStack, app tailStack (app B tailStack)] := by
  simp [firstZeroAfterEleventh, terminalSpineArgs_applyLOArguments,
    spineArgs, B]

#print axioms firstZero_eleventh_spine_prefix

theorem firstZero_tenth_forced_LOStep
    (frameLabel : Nat) (tail : List Nat) (sourceSuffix : List Tpl) :
    LOStep
      (firstZeroAfterNinth
        (archiveTowerStack tail (archiveFrame frameLabel))
        (archiveTowerStack (0 :: tail) (archiveFrame frameLabel))
        sourceSuffix)
      (firstZeroAfterTenth
        (archiveTowerStack tail (archiveFrame frameLabel))
        (archiveTowerStack (0 :: tail) (archiveFrame frameLabel))
        sourceSuffix) := by
  let frame := archiveFrame frameLabel
  let tailStack := archiveTowerStack tail frame
  let payload := archiveTowerStack (0 :: tail) frame
  let x := app (tower 3) payload
  let middle := app (app tailStack (app B tailStack)) x
  let y := app (app (tower 1) payload) x
  let nextX' := app (app payload middle)
    (app (app (tower 2) payload) middle)
  let afterPayload := app (app B tailStack) (app B tailStack)
  let nextX'After := app (app afterPayload middle)
    (app (app (tower 2) payload) middle)
  have hroot : LOStep payload afterPayload := by
    simpa [payload, afterPayload, tailStack, archiveTowerStack, frame,
      archiveFrame, tower, A, B] using (LOStep.root B B tailStack)
  have hargs : 3 ≤ (spineArgs payload).length := by
    simp [payload, archiveTowerStack, frame, archiveFrame,
      spineArgs, tower, A, B]
  have hlift := loStep_lift_over_argument_suffix hroot hargs
    (middle :: (app (app (tower 2) payload) middle ::
      (app (app tailStack x) middle :: y :: sourceSuffix)))
  simpa [firstZeroAfterNinth, firstZeroAfterTenth, payload, tailStack,
    frame, x, middle, y, nextX', afterPayload, nextX'After,
    archiveTowerStack, archiveFrame, tower, A, B, applyLOArguments,
    List.append_assoc] using hlift

#print axioms firstZero_tenth_forced_LOStep

theorem firstZero_eleventh_forced_LOStep
    (frameLabel : Nat) (tail : List Nat) (sourceSuffix : List Tpl) :
    LOStep
      (firstZeroAfterTenth
        (archiveTowerStack tail (archiveFrame frameLabel))
        (archiveTowerStack (0 :: tail) (archiveFrame frameLabel))
        sourceSuffix)
      (firstZeroAfterEleventh
        (archiveTowerStack tail (archiveFrame frameLabel))
        (archiveTowerStack (0 :: tail) (archiveFrame frameLabel))
        sourceSuffix) := by
  let frame := archiveFrame frameLabel
  let tailStack := archiveTowerStack tail frame
  let payload := archiveTowerStack (0 :: tail) frame
  let x := app (tower 3) payload
  let middle := app (app tailStack (app B tailStack)) x
  let y := app (app (tower 1) payload) x
  let reducedPayload := app (app B tailStack) (app B tailStack)
  let reducedPayload' :=
    app (app s (app B tailStack)) (app tailStack (app B tailStack))
  have hroot : LOStep reducedPayload reducedPayload' := by
    simpa [reducedPayload, reducedPayload', B] using
      (LOStep.root s tailStack (app B tailStack))
  have hargs : 3 ≤ (spineArgs reducedPayload).length := by
    simp [reducedPayload, spineArgs, B]
  have hlift := loStep_lift_over_argument_suffix hroot hargs
    (middle :: (app (app (tower 2) payload) middle ::
      (app (app tailStack x) middle :: y :: sourceSuffix)))
  simpa [firstZeroAfterTenth, firstZeroAfterEleventh, payload,
    tailStack, frame, x, middle, y, reducedPayload, reducedPayload',
    archiveTowerStack, archiveFrame, tower, A, B, applyLOArguments,
    List.append_assoc] using hlift

#print axioms firstZero_eleventh_forced_LOStep

theorem firstZero_ten_LOStepsExact
    (frameLabel : Nat) (tail : List Nat) (sourceSuffix : List Tpl) :
    LOStepsExact 10
      (applyLOArguments
        (archiveActive 2
          (archiveTowerStack (0 :: tail) (archiveFrame frameLabel)))
        sourceSuffix)
      (firstZeroAfterTenth
        (archiveTowerStack tail (archiveFrame frameLabel))
        (archiveTowerStack (0 :: tail) (archiveFrame frameLabel))
        sourceSuffix) := by
  let payload := archiveTowerStack (0 :: tail) (archiveFrame frameLabel)
  let tailStack := archiveTowerStack tail (archiveFrame frameLabel)
  let afterNinth := firstZeroAfterNinth tailStack payload sourceSuffix
  let afterTenth := firstZeroAfterTenth tailStack payload sourceSuffix
  have h9 := archiveActive_towerStack_firstZero_nine_LOStepsExact
    frameLabel tail sourceSuffix
  have h9' :
      LOStepsExact 9
        (applyLOArguments (archiveActive 2 payload) sourceSuffix)
        afterNinth := by
    change LOStepsExact 9
      (applyLOArguments (archiveActive 2 payload) sourceSuffix)
      (firstZeroAfterNinth tailStack payload sourceSuffix) at h9
    exact h9
  have h10 := firstZero_tenth_forced_LOStep frameLabel tail sourceSuffix
  have h10' : LOStepsExact 1 afterNinth afterTenth := by
    simpa [afterNinth, afterTenth, payload, tailStack] using
      LOStepsExact.next h10 (LOStepsExact.refl afterTenth)
  have htotal := loStepsExact_trans h9' h10'
  simpa [afterTenth, payload, tailStack] using htotal

#print axioms firstZero_ten_LOStepsExact

theorem firstZero_eleven_LOStepsExact
    (frameLabel : Nat) (tail : List Nat) (sourceSuffix : List Tpl) :
    LOStepsExact 11
      (applyLOArguments
        (archiveActive 2
          (archiveTowerStack (0 :: tail) (archiveFrame frameLabel)))
        sourceSuffix)
      (firstZeroAfterEleventh
        (archiveTowerStack tail (archiveFrame frameLabel))
        (archiveTowerStack (0 :: tail) (archiveFrame frameLabel))
        sourceSuffix) := by
  let payload := archiveTowerStack (0 :: tail) (archiveFrame frameLabel)
  let tailStack := archiveTowerStack tail (archiveFrame frameLabel)
  let afterTenth := firstZeroAfterTenth tailStack payload sourceSuffix
  let afterEleventh := firstZeroAfterEleventh tailStack payload sourceSuffix
  have h10 := firstZero_ten_LOStepsExact frameLabel tail sourceSuffix
  have h10' : LOStepsExact 10
      (applyLOArguments (archiveActive 2 payload) sourceSuffix) afterTenth := by
    change LOStepsExact 10
      (applyLOArguments (archiveActive 2 payload) sourceSuffix)
      (firstZeroAfterTenth tailStack payload sourceSuffix) at h10
    exact h10
  have h11 := firstZero_eleventh_forced_LOStep frameLabel tail sourceSuffix
  have h11' : LOStepsExact 1 afterTenth afterEleventh := by
    simpa [afterTenth, afterEleventh, payload, tailStack] using
      LOStepsExact.next h11 (LOStepsExact.refl afterEleventh)
  have htotal := loStepsExact_trans h10' h11'
  simpa [afterEleventh, payload, tailStack] using htotal

#print axioms firstZero_eleven_LOStepsExact

private theorem B_applied_to_large_stack_ne_s
    (tailStack : Tpl) (hlarge : 13 ≤ tplLeaves tailStack) :
    app B tailStack ≠ s := by
  intro heq
  have hsourceLeaves : 15 ≤ tplLeaves (app B tailStack) := by
    change 15 ≤ tplLeaves B + tplLeaves tailStack
    have hB : tplLeaves B = 2 := by simp [B, tplLeaves]
    rw [hB]
    omega
  have hleaves := congrArg tplLeaves heq
  rw [hleaves] at hsourceLeaves
  simp [tplLeaves] at hsourceLeaves

theorem firstZero_no_counter_reentry_eleven
    (frameLabel counter frameLevel : Nat) (tail : List Nat) (seed : Tpl)
    (sourceSuffix targetSuffix : List Tpl) :
    ¬ LOStepsExact 11
      (applyLOArguments
        (archiveActive 2
          (archiveTowerStack (0 :: tail) (archiveFrame frameLabel)))
        sourceSuffix)
      (applyLOArguments
        (archiveActive 2 (archivePayload counter frameLevel seed))
        targetSuffix) := by
  let frame := archiveFrame frameLabel
  let tailStack := archiveTowerStack tail frame
  let payload := archiveTowerStack (0 :: tail) frame
  let targetPayload := archivePayload counter frameLevel seed
  let source := applyLOArguments (archiveActive 2 payload) sourceSuffix
  let target := applyLOArguments (archiveActive 2 targetPayload) targetSuffix
  let afterEleventh := firstZeroAfterEleventh tailStack payload sourceSuffix
  have hframe : 13 ≤ tplLeaves frame := by
    simp [frame, archiveFrame, tplLeaves, tower_tpl_leaves]
    omega
  have htailStack : 13 ≤ tplLeaves tailStack :=
    le_trans hframe (archiveTowerStack_leaves_mono tail frame)
  have hforced : LOStepsExact 11 source afterEleventh := by
    simpa [source, afterEleventh, payload, tailStack, frame] using
      firstZero_eleven_LOStepsExact frameLabel tail sourceSuffix
  have htarget1 : (spineArgs target).take 1 = [s] := by
    rw [terminalSpineArgs_applyLOArguments]
    simp [targetPayload, archiveActive, spineArgs, tower, B]
  intro hreach
  have heq := loStepsExact_functional hforced hreach
  have hsource1 : (spineArgs afterEleventh).take 1 = [app B tailStack] := by
    have hprefix := firstZero_eleventh_spine_prefix
      tailStack payload sourceSuffix
    have htake := congrArg (List.take 1) hprefix
    simpa [afterEleventh, List.take_take] using htake
  have hspine1 := congrArg (fun t => (spineArgs t).take 1) heq
  rw [hsource1, htarget1] at hspine1
  have hterm : app B tailStack = s := (List.cons.inj hspine1).1
  exact (B_applied_to_large_stack_ne_s tailStack htailStack) hterm

#print axioms firstZero_no_counter_reentry_eleven

theorem firstZero_no_counter_reentry_ten
    (frameLabel counter frameLevel : Nat) (tail : List Nat) (seed : Tpl)
    (sourceSuffix targetSuffix : List Tpl) :
    ¬ LOStepsExact 10
      (applyLOArguments
        (archiveActive 2
          (archiveTowerStack (0 :: tail) (archiveFrame frameLabel)))
        sourceSuffix)
      (applyLOArguments
        (archiveActive 2 (archivePayload counter frameLevel seed))
        targetSuffix) := by
  let frame := archiveFrame frameLabel
  let tailStack := archiveTowerStack tail frame
  let payload := archiveTowerStack (0 :: tail) frame
  let targetPayload := archivePayload counter frameLevel seed
  let source := applyLOArguments (archiveActive 2 payload) sourceSuffix
  let target := applyLOArguments (archiveActive 2 targetPayload) targetSuffix
  let afterTenth := firstZeroAfterTenth tailStack payload sourceSuffix
  have hforced : LOStepsExact 10 source afterTenth := by
    simpa [source, afterTenth, payload, tailStack, frame] using
      firstZero_ten_LOStepsExact frameLabel tail sourceSuffix
  have htarget3 : (spineArgs target).take 3 =
      [s, tower 1, targetPayload] := by
    rw [terminalSpineArgs_applyLOArguments]
    simp [targetPayload, archiveActive, spineArgs, tower, B]
  intro hreach
  have heq := loStepsExact_functional hforced hreach
  have hsource3 : (spineArgs afterTenth).take 3 =
      [s, tailStack, app B tailStack] := by
    dsimp only [afterTenth, firstZeroAfterTenth]
    rw [terminalSpineArgs_applyLOArguments]
    simp [spineArgs, B]
  have hspine3 := congrArg (fun t => (spineArgs t).take 3) heq
  rw [hsource3, htarget3] at hspine3
  have htail := (List.cons.inj hspine3).2
  have hsecond := (List.cons.inj htail).2
  have htailEq := (List.cons.inj htail).1
  have hthird := (List.cons.inj hsecond).1
  have hsourceLength : (spineArgs (app B tailStack)).length = 2 := by
    simp [spineArgs, B]
  have htargetLength := archivePayload_spineArgs_length
    counter frameLevel seed
  have hlength := congrArg (fun t => (spineArgs t).length) hthird
  rw [hsourceLength, htargetLength] at hlength
  omega

#print axioms firstZero_no_counter_reentry_ten

end Lemora.PureS.B06ArchiveDispatch
