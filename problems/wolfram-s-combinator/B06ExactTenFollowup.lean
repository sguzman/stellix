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

private def positiveTwoLevelAfterTwelfth
    (predecessor tailLevel frameLabel : Nat) (payload : Tpl)
    (sourceSuffix : List Tpl) : Tpl :=
  let frame := archiveFrame frameLabel
  let tailStack := archiveTowerStack [tailLevel + 1] frame
  let x := app (tower 3) payload
  let q := app (app (tower tailLevel) frame) x
  let z := app (app (tower predecessor) tailStack) x
  let y := app (app (tower 1) payload) x
  match frameLabel with
  | 0 =>
      let a := app (tower 1) x
      let b := app x a
      let c := app (app x (app B x)) a
      applyLOArguments (app (app a c) (app b c))
        (q :: z :: y :: sourceSuffix)
  | k + 1 =>
      let a := app (tower (k + 2)) x
      let b := app (app (tower 2) payload) a
      let c := app (app (tower k) x) a
      let nextHead := app (app s tailStack)
        (app (tower predecessor) tailStack)
      applyLOArguments nextHead
        (a :: b :: c :: q :: z :: y :: sourceSuffix)

private def positiveTwoLevelAfterThirteenth
    (predecessor tailLevel frameLabel : Nat) (payload : Tpl)
    (sourceSuffix : List Tpl) : Tpl :=
  let frame := archiveFrame frameLabel
  let tailStack := archiveTowerStack [tailLevel + 1] frame
  let x := app (tower 3) payload
  let q := app (app (tower tailLevel) frame) x
  let z := app (app (tower predecessor) tailStack) x
  let y := app (app (tower 1) payload) x
  match frameLabel with
  | 0 =>
      let a := app (tower 1) x
      let b := app x a
      let c := app (app x (app B x)) a
      let nextHead := app (app s x) (app (tower 0) x)
      applyLOArguments nextHead
        (c :: app b c :: q :: z :: y :: sourceSuffix)
  | k + 1 =>
      let a := app (tower (k + 2)) x
      let b := app (app (tower 2) payload) a
      let c := app (app (tower k) x) a
      let u := app (tower predecessor) tailStack
      let nextHead := app (app tailStack a) (app u a)
      applyLOArguments nextHead
        (b :: c :: q :: z :: y :: sourceSuffix)

private def positiveTwoLevelAfterFourteenth
    (predecessor tailLevel frameLabel : Nat) (payload : Tpl)
    (sourceSuffix : List Tpl) : Tpl :=
  let frame := archiveFrame frameLabel
  let tailStack := archiveTowerStack [tailLevel + 1] frame
  let x := app (tower 3) payload
  let q := app (app (tower tailLevel) frame) x
  let z := app (app (tower predecessor) tailStack) x
  let y := app (app (tower 1) payload) x
  match frameLabel with
  | 0 =>
      let a := app (tower 1) x
      let b := app x a
      let c := app (app x (app B x)) a
      let nextHead := app (app x c)
        (app (app (tower 0) x) c)
      applyLOArguments nextHead
        (app b c :: q :: z :: y :: sourceSuffix)
  | k + 1 =>
      let a := app (tower (k + 2)) x
      let b := app (app (tower 2) payload) a
      let c := app (app (tower k) x) a
      let u := app (tower predecessor) tailStack
      let nextHead := app (app s frame)
        (app (tower tailLevel) frame)
      applyLOArguments nextHead
        (a :: app u a :: b :: c :: q :: z :: y :: sourceSuffix)

private def positiveTwoLevelAfterFifteenth
    (predecessor tailLevel frameLabel : Nat) (payload : Tpl)
    (sourceSuffix : List Tpl) : Tpl :=
  let frame := archiveFrame frameLabel
  let tailStack := archiveTowerStack [tailLevel + 1] frame
  let x := app (tower 3) payload
  let q := app (app (tower tailLevel) frame) x
  let z := app (app (tower predecessor) tailStack) x
  let y := app (app (tower 1) payload) x
  match frameLabel with
  | 0 =>
      let a := app (tower 1) x
      let b := app x a
      let c := app (app x (app B x)) a
      let oldC := app (app (tower 0) x) c
      let nextHead := app (app s payload) (app (tower 2) payload)
      applyLOArguments nextHead
        (c :: oldC :: app b c :: q :: z :: y :: sourceSuffix)
  | k + 1 =>
      let a := app (tower (k + 2)) x
      let b := app (app (tower 2) payload) a
      let c := app (app (tower k) x) a
      let u := app (tower predecessor) tailStack
      let nextHead := app (app frame a)
        (app (app (tower tailLevel) frame) a)
      applyLOArguments nextHead
        (app u a :: b :: c :: q :: z :: y :: sourceSuffix)

private def positiveTwoLevelAfterSixteenth
    (predecessor tailLevel frameLabel : Nat) (payload : Tpl)
    (sourceSuffix : List Tpl) : Tpl :=
  let frame := archiveFrame frameLabel
  let tailStack := archiveTowerStack [tailLevel + 1] frame
  let x := app (tower 3) payload
  let q := app (app (tower tailLevel) frame) x
  let z := app (app (tower predecessor) tailStack) x
  let y := app (app (tower 1) payload) x
  match frameLabel with
  | 0 =>
      let a := app (tower 1) x
      let b := app x a
      let c := app (app x (app B x)) a
      let oldC := app (app (tower 0) x) c
      let nextHead := app (app payload c)
        (app (app (tower 2) payload) c)
      applyLOArguments nextHead
        (oldC :: app b c :: q :: z :: y :: sourceSuffix)
  | k + 1 =>
      let a := app (tower (k + 2)) x
      let b := app (app (tower 2) payload) a
      let c := app (app (tower k) x) a
      let u := app (tower predecessor) tailStack
      let nextHead := app (app (tower (k + 1)) a)
        (app (tower (k + 2)) a)
      applyLOArguments nextHead
        (app (app (tower tailLevel) frame) a :: app u a ::
          b :: c :: q :: z :: y :: sourceSuffix)

private def positiveTwoLevelAfterEighteenth
    (predecessor tailLevel frameIndex : Nat) (payload : Tpl)
    (sourceSuffix : List Tpl) : Tpl :=
  let frame := archiveFrame (frameIndex + 1)
  let tailStack := archiveTowerStack [tailLevel + 1] frame
  let x := app (tower 3) payload
  let q := app (app (tower tailLevel) frame) x
  let z := app (app (tower predecessor) tailStack) x
  let y := app (app (tower 1) payload) x
  let a := app (tower (frameIndex + 2)) x
  let seed := app (tower (frameIndex + 2)) a
  let u := app (tower predecessor) tailStack
  let b := app (app (tower 2) payload) a
  let c := app (app (tower frameIndex) x) a
  let nextHead := app (app a seed)
    (app (app (tower frameIndex) a) seed)
  applyLOArguments nextHead
    (app (app (tower tailLevel) frame) a :: app u a ::
      b :: c :: q :: z :: y :: sourceSuffix)

private theorem tower_succ_spineArgs (n : Nat) :
    spineArgs (tower (n + 1)) = [s, tower n] := by
  simp [tower, B, spineArgs]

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

theorem positiveTwoLevel_twelfth_forced_LOStep
    (frameLabel predecessor tailLevel : Nat) (sourceSuffix : List Tpl) :
    LOStep
      (positiveTwoLevelAfterEleventh predecessor tailLevel frameLabel
        (archiveTowerStack [predecessor + 1, tailLevel + 1]
          (archiveFrame frameLabel)) sourceSuffix)
      (positiveTwoLevelAfterTwelfth predecessor tailLevel frameLabel
        (archiveTowerStack [predecessor + 1, tailLevel + 1]
          (archiveFrame frameLabel)) sourceSuffix) := by
  let frame := archiveFrame frameLabel
  let tailStack := archiveTowerStack [tailLevel + 1] frame
  let payload := archiveTowerStack [predecessor + 1, tailLevel + 1] frame
  let x := app (tower 3) payload
  let q := app (app (tower tailLevel) frame) x
  let z := app (app (tower predecessor) tailStack) x
  let y := app (app (tower 1) payload) x
  cases frameLabel with
  | zero =>
      let a := app (tower 1) x
      let b := app x a
      let c := app (app x (app B x)) a
      have hroot : LOStep (app (app (app s a) b) c)
          (app (app a c) (app b c)) := LOStep.root a b c
      have hargs : 3 ≤
          (spineArgs (app (app (app s a) b) c)).length := by
        simp [spineArgs]
      have hlift := loStep_lift_over_argument_suffix hroot hargs
        (q :: z :: y :: sourceSuffix)
      simpa [positiveTwoLevelAfterEleventh,
        positiveTwoLevelAfterTwelfth, payload, frame, tailStack,
        x, q, z, y, a, b, c, archiveTowerStack, archiveFrame, tower,
        A, B, applyLOArguments, List.append_assoc] using hlift
  | succ k =>
      let a := app (tower (k + 2)) x
      let b := app (app (tower 2) payload) a
      let c := app (app (tower k) x) a
      let nextHead := app (app s tailStack)
        (app (tower predecessor) tailStack)
      have hlift := archiveTowerStack_positive_root_LOStep_suffix
        predecessor tailStack (a :: b :: c :: q :: z :: y :: sourceSuffix)
      simpa [positiveTwoLevelAfterEleventh,
        positiveTwoLevelAfterTwelfth, payload, frame, tailStack,
        x, q, z, y, a, b, c, nextHead, archiveTowerStack, archiveFrame,
        tower, A, B, applyLOArguments, List.append_assoc] using hlift

#print axioms positiveTwoLevel_twelfth_forced_LOStep

theorem positiveTwoLevel_twelve_LOStepsExact
    (frameLabel predecessor tailLevel : Nat) (sourceSuffix : List Tpl) :
    LOStepsExact 12
      (applyLOArguments
        (archiveActive 2
          (archiveTowerStack [predecessor + 1, tailLevel + 1]
            (archiveFrame frameLabel))) sourceSuffix)
      (positiveTwoLevelAfterTwelfth predecessor tailLevel frameLabel
        (archiveTowerStack [predecessor + 1, tailLevel + 1]
          (archiveFrame frameLabel)) sourceSuffix) := by
  let payload := archiveTowerStack [predecessor + 1, tailLevel + 1]
    (archiveFrame frameLabel)
  let afterEleventh := positiveTwoLevelAfterEleventh predecessor tailLevel
    frameLabel payload sourceSuffix
  let afterTwelfth := positiveTwoLevelAfterTwelfth predecessor tailLevel
    frameLabel payload sourceSuffix
  have h11 := positiveTwoLevel_eleven_LOStepsExact
    frameLabel predecessor tailLevel sourceSuffix
  have h11' : LOStepsExact 11
      (applyLOArguments (archiveActive 2 payload) sourceSuffix)
      afterEleventh := by
    change LOStepsExact 11
      (applyLOArguments (archiveActive 2 payload) sourceSuffix)
      (positiveTwoLevelAfterEleventh predecessor tailLevel frameLabel
        payload sourceSuffix) at h11
    exact h11
  have h12 := positiveTwoLevel_twelfth_forced_LOStep
    frameLabel predecessor tailLevel sourceSuffix
  have h12' : LOStepsExact 1 afterEleventh afterTwelfth := by
    simpa [afterEleventh, afterTwelfth, payload] using
      LOStepsExact.next h12 (LOStepsExact.refl afterTwelfth)
  have htotal := loStepsExact_trans h11' h12'
  simpa [afterTwelfth, payload] using htotal

#print axioms positiveTwoLevel_twelve_LOStepsExact

theorem positiveTwoLevel_thirteenth_forced_LOStep
    (frameLabel predecessor tailLevel : Nat) (sourceSuffix : List Tpl) :
    LOStep
      (positiveTwoLevelAfterTwelfth predecessor tailLevel frameLabel
        (archiveTowerStack [predecessor + 1, tailLevel + 1]
          (archiveFrame frameLabel)) sourceSuffix)
      (positiveTwoLevelAfterThirteenth predecessor tailLevel frameLabel
        (archiveTowerStack [predecessor + 1, tailLevel + 1]
          (archiveFrame frameLabel)) sourceSuffix) := by
  let frame := archiveFrame frameLabel
  let tailStack := archiveTowerStack [tailLevel + 1] frame
  let payload := archiveTowerStack [predecessor + 1, tailLevel + 1] frame
  let x := app (tower 3) payload
  let q := app (app (tower tailLevel) frame) x
  let z := app (app (tower predecessor) tailStack) x
  let y := app (app (tower 1) payload) x
  cases frameLabel with
  | zero =>
      let a := app (tower 1) x
      let b := app x a
      let c := app (app x (app B x)) a
      let nextHead := app (app s x) (app (tower 0) x)
      have hroot : LOStep
          (app (app (app s s) (tower 0)) x)
          nextHead := LOStep.root s (tower 0) x
      have hargs : 3 ≤
          (spineArgs (app (app (app s s) (tower 0)) x)).length := by
        simp [spineArgs]
      have hlift := loStep_lift_over_argument_suffix hroot hargs
        (c :: app b c :: q :: z :: y :: sourceSuffix)
      simpa [positiveTwoLevelAfterTwelfth,
        positiveTwoLevelAfterThirteenth, payload, frame, tailStack,
        x, q, z, y, a, b, c, nextHead, archiveTowerStack,
        archiveFrame, tower, A, B, applyLOArguments, List.append_assoc]
        using hlift
  | succ k =>
      let a := app (tower (k + 2)) x
      let b := app (app (tower 2) payload) a
      let c := app (app (tower k) x) a
      let u := app (tower predecessor) tailStack
      let nextHead := app (app tailStack a) (app u a)
      have hroot : LOStep
          (app (app (app s tailStack) u) a)
          nextHead := LOStep.root tailStack u a
      have hargs : 3 ≤
          (spineArgs (app (app (app s tailStack) u) a)).length := by
        simp [spineArgs]
      have hlift := loStep_lift_over_argument_suffix hroot hargs
        (b :: c :: q :: z :: y :: sourceSuffix)
      simpa [positiveTwoLevelAfterTwelfth,
        positiveTwoLevelAfterThirteenth, payload, frame, tailStack,
        x, q, z, y, a, b, c, u, nextHead, archiveTowerStack,
        archiveFrame, tower, A, B, applyLOArguments, List.append_assoc]
        using hlift

#print axioms positiveTwoLevel_thirteenth_forced_LOStep

theorem positiveTwoLevel_thirteen_LOStepsExact
    (frameLabel predecessor tailLevel : Nat) (sourceSuffix : List Tpl) :
    LOStepsExact 13
      (applyLOArguments
        (archiveActive 2
          (archiveTowerStack [predecessor + 1, tailLevel + 1]
            (archiveFrame frameLabel))) sourceSuffix)
      (positiveTwoLevelAfterThirteenth predecessor tailLevel frameLabel
        (archiveTowerStack [predecessor + 1, tailLevel + 1]
          (archiveFrame frameLabel)) sourceSuffix) := by
  let payload := archiveTowerStack [predecessor + 1, tailLevel + 1]
    (archiveFrame frameLabel)
  let afterTwelfth := positiveTwoLevelAfterTwelfth predecessor tailLevel
    frameLabel payload sourceSuffix
  let afterThirteenth := positiveTwoLevelAfterThirteenth predecessor tailLevel
    frameLabel payload sourceSuffix
  have h12 := positiveTwoLevel_twelve_LOStepsExact
    frameLabel predecessor tailLevel sourceSuffix
  have h12' : LOStepsExact 12
      (applyLOArguments (archiveActive 2 payload) sourceSuffix)
      afterTwelfth := by
    change LOStepsExact 12
      (applyLOArguments (archiveActive 2 payload) sourceSuffix)
      (positiveTwoLevelAfterTwelfth predecessor tailLevel frameLabel
        payload sourceSuffix) at h12
    exact h12
  have h13 := positiveTwoLevel_thirteenth_forced_LOStep
    frameLabel predecessor tailLevel sourceSuffix
  have h13' : LOStepsExact 1 afterTwelfth afterThirteenth := by
    simpa [afterTwelfth, afterThirteenth, payload] using
      LOStepsExact.next h13 (LOStepsExact.refl afterThirteenth)
  have htotal := loStepsExact_trans h12' h13'
  simpa [afterThirteenth, payload] using htotal

#print axioms positiveTwoLevel_thirteen_LOStepsExact

private theorem tplLeaves_pos (term : Tpl) : 0 < tplLeaves term := by
  induction term with
  | s => simp [tplLeaves]
  | hole _ => simp [tplLeaves]
  | app left right ihLeft ihRight =>
      simp [tplLeaves, ihLeft, ihRight]

private theorem app_ne_s (left right : Tpl) : app left right ≠ s := by
  intro heq
  have hleft := tplLeaves_pos left
  have hright := tplLeaves_pos right
  have hleaves := congrArg tplLeaves heq
  simp [tplLeaves] at hleaves
  omega

theorem positiveTwoLevel_no_counter_reentry_twelve
    (frameLabel predecessor tailLevel counter frameLevel : Nat) (seed : Tpl)
    (sourceSuffix targetSuffix : List Tpl) :
    ¬ LOStepsExact 12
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
  let source := applyLOArguments (archiveActive 2 payload) sourceSuffix
  let targetPayload := archivePayload counter frameLevel seed
  let target := applyLOArguments (archiveActive 2 targetPayload) targetSuffix
  let afterTwelfth := positiveTwoLevelAfterTwelfth predecessor tailLevel
    frameLabel payload sourceSuffix
  have hforced : LOStepsExact 12 source afterTwelfth := by
    simpa [source, afterTwelfth, payload, frame] using
      positiveTwoLevel_twelve_LOStepsExact
        frameLabel predecessor tailLevel sourceSuffix
  have htarget1 : (spineArgs target).take 1 = [s] := by
    rw [terminalSpineArgs_applyLOArguments]
    simp [targetPayload, archiveActive, spineArgs, tower, B]
  intro hreach
  have heq := loStepsExact_functional hforced hreach
  cases frameLabel with
  | zero =>
      have hsource2 : (spineArgs afterTwelfth).take 2 = [s, tower 0] := by
        dsimp only [afterTwelfth, positiveTwoLevelAfterTwelfth]
        rw [terminalSpineArgs_applyLOArguments]
        simp [spineArgs, payload, frame,
          archiveTowerStack, archiveFrame, tower, A, B]
      have htarget2 : (spineArgs target).take 2 = [s, tower 1] := by
        rw [terminalSpineArgs_applyLOArguments]
        simp [targetPayload, archiveActive, spineArgs, tower, B]
      have hspine := congrArg (fun t => (spineArgs t).take 2) heq
      rw [hsource2, htarget2] at hspine
      have hterm : tower 0 = tower 1 := by
        have htail := (List.cons.inj hspine).2
        exact (List.cons.inj htail).1
      have hleaves := congrArg tplLeaves hterm
      rw [tower_tpl_leaves, tower_tpl_leaves] at hleaves
      omega
  | succ k =>
      have hsource1 : (spineArgs afterTwelfth).take 1 = [tailStack] := by
        dsimp only [afterTwelfth, positiveTwoLevelAfterTwelfth]
        rw [terminalSpineArgs_applyLOArguments]
        simp [spineArgs, tailStack, frame, archiveFrame,
          archiveTowerStack, tower, A, B]
      have hspine := congrArg (fun t => (spineArgs t).take 1) heq
      rw [hsource1, htarget1] at hspine
      have hterm : tailStack = s := (List.cons.inj hspine).1
      exact app_ne_s (tower (tailLevel + 1)) frame hterm

#print axioms positiveTwoLevel_no_counter_reentry_twelve

theorem positiveTwoLevel_no_counter_reentry_thirteen
    (frameLabel predecessor tailLevel counter frameLevel : Nat) (seed : Tpl)
    (sourceSuffix targetSuffix : List Tpl) :
    ¬ LOStepsExact 13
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
  let source := applyLOArguments (archiveActive 2 payload) sourceSuffix
  let targetPayload := archivePayload counter frameLevel seed
  let target := applyLOArguments (archiveActive 2 targetPayload) targetSuffix
  let afterThirteenth := positiveTwoLevelAfterThirteenth predecessor tailLevel
    frameLabel payload sourceSuffix
  have hforced : LOStepsExact 13 source afterThirteenth := by
    simpa [source, afterThirteenth, payload, frame] using
      positiveTwoLevel_thirteen_LOStepsExact
        frameLabel predecessor tailLevel sourceSuffix
  have htarget3 : (spineArgs target).take 3 =
      [s, tower 1, targetPayload] := by
    rw [terminalSpineArgs_applyLOArguments]
    simp [targetPayload, archiveActive, spineArgs, tower, B]
  intro hreach
  have heq := loStepsExact_functional hforced hreach
  cases frameLabel with
  | zero =>
      have hsource1 : (spineArgs afterThirteenth).take 1 = [x] := by
        dsimp only [afterThirteenth, positiveTwoLevelAfterThirteenth]
        rw [terminalSpineArgs_applyLOArguments]
        simp [spineArgs, x, payload, frame,
          archiveTowerStack, archiveFrame, tower, A, B]
      have htarget1 : (spineArgs target).take 1 = [s] := by
        rw [terminalSpineArgs_applyLOArguments]
        simp [targetPayload, archiveActive, spineArgs, tower, B]
      have hspine := congrArg (fun t => (spineArgs t).take 1) heq
      rw [hsource1, htarget1] at hspine
      have hterm : x = s := (List.cons.inj hspine).1
      exact app_ne_s (tower 3) payload hterm
  | succ k =>
      have hsource3 : (spineArgs afterThirteenth).take 3 =
          [s, tower tailLevel, frame] := by
        dsimp only [afterThirteenth, positiveTwoLevelAfterThirteenth]
        rw [terminalSpineArgs_applyLOArguments]
        simp [spineArgs, frame, archiveTowerStack,
          archiveFrame, tower, A, B]
      have hspine := congrArg (fun t => (spineArgs t).take 3) heq
      rw [hsource3, htarget3] at hspine
      have htail := (List.cons.inj hspine).2
      have hthirdTail := (List.cons.inj htail).2
      have hthirdEq := (List.cons.inj hthirdTail).1
      have hsourceLength : (spineArgs frame).length = 2 := by
        simp [frame, archiveFrame, spineArgs]
      have htargetLength := archivePayload_spineArgs_length
        counter frameLevel seed
      have hlength := congrArg (fun t => (spineArgs t).length) hthirdEq
      rw [hsourceLength, htargetLength] at hlength
      omega

#print axioms positiveTwoLevel_no_counter_reentry_thirteen

theorem positiveTwoLevel_fourteenth_forced_LOStep
    (frameLabel predecessor tailLevel : Nat) (sourceSuffix : List Tpl) :
    LOStep
      (positiveTwoLevelAfterThirteenth predecessor tailLevel frameLabel
        (archiveTowerStack [predecessor + 1, tailLevel + 1]
          (archiveFrame frameLabel)) sourceSuffix)
      (positiveTwoLevelAfterFourteenth predecessor tailLevel frameLabel
        (archiveTowerStack [predecessor + 1, tailLevel + 1]
          (archiveFrame frameLabel)) sourceSuffix) := by
  let frame := archiveFrame frameLabel
  let tailStack := archiveTowerStack [tailLevel + 1] frame
  let payload := archiveTowerStack [predecessor + 1, tailLevel + 1] frame
  let x := app (tower 3) payload
  let q := app (app (tower tailLevel) frame) x
  let z := app (app (tower predecessor) tailStack) x
  let y := app (app (tower 1) payload) x
  cases frameLabel with
  | zero =>
      let a := app (tower 1) x
      let b := app x a
      let c := app (app x (app B x)) a
      let nextHead := app (app x c)
        (app (app (tower 0) x) c)
      have hroot : LOStep
          (app (app (app s x) (app (tower 0) x)) c)
          nextHead := LOStep.root x (app (tower 0) x) c
      have hargs : 3 ≤
          (spineArgs (app (app (app s x) (app (tower 0) x)) c)).length := by
        simp [spineArgs]
      have hlift := loStep_lift_over_argument_suffix hroot hargs
        (app b c :: q :: z :: y :: sourceSuffix)
      simpa [positiveTwoLevelAfterThirteenth,
        positiveTwoLevelAfterFourteenth, payload, frame, tailStack,
        x, q, z, y, a, b, c, nextHead, archiveTowerStack,
        archiveFrame, tower, A, B, applyLOArguments, List.append_assoc]
        using hlift
  | succ k =>
      let a := app (tower (k + 2)) x
      let b := app (app (tower 2) payload) a
      let c := app (app (tower k) x) a
      let u := app (tower predecessor) tailStack
      let nextHead := app (app s frame)
        (app (tower (k + 1)) frame)
      have hlift := archiveTowerStack_positive_root_LOStep_suffix
        tailLevel frame
        (a :: app u a :: b :: c :: q :: z :: y :: sourceSuffix)
      simpa [positiveTwoLevelAfterThirteenth,
        positiveTwoLevelAfterFourteenth, payload, frame, tailStack,
        x, q, z, y, a, b, c, u, nextHead, archiveTowerStack,
        archiveFrame, tower, A, B, applyLOArguments, List.append_assoc]
        using hlift

#print axioms positiveTwoLevel_fourteenth_forced_LOStep

theorem positiveTwoLevel_fourteen_LOStepsExact
    (frameLabel predecessor tailLevel : Nat) (sourceSuffix : List Tpl) :
    LOStepsExact 14
      (applyLOArguments
        (archiveActive 2
          (archiveTowerStack [predecessor + 1, tailLevel + 1]
            (archiveFrame frameLabel))) sourceSuffix)
      (positiveTwoLevelAfterFourteenth predecessor tailLevel frameLabel
        (archiveTowerStack [predecessor + 1, tailLevel + 1]
          (archiveFrame frameLabel)) sourceSuffix) := by
  let payload := archiveTowerStack [predecessor + 1, tailLevel + 1]
    (archiveFrame frameLabel)
  let afterThirteenth := positiveTwoLevelAfterThirteenth predecessor tailLevel
    frameLabel payload sourceSuffix
  let afterFourteenth := positiveTwoLevelAfterFourteenth predecessor tailLevel
    frameLabel payload sourceSuffix
  have h13 := positiveTwoLevel_thirteen_LOStepsExact
    frameLabel predecessor tailLevel sourceSuffix
  have h13' : LOStepsExact 13
      (applyLOArguments (archiveActive 2 payload) sourceSuffix)
      afterThirteenth := by
    change LOStepsExact 13
      (applyLOArguments (archiveActive 2 payload) sourceSuffix)
      (positiveTwoLevelAfterThirteenth predecessor tailLevel frameLabel
        payload sourceSuffix) at h13
    exact h13
  have h14 := positiveTwoLevel_fourteenth_forced_LOStep
    frameLabel predecessor tailLevel sourceSuffix
  have h14' : LOStepsExact 1 afterThirteenth afterFourteenth := by
    simpa [afterThirteenth, afterFourteenth, payload] using
      LOStepsExact.next h14 (LOStepsExact.refl afterFourteenth)
  have htotal := loStepsExact_trans h13' h14'
  simpa [afterFourteenth, payload] using htotal

#print axioms positiveTwoLevel_fourteen_LOStepsExact

theorem positiveTwoLevel_fifteenth_forced_LOStep
    (frameLabel predecessor tailLevel : Nat) (sourceSuffix : List Tpl) :
    LOStep
      (positiveTwoLevelAfterFourteenth predecessor tailLevel frameLabel
        (archiveTowerStack [predecessor + 1, tailLevel + 1]
          (archiveFrame frameLabel)) sourceSuffix)
      (positiveTwoLevelAfterFifteenth predecessor tailLevel frameLabel
        (archiveTowerStack [predecessor + 1, tailLevel + 1]
          (archiveFrame frameLabel)) sourceSuffix) := by
  let frame := archiveFrame frameLabel
  let tailStack := archiveTowerStack [tailLevel + 1] frame
  let payload := archiveTowerStack [predecessor + 1, tailLevel + 1] frame
  let x := app (tower 3) payload
  let q := app (app (tower tailLevel) frame) x
  let z := app (app (tower predecessor) tailStack) x
  let y := app (app (tower 1) payload) x
  cases frameLabel with
  | zero =>
      let a := app (tower 1) x
      let b := app x a
      let c := app (app x (app B x)) a
      let oldC := app (app (tower 0) x) c
      let nextHead := app (app s payload) (app (tower 2) payload)
      have hlift := archiveTowerStack_positive_root_LOStep_suffix
        2 payload (c :: oldC :: app b c :: q :: z :: y :: sourceSuffix)
      simpa [positiveTwoLevelAfterFourteenth,
        positiveTwoLevelAfterFifteenth, payload, frame, tailStack,
        x, q, z, y, a, b, c, oldC, nextHead, archiveTowerStack,
        archiveFrame, tower, A, B, applyLOArguments, List.append_assoc]
        using hlift
  | succ k =>
      let a := app (tower (k + 2)) x
      let b := app (app (tower 2) payload) a
      let c := app (app (tower k) x) a
      let u := app (tower predecessor) tailStack
      let nextHead := app (app frame a)
        (app (app (tower tailLevel) frame) a)
      have hroot : LOStep
          (app (app (app s frame) (app (tower tailLevel) frame)) a)
          nextHead := LOStep.root frame (app (tower tailLevel) frame) a
      have hargs : 3 ≤
          (spineArgs
            (app (app (app s frame) (app (tower (k + 1)) frame)) a)).length := by
        simp [spineArgs]
      have hlift := loStep_lift_over_argument_suffix hroot hargs
        (app u a :: b :: c :: q :: z :: y :: sourceSuffix)
      simpa [positiveTwoLevelAfterFourteenth,
        positiveTwoLevelAfterFifteenth, payload, frame, tailStack,
        x, q, z, y, a, b, c, u, nextHead, archiveTowerStack,
        archiveFrame, tower, A, B, applyLOArguments, List.append_assoc]
        using hlift

#print axioms positiveTwoLevel_fifteenth_forced_LOStep

theorem positiveTwoLevel_sixteenth_forced_LOStep
    (frameLabel predecessor tailLevel : Nat) (sourceSuffix : List Tpl) :
    LOStep
      (positiveTwoLevelAfterFifteenth predecessor tailLevel frameLabel
        (archiveTowerStack [predecessor + 1, tailLevel + 1]
          (archiveFrame frameLabel)) sourceSuffix)
      (positiveTwoLevelAfterSixteenth predecessor tailLevel frameLabel
        (archiveTowerStack [predecessor + 1, tailLevel + 1]
          (archiveFrame frameLabel)) sourceSuffix) := by
  let frame := archiveFrame frameLabel
  let tailStack := archiveTowerStack [tailLevel + 1] frame
  let payload := archiveTowerStack [predecessor + 1, tailLevel + 1] frame
  let x := app (tower 3) payload
  let q := app (app (tower tailLevel) frame) x
  let z := app (app (tower predecessor) tailStack) x
  let y := app (app (tower 1) payload) x
  cases frameLabel with
  | zero =>
      let a := app (tower 1) x
      let b := app x a
      let c := app (app x (app B x)) a
      let oldC := app (app (tower 0) x) c
      let nextHead := app (app payload c)
        (app (app (tower 2) payload) c)
      have hroot : LOStep
          (app (app (app s payload) (app (tower 2) payload)) c)
          nextHead := LOStep.root payload (app (tower 2) payload) c
      have hargs : 3 ≤
          (spineArgs
            (app (app (app s payload) (app (tower 2) payload)) c)).length := by
        simp [spineArgs]
      have hlift := loStep_lift_over_argument_suffix hroot hargs
        (oldC :: app b c :: q :: z :: y :: sourceSuffix)
      simpa [positiveTwoLevelAfterFifteenth,
        positiveTwoLevelAfterSixteenth, payload, frame, tailStack,
        x, q, z, y, a, b, c, oldC, nextHead, archiveTowerStack,
        archiveFrame, tower, A, B, applyLOArguments, List.append_assoc]
        using hlift
  | succ k =>
      let a := app (tower (k + 2)) x
      let b := app (app (tower 2) payload) a
      let c := app (app (tower k) x) a
      let u := app (tower predecessor) tailStack
      let nextHead := app (app (tower (k + 1)) a)
        (app (tower (k + 2)) a)
      have hroot : LOStep
          (app (app (app s (tower (k + 1))) (tower (k + 2))) a)
          nextHead := LOStep.root (tower (k + 1)) (tower (k + 2)) a
      have hargs : 3 ≤
          (spineArgs
            (app (app (app s (tower (k + 1))) (tower (k + 2))) a)).length := by
        simp [spineArgs]
      have hlift := loStep_lift_over_argument_suffix hroot hargs
        (app (app (tower tailLevel) frame) a :: app u a ::
          b :: c :: q :: z :: y :: sourceSuffix)
      simpa [positiveTwoLevelAfterFifteenth,
        positiveTwoLevelAfterSixteenth, payload, frame, tailStack,
        x, q, z, y, a, b, c, u, nextHead, archiveTowerStack,
        archiveFrame, tower, A, B, applyLOArguments, List.append_assoc]
        using hlift

#print axioms positiveTwoLevel_sixteenth_forced_LOStep

theorem positiveTwoLevel_fifteen_LOStepsExact
    (frameLabel predecessor tailLevel : Nat) (sourceSuffix : List Tpl) :
    LOStepsExact 15
      (applyLOArguments
        (archiveActive 2
          (archiveTowerStack [predecessor + 1, tailLevel + 1]
            (archiveFrame frameLabel))) sourceSuffix)
      (positiveTwoLevelAfterFifteenth predecessor tailLevel frameLabel
        (archiveTowerStack [predecessor + 1, tailLevel + 1]
          (archiveFrame frameLabel)) sourceSuffix) := by
  let payload := archiveTowerStack [predecessor + 1, tailLevel + 1]
    (archiveFrame frameLabel)
  let afterFourteenth := positiveTwoLevelAfterFourteenth predecessor tailLevel
    frameLabel payload sourceSuffix
  let afterFifteenth := positiveTwoLevelAfterFifteenth predecessor tailLevel
    frameLabel payload sourceSuffix
  have h14 := positiveTwoLevel_fourteen_LOStepsExact
    frameLabel predecessor tailLevel sourceSuffix
  have h14' : LOStepsExact 14
      (applyLOArguments (archiveActive 2 payload) sourceSuffix)
      afterFourteenth := by
    change LOStepsExact 14
      (applyLOArguments (archiveActive 2 payload) sourceSuffix)
      (positiveTwoLevelAfterFourteenth predecessor tailLevel frameLabel
        payload sourceSuffix) at h14
    exact h14
  have h15 := positiveTwoLevel_fifteenth_forced_LOStep
    frameLabel predecessor tailLevel sourceSuffix
  have h15' : LOStepsExact 1 afterFourteenth afterFifteenth := by
    simpa [afterFourteenth, afterFifteenth, payload] using
      LOStepsExact.next h15 (LOStepsExact.refl afterFifteenth)
  have htotal := loStepsExact_trans h14' h15'
  simpa [afterFifteenth, payload] using htotal

#print axioms positiveTwoLevel_fifteen_LOStepsExact

theorem positiveTwoLevel_sixteen_LOStepsExact
    (frameLabel predecessor tailLevel : Nat) (sourceSuffix : List Tpl) :
    LOStepsExact 16
      (applyLOArguments
        (archiveActive 2
          (archiveTowerStack [predecessor + 1, tailLevel + 1]
            (archiveFrame frameLabel))) sourceSuffix)
      (positiveTwoLevelAfterSixteenth predecessor tailLevel frameLabel
        (archiveTowerStack [predecessor + 1, tailLevel + 1]
          (archiveFrame frameLabel)) sourceSuffix) := by
  let payload := archiveTowerStack [predecessor + 1, tailLevel + 1]
    (archiveFrame frameLabel)
  let afterFifteenth := positiveTwoLevelAfterFifteenth predecessor tailLevel
    frameLabel payload sourceSuffix
  let afterSixteenth := positiveTwoLevelAfterSixteenth predecessor tailLevel
    frameLabel payload sourceSuffix
  have h15 := positiveTwoLevel_fifteen_LOStepsExact
    frameLabel predecessor tailLevel sourceSuffix
  have h15' : LOStepsExact 15
      (applyLOArguments (archiveActive 2 payload) sourceSuffix)
      afterFifteenth := by
    change LOStepsExact 15
      (applyLOArguments (archiveActive 2 payload) sourceSuffix)
      (positiveTwoLevelAfterFifteenth predecessor tailLevel frameLabel
        payload sourceSuffix) at h15
    exact h15
  have h16 := positiveTwoLevel_sixteenth_forced_LOStep
    frameLabel predecessor tailLevel sourceSuffix
  have h16' : LOStepsExact 1 afterFifteenth afterSixteenth := by
    simpa [afterFifteenth, afterSixteenth, payload] using
      LOStepsExact.next h16 (LOStepsExact.refl afterSixteenth)
  have htotal := loStepsExact_trans h15' h16'
  simpa [afterSixteenth, payload] using htotal

#print axioms positiveTwoLevel_sixteen_LOStepsExact

theorem positiveTwoLevel_eighteen_LOStepsExact
    (frameIndex predecessor tailLevel : Nat) (sourceSuffix : List Tpl) :
    LOStepsExact 18
      (applyLOArguments
        (archiveActive 2
          (archiveTowerStack [predecessor + 1, tailLevel + 1]
            (archiveFrame (frameIndex + 1)))) sourceSuffix)
      (positiveTwoLevelAfterEighteenth predecessor tailLevel frameIndex
        (archiveTowerStack [predecessor + 1, tailLevel + 1]
          (archiveFrame (frameIndex + 1))) sourceSuffix) := by
  let payload := archiveTowerStack [predecessor + 1, tailLevel + 1]
    (archiveFrame (frameIndex + 1))
  let afterSixteenth := positiveTwoLevelAfterSixteenth predecessor tailLevel
    (frameIndex + 1) payload sourceSuffix
  let afterEighteenth := positiveTwoLevelAfterEighteenth predecessor tailLevel
    frameIndex payload sourceSuffix
  have h16 := positiveTwoLevel_sixteen_LOStepsExact
    (frameIndex + 1) predecessor tailLevel sourceSuffix
  have h16' : LOStepsExact 16
      (applyLOArguments (archiveActive 2 payload) sourceSuffix)
      afterSixteenth := by
    change LOStepsExact 16
      (applyLOArguments (archiveActive 2 payload) sourceSuffix)
      (positiveTwoLevelAfterSixteenth predecessor tailLevel
        (frameIndex + 1) payload sourceSuffix) at h16
    exact h16
  let frame := archiveFrame (frameIndex + 1)
  let tailStack := archiveTowerStack [tailLevel + 1] frame
  let x := app (tower 3) payload
  let a := app (tower (frameIndex + 2)) x
  let seed := app (tower (frameIndex + 2)) a
  let u := app (tower predecessor) tailStack
  let b := app (app (tower 2) payload) a
  let c := app (app (tower frameIndex) x) a
  let q := app (app (tower tailLevel) frame) x
  let z := app (app (tower predecessor) tailStack) x
  let y := app (app (tower 1) payload) x
  have hmacro := archiveTower_positive_iterator_suffix_lo_exact
    frameIndex a seed
      (app (app (tower tailLevel) frame) a :: app u a ::
        b :: c :: q :: z :: y :: sourceSuffix)
  have hmacro' : LOStepsExact 2 afterSixteenth afterEighteenth := by
    simpa [afterSixteenth, afterEighteenth,
      positiveTwoLevelAfterSixteenth, positiveTwoLevelAfterEighteenth,
      payload, frame, tailStack, x, a, seed, u, b, c, q, z, y,
      archiveTowerStack, archiveFrame, tower, A, B,
      applyLOArguments, List.append_assoc] using hmacro
  have htotal := loStepsExact_trans h16' hmacro'
  simpa [afterEighteenth, payload] using htotal

#print axioms positiveTwoLevel_eighteen_LOStepsExact

private theorem tower_ne_s (n : Nat) : tower n ≠ s := by
  intro heq
  have hleaves := congrArg tplLeaves heq
  rw [tower_tpl_leaves] at hleaves
  simp [tplLeaves] at hleaves
  omega

theorem positiveTwoLevel_no_counter_reentry_fifteen
    (frameLabel predecessor tailLevel counter frameLevel : Nat) (seed : Tpl)
    (sourceSuffix targetSuffix : List Tpl) :
    ¬ LOStepsExact 15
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
  let source := applyLOArguments (archiveActive 2 payload) sourceSuffix
  let targetPayload := archivePayload counter frameLevel seed
  let target := applyLOArguments (archiveActive 2 targetPayload) targetSuffix
  let afterFifteenth := positiveTwoLevelAfterFifteenth predecessor tailLevel
    frameLabel payload sourceSuffix
  have hforced : LOStepsExact 15 source afterFifteenth := by
    simpa [source, afterFifteenth, payload, frame] using
      positiveTwoLevel_fifteen_LOStepsExact
        frameLabel predecessor tailLevel sourceSuffix
  have htarget1 : (spineArgs target).take 1 = [s] := by
    rw [terminalSpineArgs_applyLOArguments]
    simp [targetPayload, archiveActive, spineArgs, tower, B]
  intro hreach
  have heq := loStepsExact_functional hforced hreach
  cases frameLabel with
  | zero =>
      have hsource1 : (spineArgs afterFifteenth).take 1 = [payload] := by
        dsimp only [afterFifteenth, positiveTwoLevelAfterFifteenth]
        rw [terminalSpineArgs_applyLOArguments]
        simp [spineArgs, payload, frame, archiveTowerStack,
          archiveFrame, tower, A, B]
      have hspine := congrArg (fun t => (spineArgs t).take 1) heq
      rw [hsource1, htarget1] at hspine
      have hterm : payload = s := (List.cons.inj hspine).1
      exact app_ne_s (tower (predecessor + 1)) tailStack hterm
  | succ k =>
      have hsource1 : (spineArgs afterFifteenth).take 1 =
          [tower (k + 1)] := by
        dsimp only [afterFifteenth, positiveTwoLevelAfterFifteenth]
        rw [terminalSpineArgs_applyLOArguments]
        simp [spineArgs, archiveFrame, tower, A, B]
      have hspine := congrArg (fun t => (spineArgs t).take 1) heq
      rw [hsource1, htarget1] at hspine
      have hterm : tower (k + 1) = s := (List.cons.inj hspine).1
      exact tower_ne_s (k + 1) hterm

#print axioms positiveTwoLevel_no_counter_reentry_fifteen

theorem positiveTwoLevel_no_counter_reentry_sixteen
    (frameLabel predecessor tailLevel counter frameLevel : Nat) (seed : Tpl)
    (sourceSuffix targetSuffix : List Tpl) :
    ¬ LOStepsExact 16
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
  let source := applyLOArguments (archiveActive 2 payload) sourceSuffix
  let targetPayload := archivePayload counter frameLevel seed
  let target := applyLOArguments (archiveActive 2 targetPayload) targetSuffix
  let afterSixteenth := positiveTwoLevelAfterSixteenth predecessor tailLevel
    frameLabel payload sourceSuffix
  have hforced : LOStepsExact 16 source afterSixteenth := by
    simpa [source, afterSixteenth, payload, frame] using
      positiveTwoLevel_sixteen_LOStepsExact
        frameLabel predecessor tailLevel sourceSuffix
  have htarget3 : (spineArgs target).take 3 =
      [s, tower 1, targetPayload] := by
    rw [terminalSpineArgs_applyLOArguments]
    simp [targetPayload, archiveActive, spineArgs, tower, B]
  intro hreach
  have heq := loStepsExact_functional hforced hreach
  cases frameLabel with
  | zero =>
      have hsource3 : (spineArgs afterSixteenth).take 3 =
          [s, tower predecessor, tailStack] := by
        dsimp only [afterSixteenth, positiveTwoLevelAfterSixteenth]
        rw [terminalSpineArgs_applyLOArguments]
        simp [spineArgs, payload, tailStack, archiveTowerStack,
          archiveFrame, tower, A, B]
      have hspine := congrArg (fun t => (spineArgs t).take 3) heq
      rw [hsource3, htarget3] at hspine
      have htail := (List.cons.inj hspine).2
      have hpredEq := (List.cons.inj htail).1
      have hleaves := congrArg tplLeaves hpredEq
      rw [tower_tpl_leaves, tower_tpl_leaves] at hleaves
      have hpred : predecessor = 1 := by omega
      have hthirdTail := (List.cons.inj htail).2
      have hstackEq := (List.cons.inj hthirdTail).1
      have hsourceLength : (spineArgs tailStack).length = 3 := by
        simp [tailStack, archiveTowerStack, spineArgs,
          tower_spineArgs_length]
      have htargetLength := archivePayload_spineArgs_length
        counter frameLevel seed
      have hlength := congrArg (fun t => (spineArgs t).length) hstackEq
      rw [hsourceLength, htargetLength] at hlength
      omega
  | succ k =>
      let a := app (tower (k + 2)) (app (tower 3) payload)
      have hsource3 : (spineArgs afterSixteenth).take 3 =
          [s, tower k, a] := by
        dsimp only [afterSixteenth, positiveTwoLevelAfterSixteenth]
        rw [terminalSpineArgs_applyLOArguments]
        simp [spineArgs, a, archiveFrame, tower, A, B]
      have hspine := congrArg (fun t => (spineArgs t).take 3) heq
      rw [hsource3, htarget3] at hspine
      have htail := (List.cons.inj hspine).2
      have hsecondEq := (List.cons.inj htail).1
      have hleaves := congrArg tplLeaves hsecondEq
      rw [tower_tpl_leaves, tower_tpl_leaves] at hleaves
      have hk : k = 1 := by omega
      have hthirdTail := (List.cons.inj htail).2
      have haEq := (List.cons.inj hthirdTail).1
      have hsourceLength : (spineArgs a).length = 3 := by
        simp [a, spineArgs, tower_spineArgs_length]
      have htargetLength := archivePayload_spineArgs_length
        counter frameLevel seed
      have hlength := congrArg (fun t => (spineArgs t).length) haEq
      rw [hsourceLength, htargetLength] at hlength
      omega

#print axioms positiveTwoLevel_no_counter_reentry_sixteen

theorem positiveTwoLevel_no_counter_reentry_eighteen
    (frameIndex predecessor tailLevel counter frameLevel : Nat) (seed : Tpl)
    (sourceSuffix targetSuffix : List Tpl) :
    ¬ LOStepsExact 18
      (applyLOArguments
        (archiveActive 2
          (archiveTowerStack [predecessor + 1, tailLevel + 1]
            (archiveFrame (frameIndex + 1)))) sourceSuffix)
      (applyLOArguments
        (archiveActive 2 (archivePayload counter frameLevel seed))
        targetSuffix) := by
  let frame := archiveFrame (frameIndex + 1)
  let tailStack := archiveTowerStack [tailLevel + 1] frame
  let payload := archiveTowerStack [predecessor + 1, tailLevel + 1] frame
  let source := applyLOArguments (archiveActive 2 payload) sourceSuffix
  let targetPayload := archivePayload counter frameLevel seed
  let target := applyLOArguments (archiveActive 2 targetPayload) targetSuffix
  let afterEighteenth := positiveTwoLevelAfterEighteenth predecessor
    tailLevel frameIndex payload sourceSuffix
  have hforced : LOStepsExact 18 source afterEighteenth := by
    simpa [source, afterEighteenth, payload, frame] using
      positiveTwoLevel_eighteen_LOStepsExact
        frameIndex predecessor tailLevel sourceSuffix
  have htarget3 : (spineArgs target).take 3 =
      [s, tower 1, targetPayload] := by
    rw [terminalSpineArgs_applyLOArguments]
    simp [targetPayload, archiveActive, spineArgs, tower, B]
  let a := app (tower (frameIndex + 2)) (app (tower 3) payload)
  let x := app (tower 3) payload
  intro hreach
  have heq := loStepsExact_functional hforced hreach
  have hsource3 : (spineArgs afterEighteenth).take 3 =
      [s, tower (frameIndex + 1), x] := by
    dsimp only [afterEighteenth, positiveTwoLevelAfterEighteenth]
    rw [terminalSpineArgs_applyLOArguments]
    simp [spineArgs, x, tower_succ_spineArgs]
  have hspine := congrArg (fun t => (spineArgs t).take 3) heq
  rw [hsource3, htarget3] at hspine
  have htail := (List.cons.inj hspine).2
  have hsecondEq := (List.cons.inj htail).1
  have hleaves := congrArg tplLeaves hsecondEq
  rw [tower_tpl_leaves, tower_tpl_leaves] at hleaves
  have hframeIndex : frameIndex = 0 := by omega
  have hthirdTail := (List.cons.inj htail).2
  have hxEq := (List.cons.inj hthirdTail).1
  have hsourceLength : (spineArgs x).length = 3 := by
    simp [x, spineArgs, tower_spineArgs_length]
  have htargetLength := archivePayload_spineArgs_length
    counter frameLevel seed
  have hlength := congrArg (fun t => (spineArgs t).length) hxEq
  rw [hsourceLength, htargetLength] at hlength
  omega

#print axioms positiveTwoLevel_no_counter_reentry_eighteen

theorem positiveTwoLevel_threeLayer_active_reentry_lo_exact
    (predecessor tailLevel : Nat) (sourceSuffix : List Tpl) :
    let frame := archiveFrame 2
    let levels := [predecessor + 1, tailLevel + 1]
    let payload := archiveTowerStack levels frame
    let x := app (tower 3) payload
    let a := app (tower 3) x
    let seed := app (tower 3) a
    let branchSuffix :=
      [app (app (tower 1) a) seed,
       app (app (tower tailLevel) frame) a,
       app (app (tower predecessor) (archiveTowerStack [tailLevel + 1] frame)) a,
       app (app (tower 2) payload) a,
       app (app (tower 1) x) a,
       app (app (tower tailLevel) frame) x,
       app (app (tower predecessor) (archiveTowerStack [tailLevel + 1] frame)) x,
       app (app (tower 1) payload) x] ++ sourceSuffix
    let xRecord := app (app (tower 2) x) seed
    let payloadRecord := app (app (tower 2) payload) seed
    let stackHistory := archiveTowerStackApplicationHistory levels frame seed
    LOStepsExact 27
      (applyLOArguments (archiveActive 2 payload) sourceSuffix)
      (let nextArg := app (app (tower tailLevel) frame) seed
       let restSuffix :=
         [app (app (tower predecessor)
             (archiveTowerStack [tailLevel + 1] frame)) seed,
          payloadRecord, xRecord] ++ branchSuffix
       applyLOArguments (archiveActive 2 seed) (nextArg :: restSuffix)) := by
  let frame := archiveFrame 2
  let levels := [predecessor + 1, tailLevel + 1]
  let payload := archiveTowerStack levels frame
  let x := app (tower 3) payload
  let a := app (tower 3) x
  let seed := app (tower 3) a
  let branchSuffix :=
    [app (app (tower 1) a) seed,
     app (app (tower tailLevel) frame) a,
     app (app (tower predecessor) (archiveTowerStack [tailLevel + 1] frame)) a,
     app (app (tower 2) payload) a,
     app (app (tower 1) x) a,
     app (app (tower tailLevel) frame) x,
     app (app (tower predecessor) (archiveTowerStack [tailLevel + 1] frame)) x,
     app (app (tower 1) payload) x] ++ sourceSuffix
  let xRecord := app (app (tower 2) x) seed
  let payloadRecord := app (app (tower 2) payload) seed
  let stackHistory := archiveTowerStackApplicationHistory levels frame seed
  let stackSuffix := payloadRecord :: xRecord :: branchSuffix
  let afterEighteen := positiveTwoLevelAfterEighteenth predecessor tailLevel
    1 payload sourceSuffix
  let afterTwenty := applyLOArguments
    (app (app x seed) xRecord) branchSuffix
  let afterTwentyTwo := applyLOArguments
    (app (app payload seed) payloadRecord) (xRecord :: branchSuffix)
  let afterStack := applyLOArguments (app frame seed)
    (stackHistory ++ stackSuffix)
  let nextArg := app (app (tower tailLevel) frame) seed
  let restSuffix :=
    [app (app (tower predecessor)
        (archiveTowerStack [tailLevel + 1] frame)) seed,
     payloadRecord, xRecord] ++ branchSuffix
  have h18 := positiveTwoLevel_eighteen_LOStepsExact
    1 predecessor tailLevel sourceSuffix
  have h18' : LOStepsExact 18
      (applyLOArguments (archiveActive 2 payload) sourceSuffix)
      afterEighteen := by
    simpa [afterEighteen, payload, frame, levels] using h18
  have h20 := archiveTower_positive_iterator_suffix_lo_exact
    2 x seed branchSuffix
  have h20' : LOStepsExact 2 afterEighteen afterTwenty := by
    change LOStepsExact 2
      (applyLOArguments (app (app (tower 3) x) seed) branchSuffix)
      (applyLOArguments (app (app x seed) xRecord) branchSuffix)
    exact h20
  have h22 := archiveTower_positive_iterator_suffix_lo_exact
    2 payload seed (xRecord :: branchSuffix)
  have h22' : LOStepsExact 2 afterTwenty afterTwentyTwo := by
    change LOStepsExact 2
      (applyLOArguments (app (app (tower 3) payload) seed)
        (xRecord :: branchSuffix))
      (applyLOArguments (app (app payload seed) payloadRecord)
        (xRecord :: branchSuffix))
    exact h22
  have hstack := archiveTowerStack_application_suffix_lo_exact
    levels frame seed (by
      intro level hmem
      simp [levels] at hmem
      rcases hmem with hfirst | hsecond <;> omega) stackSuffix
  have hstackHistory : stackHistory =
      [app (app (tower tailLevel) frame) seed,
       app (app (tower predecessor)
         (archiveTowerStack [tailLevel + 1] frame)) seed] := by
    simp [stackHistory, archiveTowerStackApplicationHistory,
      archiveTowerStack, levels, frame]
  have hstack' : LOStepsExact 4 afterTwentyTwo afterStack := by
    have hlength : 2 * levels.length = 4 := by simp [levels]
    rw [← hlength]
    simpa [afterTwentyTwo, afterStack, stackSuffix, stackHistory,
      hstackHistory, applyLOArguments, applyLOArguments_append,
      List.append_assoc] using hstack
  have hactivate := archiveFrame_activate_suffix_lo_exact
    2 seed nextArg restSuffix
  have hactivate' : LOStepsExact 1 afterStack
      (applyLOArguments (archiveActive 2 seed)
        (nextArg :: restSuffix)) := by
    simpa [afterStack, stackHistory, hstackHistory, nextArg,
      restSuffix, stackSuffix, applyLOArguments,
      applyLOArguments_append, List.append_assoc] using hactivate
  have htotal := loStepsExact_trans h18'
    (loStepsExact_trans h20'
      (loStepsExact_trans h22'
        (loStepsExact_trans hstack' hactivate')))
  have hcost : 18 + (2 + (2 + (4 + 1))) = 27 := by norm_num
  rw [hcost] at htotal
  simpa [frame, levels, payload, x, a, seed, branchSuffix, xRecord,
    payloadRecord, nextArg, restSuffix, archiveTowerStack, archiveFrame,
    tower, A, B] using htotal

#print axioms positiveTwoLevel_threeLayer_active_reentry_lo_exact

/-- After the 27-step positive two-level return, the new five-level positive
stack lies in the existing iterated stack-growth grammar. This composes the
specific re-entry with any finite number of subsequent growth rounds. -/
theorem positiveTwoLevel_iterated_active_reentry_lo_exact
    (predecessor tailLevel rounds : Nat) (sourceSuffix : List Tpl) :
    let frame := archiveFrame 2
    let payload := archiveTowerStack
      [predecessor + 1, tailLevel + 1] frame
    let x := app (tower 3) payload
    let a := app (tower 3) x
    let seed := app (tower 3) a
    let branchSuffix :=
      [app (app (tower 1) a) seed,
       app (app (tower tailLevel) frame) a,
       app (app (tower predecessor)
         (archiveTowerStack [tailLevel + 1] frame)) a,
       app (app (tower 2) payload) a,
       app (app (tower 1) x) a,
       app (app (tower tailLevel) frame) x,
       app (app (tower predecessor)
         (archiveTowerStack [tailLevel + 1] frame)) x,
       app (app (tower 1) payload) x] ++ sourceSuffix
    let xRecord := app (app (tower 2) x) seed
    let payloadRecord := app (app (tower 2) payload) seed
    let nextArg := app (app (tower tailLevel) frame) seed
    let restSuffix :=
      [app (app (tower predecessor)
          (archiveTowerStack [tailLevel + 1] frame)) seed,
       payloadRecord, xRecord] ++ branchSuffix
    let middleSuffix := nextArg :: restSuffix
    LOStepsExact (rounds ^ 2 + 12 * rounds + 27)
      (applyLOArguments
        (archiveActive 2
          (archiveTowerStack [predecessor + 1, tailLevel + 1]
            (archiveFrame 2))) sourceSuffix)
      (applyLOArguments
        (archiveActive 2
          (archiveTowerStack
            (archiveTowerStackIterLevels 2
              [3, 3, 3, predecessor + 1, tailLevel + 1] rounds)
            (archiveFrame 2)))
        (archiveTowerStackRunHistory 2 (archiveFrame 2)
          [3, 3, 3, predecessor + 1, tailLevel + 1] rounds ++ middleSuffix)) := by
  let frame := archiveFrame 2
  let payload := archiveTowerStack [predecessor + 1, tailLevel + 1] frame
  let x := app (tower 3) payload
  let a := app (tower 3) x
  let seed := app (tower 3) a
  let branchSuffix :=
    [app (app (tower 1) a) seed,
     app (app (tower tailLevel) frame) a,
     app (app (tower predecessor)
       (archiveTowerStack [tailLevel + 1] frame)) a,
     app (app (tower 2) payload) a,
     app (app (tower 1) x) a,
     app (app (tower tailLevel) frame) x,
     app (app (tower predecessor)
       (archiveTowerStack [tailLevel + 1] frame)) x,
     app (app (tower 1) payload) x] ++ sourceSuffix
  let xRecord := app (app (tower 2) x) seed
  let payloadRecord := app (app (tower 2) payload) seed
  let nextArg := app (app (tower tailLevel) frame) seed
  let restSuffix :=
    [app (app (tower predecessor)
        (archiveTowerStack [tailLevel + 1] frame)) seed,
     payloadRecord, xRecord] ++ branchSuffix
  let middleSuffix := nextArg :: restSuffix
  have hfirst : LOStepsExact 27
      (applyLOArguments
        (archiveActive 2
          (archiveTowerStack [predecessor + 1, tailLevel + 1] frame))
        sourceSuffix)
      (applyLOArguments
        (archiveActive 2
          (archiveTowerStack [3, 3, 3, predecessor + 1, tailLevel + 1]
            frame)) middleSuffix) := by
    have h := positiveTwoLevel_threeLayer_active_reentry_lo_exact
      predecessor tailLevel sourceSuffix
    simpa [middleSuffix, restSuffix, nextArg, payloadRecord, xRecord,
      branchSuffix, seed, a, x, payload, frame,
      archiveTowerStack, archiveFrame, tower, A, B,
      applyLOArguments, List.append_assoc] using h
  have hrounds := archiveActive_positive_tower_stack_iterated_lo_exact
    2 (by omega) [3, 3, 3, predecessor + 1, tailLevel + 1]
    (by simp) rounds middleSuffix
  have htotal := loStepsExact_trans hfirst hrounds
  have hcost : 27 +
      (rounds ^ 2 +
        (2 * ([3, 3, 3, predecessor + 1, tailLevel + 1] : List Nat).length + 2) * rounds) =
      rounds ^ 2 + 12 * rounds + 27 := by
    simp
    ring
  rw [hcost] at htotal
  simpa [frame, payload, x, a, seed, branchSuffix, xRecord,
    payloadRecord, nextArg, restSuffix, middleSuffix,
    archiveTowerStack, archiveFrame, tower, A, B,
    applyLOArguments, List.append_assoc] using htotal

#print axioms positiveTwoLevel_iterated_active_reentry_lo_exact

/-- Leaf monotonicity rules out any direct state-to-controller extraction
whose literal result has fewer than twenty leaves. This generalizes the
existing exclusion for the two literal dispatcher inputs `s` and `B`; it
does not rule out extraction through an enclosing context or a larger code. -/
theorem archiveCounterStackStateTerm_no_small_reduct
    (state : ArchiveCounterStackState) (suffix : List Tpl)
    (target : Tpl) (htarget : tplLeaves target < 20) :
    ¬ LOSteps (archiveCounterStackStateTerm state suffix) target := by
  intro hsteps
  have hmono := tplLeaves_le_of_LOSteps hsteps
  have hlarge := archiveCounterStackStateTerm_at_least_twenty_leaves
    state suffix
  omega

#print axioms archiveCounterStackStateTerm_no_small_reduct

theorem loStepsExact_cancel_prefix {n m : Nat} {source middle endpoint : Tpl}
    (hprefix : LOStepsExact n source middle)
    (hwhole : LOStepsExact (m + n) source endpoint) :
    LOStepsExact m middle endpoint := by
  induction hprefix generalizing m endpoint with
  | refl _ =>
      simpa using hwhole
  | next hstep hrest ih =>
      cases hwhole with
      | next hstep' hwhole' =>
          have hsame := loStep_functional hstep hstep'
          cases hsame
          exact ih hwhole'

#print axioms loStepsExact_cancel_prefix

theorem positiveTwoLevel_thirtyFive_no_counter_reentry
    (predecessor tailLevel counter frameLevel : Nat) (targetSeed : Tpl)
    (sourceSuffix targetSuffix : List Tpl) :
    ¬ LOStepsExact 35
      (applyLOArguments
        (archiveActive 2
          (archiveTowerStack [predecessor + 1, tailLevel + 1]
            (archiveFrame 2))) sourceSuffix)
      (applyLOArguments
        (archiveActive 2 (archivePayload counter frameLevel targetSeed))
        targetSuffix) := by
  let frame := archiveFrame 2
  let payload := archiveTowerStack [predecessor + 1, tailLevel + 1] frame
  let x := app (tower 3) payload
  let a := app (tower 3) x
  let seed := app (tower 3) a
  let branchSuffix :=
    [app (app (tower 1) a) seed,
     app (app (tower tailLevel) frame) a,
     app (app (tower predecessor) (archiveTowerStack [tailLevel + 1] frame)) a,
     app (app (tower 2) payload) a,
     app (app (tower 1) x) a,
     app (app (tower tailLevel) frame) x,
     app (app (tower predecessor) (archiveTowerStack [tailLevel + 1] frame)) x,
     app (app (tower 1) payload) x] ++ sourceSuffix
  let xRecord := app (app (tower 2) x) seed
  let payloadRecord := app (app (tower 2) payload) seed
  let nextArg := app (app (tower tailLevel) frame) seed
  let restSuffix :=
    [app (app (tower predecessor)
        (archiveTowerStack [tailLevel + 1] frame)) seed,
     payloadRecord, xRecord] ++ branchSuffix
  let middleSuffix := nextArg :: restSuffix
  let middlePayload := archiveTowerStack
    [3, 3, 3, predecessor + 1, tailLevel + 1] frame
  let middle := applyLOArguments (archiveActive 2 middlePayload)
    middleSuffix
  have h27 : LOStepsExact 27
      (applyLOArguments (archiveActive 2 payload) sourceSuffix) middle := by
    have h := positiveTwoLevel_threeLayer_active_reentry_lo_exact
      predecessor tailLevel sourceSuffix
    simpa [middle, middlePayload, frame, payload, x, a, seed, branchSuffix,
      xRecord, payloadRecord, nextArg, restSuffix, middleSuffix,
      archiveTowerStack, archiveFrame, tower, A, B] using h
  have hnot8 := archiveActive_towerStack_positive_no_counter_reentry_eight
    2 2 [3, 3, predecessor + 1, tailLevel + 1]
    counter frameLevel targetSeed middleSuffix targetSuffix
  intro hreach
  have hwhole : LOStepsExact (8 + 27)
      (applyLOArguments (archiveActive 2 payload) sourceSuffix)
      (applyLOArguments
        (archiveActive 2 (archivePayload counter frameLevel targetSeed))
        targetSuffix) := by
    norm_num at hreach ⊢
    simpa [frame, payload] using hreach
  have htail := loStepsExact_cancel_prefix h27 hwhole
  exact hnot8 (by
    simpa only [middle, middlePayload] using htail)

#print axioms positiveTwoLevel_thirtyFive_no_counter_reentry

/-- The positive two-level source cannot enter any active payload-counter
state at any exact length from 28 through 35. Cancel the unique first
27-step re-entry prefix, then use the already-proved one-through-eight-step
stack exclusions at the resulting five-level positive stack. This is a
finite exact-length window, not an all-length return obstruction. -/
theorem positiveTwoLevel_no_counter_reentry_twentyEight_to_thirtyFive
    (predecessor tailLevel counter frameLevel : Nat) (targetSeed : Tpl)
    (extra : Nat) (hextra : 1 ≤ extra) (hmax : extra ≤ 8)
    (sourceSuffix targetSuffix : List Tpl) :
    ¬ LOStepsExact (27 + extra)
      (applyLOArguments
        (archiveActive 2
          (archiveTowerStack [predecessor + 1, tailLevel + 1]
            (archiveFrame 2))) sourceSuffix)
      (applyLOArguments
        (archiveActive 2 (archivePayload counter frameLevel targetSeed))
        targetSuffix) := by
  let frame := archiveFrame 2
  let payload := archiveTowerStack [predecessor + 1, tailLevel + 1] frame
  let x := app (tower 3) payload
  let a := app (tower 3) x
  let seed := app (tower 3) a
  let branchSuffix :=
    [app (app (tower 1) a) seed,
     app (app (tower tailLevel) frame) a,
     app (app (tower predecessor) (archiveTowerStack [tailLevel + 1] frame)) a,
     app (app (tower 2) payload) a,
     app (app (tower 1) x) a,
     app (app (tower tailLevel) frame) x,
     app (app (tower predecessor) (archiveTowerStack [tailLevel + 1] frame)) x,
     app (app (tower 1) payload) x] ++ sourceSuffix
  let xRecord := app (app (tower 2) x) seed
  let payloadRecord := app (app (tower 2) payload) seed
  let nextArg := app (app (tower tailLevel) frame) seed
  let restSuffix :=
    [app (app (tower predecessor)
        (archiveTowerStack [tailLevel + 1] frame)) seed,
     payloadRecord, xRecord] ++ branchSuffix
  let middleSuffix := nextArg :: restSuffix
  let middlePayload := archiveTowerStack
    [3, 3, 3, predecessor + 1, tailLevel + 1] frame
  let middle := applyLOArguments (archiveActive 2 middlePayload)
    middleSuffix
  have h27 : LOStepsExact 27
      (applyLOArguments (archiveActive 2 payload) sourceSuffix) middle := by
    have h := positiveTwoLevel_threeLayer_active_reentry_lo_exact
      predecessor tailLevel sourceSuffix
    simpa [middle, middlePayload, frame, payload, x, a, seed, branchSuffix,
      xRecord, payloadRecord, nextArg, restSuffix, middleSuffix,
      archiveTowerStack, archiveFrame, tower, A, B] using h
  intro hreach
  have hwhole : LOStepsExact (extra + 27)
      (applyLOArguments (archiveActive 2 payload) sourceSuffix)
      (applyLOArguments
        (archiveActive 2 (archivePayload counter frameLevel targetSeed))
        targetSuffix) := by
    simpa [Nat.add_comm] using hreach
  have htail := loStepsExact_cancel_prefix h27 hwhole
  have hnot : ¬ LOStepsExact extra middle
      (applyLOArguments
        (archiveActive 2 (archivePayload counter frameLevel targetSeed))
        targetSuffix) := by
    have hcases : extra = 1 ∨ extra = 2 ∨ extra = 3 ∨ extra = 4 ∨
        extra = 5 ∨ extra = 6 ∨ extra = 7 ∨ extra = 8 := by omega
    rcases hcases with h | h | h | h | h | h | h | h
    · subst extra
      exact (archiveActive_towerStack_no_counter_reentry_one_two
        2 counter frameLevel [3, 3, 3, predecessor + 1, tailLevel + 1]
        (by simp) targetSeed middleSuffix targetSuffix).1
    · subst extra
      exact (archiveActive_towerStack_no_counter_reentry_one_two
        2 counter frameLevel [3, 3, 3, predecessor + 1, tailLevel + 1]
        (by simp) targetSeed middleSuffix targetSuffix).2
    · subst extra
      exact archiveActive_towerStack_no_counter_reentry_three
        2 counter frameLevel [3, 3, 3, predecessor + 1, tailLevel + 1]
        (by simp) targetSeed middleSuffix targetSuffix
    · subst extra
      exact archiveActive_towerStack_no_counter_reentry_four
        2 counter frameLevel [3, 3, 3, predecessor + 1, tailLevel + 1]
        (by simp) targetSeed middleSuffix targetSuffix
    · subst extra
      exact archiveActive_towerStack_no_counter_reentry_five
        2 counter frameLevel [3, 3, 3, predecessor + 1, tailLevel + 1]
        (by simp) targetSeed middleSuffix targetSuffix
    · subst extra
      exact archiveActive_towerStack_positive_no_counter_reentry_six
        2 2 counter frameLevel [3, 3, predecessor + 1, tailLevel + 1]
        targetSeed middleSuffix targetSuffix
    · subst extra
      exact archiveActive_towerStack_positive_no_counter_reentry_seven
        2 2 counter frameLevel [3, 3, predecessor + 1, tailLevel + 1]
        targetSeed middleSuffix targetSuffix
    · subst extra
      exact archiveActive_towerStack_positive_no_counter_reentry_eight
        2 2 [3, 3, predecessor + 1, tailLevel + 1]
        counter frameLevel targetSeed middleSuffix targetSuffix
  exact hnot htail

#print axioms positiveTwoLevel_no_counter_reentry_twentyEight_to_thirtyFive

/-- After any number of proved positive-stack growth rounds, the next one
through eight contractions still cannot enter the active payload-counter
grammar. Thus every iterated growth boundary has an exact eight-step
counter-return-free window, uniformly in both history lists. -/
theorem positiveTwoLevel_iterated_no_counter_reentry_after_growth
    (predecessor tailLevel rounds counter frameLevel : Nat)
    (targetSeed : Tpl) (extra : Nat)
    (hextra : 1 ≤ extra) (hmax : extra ≤ 8)
    (sourceSuffix targetSuffix : List Tpl) :
    ¬ LOStepsExact
      (rounds ^ 2 + 12 * rounds + 27 + extra)
      (applyLOArguments
        (archiveActive 2
          (archiveTowerStack [predecessor + 1, tailLevel + 1]
            (archiveFrame 2))) sourceSuffix)
      (applyLOArguments
        (archiveActive 2 (archivePayload counter frameLevel targetSeed))
        targetSuffix) := by
  let frame := archiveFrame 2
  let payload := archiveTowerStack [predecessor + 1, tailLevel + 1] frame
  let x := app (tower 3) payload
  let a := app (tower 3) x
  let seed := app (tower 3) a
  let branchSuffix :=
    [app (app (tower 1) a) seed,
     app (app (tower tailLevel) frame) a,
     app (app (tower predecessor) (archiveTowerStack [tailLevel + 1] frame)) a,
     app (app (tower 2) payload) a,
     app (app (tower 1) x) a,
     app (app (tower tailLevel) frame) x,
     app (app (tower predecessor) (archiveTowerStack [tailLevel + 1] frame)) x,
     app (app (tower 1) payload) x] ++ sourceSuffix
  let xRecord := app (app (tower 2) x) seed
  let payloadRecord := app (app (tower 2) payload) seed
  let nextArg := app (app (tower tailLevel) frame) seed
  let restSuffix :=
    [app (app (tower predecessor)
        (archiveTowerStack [tailLevel + 1] frame)) seed,
     payloadRecord, xRecord] ++ branchSuffix
  let baseMiddleSuffix := nextArg :: restSuffix
  let baseLevels := [3, 3, 3, predecessor + 1, tailLevel + 1]
  let levels := archiveTowerStackIterLevels 2 baseLevels rounds
  let middlePayload := archiveTowerStack levels frame
  let middleSuffix :=
    archiveTowerStackRunHistory 2 frame baseLevels rounds ++ baseMiddleSuffix
  let middle := applyLOArguments (archiveActive 2 middlePayload) middleSuffix
  have hprefix : LOStepsExact (rounds ^ 2 + 12 * rounds + 27)
      (applyLOArguments (archiveActive 2 payload) sourceSuffix) middle := by
    have h := positiveTwoLevel_iterated_active_reentry_lo_exact
      predecessor tailLevel rounds sourceSuffix
    simpa [middle, middlePayload, middleSuffix, baseMiddleSuffix, baseLevels,
      levels, frame, payload, x, a, seed, branchSuffix, xRecord,
      payloadRecord, nextArg, restSuffix, archiveTowerStack, archiveFrame,
      tower, A, B, applyLOArguments, List.append_assoc] using h
  intro hreach
  have hwhole : LOStepsExact
      (extra + (rounds ^ 2 + 12 * rounds + 27))
      (applyLOArguments (archiveActive 2 payload) sourceSuffix)
      (applyLOArguments
        (archiveActive 2 (archivePayload counter frameLevel targetSeed))
        targetSuffix) := by
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hreach
  have htail := loStepsExact_cancel_prefix hprefix hwhole
  have hlevels : ∃ tail, levels = 3 :: tail := by
    cases rounds with
    | zero => exact ⟨[3, 3, predecessor + 1, tailLevel + 1], by
        simp [levels, baseLevels, archiveTowerStackIterLevels]⟩
    | succ count => exact ⟨archiveTowerStackIterLevels 2 baseLevels count, by
        simp [levels, baseLevels, archiveTowerStackIterLevels]⟩
  have hnot : ¬ LOStepsExact extra middle
      (applyLOArguments
        (archiveActive 2 (archivePayload counter frameLevel targetSeed))
        targetSuffix) := by
    have hcases : extra = 1 ∨ extra = 2 ∨ extra = 3 ∨ extra = 4 ∨
        extra = 5 ∨ extra = 6 ∨ extra = 7 ∨ extra = 8 := by omega
    rcases hcases with h | h | h | h | h | h | h | h
    · subst extra
      have hne : levels ≠ [] := by
        rcases hlevels with ⟨tail, htl⟩
        rw [htl]
        simp
      have h := (archiveActive_towerStack_no_counter_reentry_one_two
        2 counter frameLevel levels hne targetSeed middleSuffix targetSuffix).1
      simpa [middle, middlePayload, frame, levels] using h
    · subst extra
      have hne : levels ≠ [] := by
        rcases hlevels with ⟨tail, htl⟩
        rw [htl]
        simp
      have h := (archiveActive_towerStack_no_counter_reentry_one_two
        2 counter frameLevel levels hne targetSeed middleSuffix targetSuffix).2
      simpa [middle, middlePayload, frame, levels] using h
    · subst extra
      have hne : levels ≠ [] := by
        rcases hlevels with ⟨tail, htl⟩
        rw [htl]
        simp
      have h := archiveActive_towerStack_no_counter_reentry_three
        2 counter frameLevel levels hne targetSeed middleSuffix targetSuffix
      simpa [middle, middlePayload, frame, levels] using h
    · subst extra
      have hne : levels ≠ [] := by
        rcases hlevels with ⟨tail, htl⟩
        rw [htl]
        simp
      have h := archiveActive_towerStack_no_counter_reentry_four
        2 counter frameLevel levels hne targetSeed middleSuffix targetSuffix
      simpa [middle, middlePayload, frame, levels] using h
    · subst extra
      have hne : levels ≠ [] := by
        rcases hlevels with ⟨tail, htl⟩
        rw [htl]
        simp
      have h := archiveActive_towerStack_no_counter_reentry_five
        2 counter frameLevel levels hne targetSeed middleSuffix targetSuffix
      simpa [middle, middlePayload, frame, levels] using h
    · subst extra
      rcases hlevels with ⟨tail, htailLevels⟩
      have h := archiveActive_towerStack_positive_no_counter_reentry_six
        2 2 counter frameLevel tail targetSeed middleSuffix targetSuffix
      simpa [middle, middlePayload, frame, levels, htailLevels] using h
    · subst extra
      rcases hlevels with ⟨tail, htailLevels⟩
      have h := archiveActive_towerStack_positive_no_counter_reentry_seven
        2 2 counter frameLevel tail targetSeed middleSuffix targetSuffix
      simpa [middle, middlePayload, frame, levels, htailLevels] using h
    · subst extra
      rcases hlevels with ⟨tail, htailLevels⟩
      have h := archiveActive_towerStack_positive_no_counter_reentry_eight
        2 2 tail counter frameLevel targetSeed middleSuffix targetSuffix
      simpa [middle, middlePayload, frame, levels, htailLevels] using h
  exact hnot htail

#print axioms positiveTwoLevel_iterated_no_counter_reentry_after_growth

/-- Every positive-stack growth boundary excludes the ninth contraction from
entering the active payload-counter grammar. After one or more rounds the
iterated endpoint has at least four outer level-three wrappers, so the
four-wrapper exposed-spine theorem applies. -/
theorem positiveTwoLevel_iterated_no_counter_reentry_nine_after_growth
    (predecessor tailLevel rounds counter frameLevel : Nat)
    (targetSeed : Tpl) (hrounds : 1 ≤ rounds)
    (sourceSuffix targetSuffix : List Tpl) :
    ¬ LOStepsExact
      (rounds ^ 2 + 12 * rounds + 36)
      (applyLOArguments
        (archiveActive 2
          (archiveTowerStack [predecessor + 1, tailLevel + 1]
            (archiveFrame 2))) sourceSuffix)
      (applyLOArguments
        (archiveActive 2 (archivePayload counter frameLevel targetSeed))
        targetSuffix) := by
  obtain ⟨count, hroundsEq⟩ : ∃ count, rounds = count + 1 := by
    refine ⟨rounds - 1, ?_⟩
    omega
  let frame := archiveFrame 2
  let payload := archiveTowerStack [predecessor + 1, tailLevel + 1] frame
  let x := app (tower 3) payload
  let a := app (tower 3) x
  let seed := app (tower 3) a
  let branchSuffix :=
    [app (app (tower 1) a) seed,
     app (app (tower tailLevel) frame) a,
     app (app (tower predecessor) (archiveTowerStack [tailLevel + 1] frame)) a,
     app (app (tower 2) payload) a,
     app (app (tower 1) x) a,
     app (app (tower tailLevel) frame) x,
     app (app (tower predecessor) (archiveTowerStack [tailLevel + 1] frame)) x,
     app (app (tower 1) payload) x] ++ sourceSuffix
  let xRecord := app (app (tower 2) x) seed
  let payloadRecord := app (app (tower 2) payload) seed
  let nextArg := app (app (tower tailLevel) frame) seed
  let restSuffix :=
    [app (app (tower predecessor)
        (archiveTowerStack [tailLevel + 1] frame)) seed,
     payloadRecord, xRecord] ++ branchSuffix
  let baseMiddleSuffix := nextArg :: restSuffix
  let baseLevels := [3, 3, 3, predecessor + 1, tailLevel + 1]
  let levels := archiveTowerStackIterLevels 2 baseLevels rounds
  let middlePayload := archiveTowerStack levels frame
  let middleSuffix :=
    archiveTowerStackRunHistory 2 frame baseLevels rounds ++ baseMiddleSuffix
  let middle := applyLOArguments (archiveActive 2 middlePayload) middleSuffix
  let target := applyLOArguments
    (archiveActive 2 (archivePayload counter frameLevel targetSeed)) targetSuffix
  have hprefix : LOStepsExact (rounds ^ 2 + 12 * rounds + 27)
      (applyLOArguments (archiveActive 2 payload) sourceSuffix) middle := by
    have h := positiveTwoLevel_iterated_active_reentry_lo_exact
      predecessor tailLevel rounds sourceSuffix
    simpa [middle, middlePayload, middleSuffix, baseMiddleSuffix, baseLevels,
      levels, frame, payload, x, a, seed, branchSuffix, xRecord,
      payloadRecord, nextArg, restSuffix, archiveTowerStack, archiveFrame,
      tower, A, B, applyLOArguments, List.append_assoc] using h
  intro hreach
  have hwhole : LOStepsExact
      (9 + (rounds ^ 2 + 12 * rounds + 27))
      (applyLOArguments (archiveActive 2 payload) sourceSuffix) target := by
    have hcost : rounds ^ 2 + 12 * rounds + 36 =
        9 + (rounds ^ 2 + 12 * rounds + 27) := by omega
    rw [hcost] at hreach
    simpa [payload, frame, target] using hreach
  have htail := loStepsExact_cancel_prefix hprefix hwhole
  have hnot : ¬ LOStepsExact 9 middle target := by
    let tail := archiveTowerStackIterLevels 2
      [predecessor + 1, tailLevel + 1] count
    have hbaseFn : ∀ n, archiveTowerStackIterLevels 2
        [3, 3, 3, predecessor + 1, tailLevel + 1] n =
        [3, 3, 3] ++ archiveTowerStackIterLevels 2
          [predecessor + 1, tailLevel + 1] n := by
      intro n
      induction n with
      | zero => simp [archiveTowerStackIterLevels]
      | succ n ih =>
          simp only [archiveTowerStackIterLevels]
          rw [ih]
          simp [List.cons_append]
    have hbase := hbaseFn count
    have hlevels : levels = [3, 3, 3, 3] ++ tail := by
      simp only [levels]
      rw [hroundsEq, archiveTowerStackIterLevels]
      rw [hbase]
      rfl
    have h := archiveActive_towerStack_fourLevelThree_no_counter_reentry_nine
      2 counter frameLevel tail targetSeed middleSuffix targetSuffix
    simpa [middle, middlePayload, levels, frame, target, tail,
      archiveTowerStack, archiveFrame, archivePayload, archiveActive,
      applyLOArguments, hlevels] using h
  exact hnot htail

#print axioms positiveTwoLevel_iterated_no_counter_reentry_nine_after_growth

/-- Every positive-stack growth boundary also excludes the tenth contraction
from entering the active payload-counter grammar. The fourth exposed slot
separates the one aligned tail shape `2 :: rest` by spine arity. -/
theorem positiveTwoLevel_iterated_no_counter_reentry_ten_after_growth
    (predecessor tailLevel rounds counter frameLevel : Nat)
    (targetSeed : Tpl) (hrounds : 1 ≤ rounds)
    (sourceSuffix targetSuffix : List Tpl) :
    ¬ LOStepsExact
      (rounds ^ 2 + 12 * rounds + 37)
      (applyLOArguments
        (archiveActive 2
          (archiveTowerStack [predecessor + 1, tailLevel + 1]
            (archiveFrame 2))) sourceSuffix)
      (applyLOArguments
        (archiveActive 2 (archivePayload counter frameLevel targetSeed))
        targetSuffix) := by
  obtain ⟨count, hroundsEq⟩ : ∃ count, rounds = count + 1 := by
    refine ⟨rounds - 1, ?_⟩
    omega
  let frame := archiveFrame 2
  let payload := archiveTowerStack [predecessor + 1, tailLevel + 1] frame
  let x := app (tower 3) payload
  let a := app (tower 3) x
  let seed := app (tower 3) a
  let branchSuffix :=
    [app (app (tower 1) a) seed,
     app (app (tower tailLevel) frame) a,
     app (app (tower predecessor) (archiveTowerStack [tailLevel + 1] frame)) a,
     app (app (tower 2) payload) a,
     app (app (tower 1) x) a,
     app (app (tower tailLevel) frame) x,
     app (app (tower predecessor) (archiveTowerStack [tailLevel + 1] frame)) x,
     app (app (tower 1) payload) x] ++ sourceSuffix
  let xRecord := app (app (tower 2) x) seed
  let payloadRecord := app (app (tower 2) payload) seed
  let nextArg := app (app (tower tailLevel) frame) seed
  let restSuffix :=
    [app (app (tower predecessor)
        (archiveTowerStack [tailLevel + 1] frame)) seed,
     payloadRecord, xRecord] ++ branchSuffix
  let baseMiddleSuffix := nextArg :: restSuffix
  let baseLevels := [3, 3, 3, predecessor + 1, tailLevel + 1]
  let levels := archiveTowerStackIterLevels 2 baseLevels rounds
  let middlePayload := archiveTowerStack levels frame
  let middleSuffix :=
    archiveTowerStackRunHistory 2 frame baseLevels rounds ++ baseMiddleSuffix
  let middle := applyLOArguments (archiveActive 2 middlePayload) middleSuffix
  let target := applyLOArguments
    (archiveActive 2 (archivePayload counter frameLevel targetSeed)) targetSuffix
  have hprefix : LOStepsExact (rounds ^ 2 + 12 * rounds + 27)
      (applyLOArguments (archiveActive 2 payload) sourceSuffix) middle := by
    have h := positiveTwoLevel_iterated_active_reentry_lo_exact
      predecessor tailLevel rounds sourceSuffix
    simpa [middle, middlePayload, middleSuffix, baseMiddleSuffix, baseLevels,
      levels, frame, payload, x, a, seed, branchSuffix, xRecord,
      payloadRecord, nextArg, restSuffix, archiveTowerStack, archiveFrame,
      tower, A, B, applyLOArguments, List.append_assoc] using h
  intro hreach
  have hwhole : LOStepsExact
      (10 + (rounds ^ 2 + 12 * rounds + 27))
      (applyLOArguments (archiveActive 2 payload) sourceSuffix) target := by
    have hcost : rounds ^ 2 + 12 * rounds + 37 =
        10 + (rounds ^ 2 + 12 * rounds + 27) := by omega
    rw [hcost] at hreach
    simpa [payload, frame, target] using hreach
  have htail := loStepsExact_cancel_prefix hprefix hwhole
  have hnot : ¬ LOStepsExact 10 middle target := by
    let tail := archiveTowerStackIterLevels 2
      [predecessor + 1, tailLevel + 1] count
    have hbaseFn : ∀ n, archiveTowerStackIterLevels 2
        [3, 3, 3, predecessor + 1, tailLevel + 1] n =
        [3, 3, 3] ++ archiveTowerStackIterLevels 2
          [predecessor + 1, tailLevel + 1] n := by
      intro n
      induction n with
      | zero => simp [archiveTowerStackIterLevels]
      | succ n ih =>
          simp only [archiveTowerStackIterLevels]
          rw [ih]
          simp [List.cons_append]
    have hbase := hbaseFn count
    have hlevels : levels = [3, 3, 3, 3] ++ tail := by
      simp only [levels]
      rw [hroundsEq, archiveTowerStackIterLevels]
      rw [hbase]
      rfl
    have h := archiveActive_towerStack_fourLevelThree_no_counter_reentry_ten
      2 counter frameLevel tail targetSeed middleSuffix targetSuffix
    simpa [middle, middlePayload, levels, frame, target, tail,
      archiveTowerStack, archiveFrame, archivePayload, archiveActive,
      applyLOArguments, hlevels] using h
  exact hnot htail

#print axioms positiveTwoLevel_iterated_no_counter_reentry_ten_after_growth

/-- At every positive growth round, the eleventh residual still cannot enter
the active payload-counter grammar. The tail below four exposed level-three
wrappers is nonempty and has a positive head, so the generalized local
eleventh-step theorem applies. -/
theorem positiveTwoLevel_iterated_no_counter_reentry_eleven_after_growth
    (predecessor tailLevel rounds counter frameLevel : Nat)
    (targetSeed : Tpl) (hrounds : 1 ≤ rounds)
    (sourceSuffix targetSuffix : List Tpl) :
    ¬ LOStepsExact
      (rounds ^ 2 + 12 * rounds + 38)
      (applyLOArguments
        (archiveActive 2
          (archiveTowerStack [predecessor + 1, tailLevel + 1]
            (archiveFrame 2))) sourceSuffix)
      (applyLOArguments
        (archiveActive 2 (archivePayload counter frameLevel targetSeed))
        targetSuffix) := by
  obtain ⟨count, hroundsEq⟩ : ∃ count, rounds = count + 1 := by
    refine ⟨rounds - 1, ?_⟩
    omega
  let frame := archiveFrame 2
  let payload := archiveTowerStack [predecessor + 1, tailLevel + 1] frame
  let x := app (tower 3) payload
  let a := app (tower 3) x
  let seed := app (tower 3) a
  let branchSuffix :=
    [app (app (tower 1) a) seed,
     app (app (tower tailLevel) frame) a,
     app (app (tower predecessor) (archiveTowerStack [tailLevel + 1] frame)) a,
     app (app (tower 2) payload) a,
     app (app (tower 1) x) a,
     app (app (tower tailLevel) frame) x,
     app (app (tower predecessor) (archiveTowerStack [tailLevel + 1] frame)) x,
     app (app (tower 1) payload) x] ++ sourceSuffix
  let xRecord := app (app (tower 2) x) seed
  let payloadRecord := app (app (tower 2) payload) seed
  let nextArg := app (app (tower tailLevel) frame) seed
  let restSuffix :=
    [app (app (tower predecessor)
        (archiveTowerStack [tailLevel + 1] frame)) seed,
     payloadRecord, xRecord] ++ branchSuffix
  let baseMiddleSuffix := nextArg :: restSuffix
  let baseLevels := [3, 3, 3, predecessor + 1, tailLevel + 1]
  let levels := archiveTowerStackIterLevels 2 baseLevels rounds
  let middlePayload := archiveTowerStack levels frame
  let middleSuffix :=
    archiveTowerStackRunHistory 2 frame baseLevels rounds ++ baseMiddleSuffix
  let middle := applyLOArguments (archiveActive 2 middlePayload) middleSuffix
  let target := applyLOArguments
    (archiveActive 2 (archivePayload counter frameLevel targetSeed)) targetSuffix
  have hprefix : LOStepsExact (rounds ^ 2 + 12 * rounds + 27)
      (applyLOArguments (archiveActive 2 payload) sourceSuffix) middle := by
    have h := positiveTwoLevel_iterated_active_reentry_lo_exact
      predecessor tailLevel rounds sourceSuffix
    simpa [middle, middlePayload, middleSuffix, baseMiddleSuffix, baseLevels,
      levels, frame, payload, x, a, seed, branchSuffix, xRecord,
      payloadRecord, nextArg, restSuffix, archiveTowerStack, archiveFrame,
      tower, A, B, applyLOArguments, List.append_assoc] using h
  intro hreach
  have hwhole : LOStepsExact
      (11 + (rounds ^ 2 + 12 * rounds + 27))
      (applyLOArguments (archiveActive 2 payload) sourceSuffix) target := by
    have hcost : rounds ^ 2 + 12 * rounds + 38 =
        11 + (rounds ^ 2 + 12 * rounds + 27) := by omega
    rw [hcost] at hreach
    simpa [payload, frame, target] using hreach
  have htail := loStepsExact_cancel_prefix hprefix hwhole
  have hnot : ¬ LOStepsExact 11 middle target := by
    let tail := archiveTowerStackIterLevels 2
      [predecessor + 1, tailLevel + 1] count
    have hbaseFn : ∀ n, archiveTowerStackIterLevels 2
        [3, 3, 3, predecessor + 1, tailLevel + 1] n =
        [3, 3, 3] ++ archiveTowerStackIterLevels 2
          [predecessor + 1, tailLevel + 1] n := by
      intro n
      induction n with
      | zero => simp [archiveTowerStackIterLevels]
      | succ n ih =>
          simp only [archiveTowerStackIterLevels]
          rw [ih]
          simp [List.cons_append]
    have hbase := hbaseFn count
    have hlevels : levels = [3, 3, 3, 3] ++ tail := by
      simp only [levels]
      rw [hroundsEq, archiveTowerStackIterLevels]
      rw [hbase]
      rfl
    cases count with
    | zero =>
        have hlevels' : levels =
            [3, 3, 3, 3] ++ ((predecessor + 1) :: [tailLevel + 1]) := by
          rw [hlevels]
          simp [tail, archiveTowerStackIterLevels]
        have h :=
          archiveActive_towerStack_fourLevelThree_positiveTail_no_counter_reentry_eleven
            2 counter frameLevel predecessor [tailLevel + 1]
            targetSeed middleSuffix targetSuffix
        simpa [middle, middlePayload, frame, target, hlevels', archiveFrame,
          archivePayload, archiveActive, applyLOArguments] using h
    | succ count =>
        let rest := archiveTowerStackIterLevels 2
          [predecessor + 1, tailLevel + 1] count
        have hlevels' : levels = [3, 3, 3, 3] ++ (3 :: rest) := by
          rw [hlevels]
          simp [tail, rest, archiveTowerStackIterLevels]
        have h :=
          archiveActive_towerStack_fourLevelThree_positiveTail_no_counter_reentry_eleven
            2 counter frameLevel 2 rest targetSeed middleSuffix targetSuffix
        simpa [middle, middlePayload, frame, target, hlevels', archiveFrame,
          archivePayload, archiveActive, applyLOArguments] using h
  exact hnot htail

#print axioms positiveTwoLevel_iterated_no_counter_reentry_eleven_after_growth

/-- At every positive growth round, offset twelve is also excluded. The
local endpoint split handles empty, zero-headed, and positive-headed stacks
below the four leading level-three wrappers. -/
theorem positiveTwoLevel_iterated_no_counter_reentry_twelve_after_growth
    (predecessor tailLevel rounds counter frameLevel : Nat)
    (targetSeed : Tpl) (hrounds : 1 ≤ rounds)
    (sourceSuffix targetSuffix : List Tpl) :
    ¬ LOStepsExact
      (rounds ^ 2 + 12 * rounds + 39)
      (applyLOArguments
        (archiveActive 2
          (archiveTowerStack [predecessor + 1, tailLevel + 1]
            (archiveFrame 2))) sourceSuffix)
      (applyLOArguments
        (archiveActive 2 (archivePayload counter frameLevel targetSeed))
        targetSuffix) := by
  obtain ⟨count, hroundsEq⟩ : ∃ count, rounds = count + 1 := by
    refine ⟨rounds - 1, ?_⟩
    omega
  let frame := archiveFrame 2
  let payload := archiveTowerStack [predecessor + 1, tailLevel + 1] frame
  let x := app (tower 3) payload
  let a := app (tower 3) x
  let seed := app (tower 3) a
  let branchSuffix :=
    [app (app (tower 1) a) seed,
     app (app (tower tailLevel) frame) a,
     app (app (tower predecessor) (archiveTowerStack [tailLevel + 1] frame)) a,
     app (app (tower 2) payload) a,
     app (app (tower 1) x) a,
     app (app (tower tailLevel) frame) x,
     app (app (tower predecessor) (archiveTowerStack [tailLevel + 1] frame)) x,
     app (app (tower 1) payload) x] ++ sourceSuffix
  let xRecord := app (app (tower 2) x) seed
  let payloadRecord := app (app (tower 2) payload) seed
  let nextArg := app (app (tower tailLevel) frame) seed
  let restSuffix :=
    [app (app (tower predecessor)
        (archiveTowerStack [tailLevel + 1] frame)) seed,
     payloadRecord, xRecord] ++ branchSuffix
  let baseMiddleSuffix := nextArg :: restSuffix
  let baseLevels := [3, 3, 3, predecessor + 1, tailLevel + 1]
  let levels := archiveTowerStackIterLevels 2 baseLevels rounds
  let middlePayload := archiveTowerStack levels frame
  let middleSuffix :=
    archiveTowerStackRunHistory 2 frame baseLevels rounds ++ baseMiddleSuffix
  let middle := applyLOArguments (archiveActive 2 middlePayload) middleSuffix
  let target := applyLOArguments
    (archiveActive 2 (archivePayload counter frameLevel targetSeed)) targetSuffix
  have hprefix : LOStepsExact (rounds ^ 2 + 12 * rounds + 27)
      (applyLOArguments (archiveActive 2 payload) sourceSuffix) middle := by
    have h := positiveTwoLevel_iterated_active_reentry_lo_exact
      predecessor tailLevel rounds sourceSuffix
    simpa [middle, middlePayload, middleSuffix, baseMiddleSuffix, baseLevels,
      levels, frame, payload, x, a, seed, branchSuffix, xRecord,
      payloadRecord, nextArg, restSuffix, archiveTowerStack, archiveFrame,
      tower, A, B, applyLOArguments, List.append_assoc] using h
  intro hreach
  have hwhole : LOStepsExact
      (12 + (rounds ^ 2 + 12 * rounds + 27))
      (applyLOArguments (archiveActive 2 payload) sourceSuffix) target := by
    have hcost : rounds ^ 2 + 12 * rounds + 39 =
        12 + (rounds ^ 2 + 12 * rounds + 27) := by omega
    rw [hcost] at hreach
    simpa [payload, frame, target] using hreach
  have htail := loStepsExact_cancel_prefix hprefix hwhole
  have hnot : ¬ LOStepsExact 12 middle target := by
    let tail := archiveTowerStackIterLevels 2
      [predecessor + 1, tailLevel + 1] count
    have hbaseFn : ∀ n, archiveTowerStackIterLevels 2
        [3, 3, 3, predecessor + 1, tailLevel + 1] n =
        [3, 3, 3] ++ archiveTowerStackIterLevels 2
          [predecessor + 1, tailLevel + 1] n := by
      intro n
      induction n with
      | zero => simp [archiveTowerStackIterLevels]
      | succ n ih =>
          simp only [archiveTowerStackIterLevels]
          rw [ih]
          simp [List.cons_append]
    have hbase := hbaseFn count
    have hlevels : levels = [3, 3, 3, 3] ++ tail := by
      simp only [levels]
      rw [hroundsEq, archiveTowerStackIterLevels]
      rw [hbase]
      rfl
    cases count with
    | zero =>
        have hlevels' : levels =
            [3, 3, 3, 3] ++ ((predecessor + 1) :: [tailLevel + 1]) := by
          rw [hlevels]
          simp [tail, archiveTowerStackIterLevels]
        have h :=
          archiveActive_towerStack_fourLevelThree_positiveTail_no_counter_reentry_twelve
            2 counter frameLevel predecessor [tailLevel + 1]
            targetSeed middleSuffix targetSuffix
        simpa [middle, middlePayload, frame, target, hlevels', archiveFrame,
          archivePayload, archiveActive, applyLOArguments] using h
    | succ count =>
        let rest := archiveTowerStackIterLevels 2
          [predecessor + 1, tailLevel + 1] count
        have hlevels' : levels = [3, 3, 3, 3] ++ (3 :: rest) := by
          rw [hlevels]
          simp [tail, rest, archiveTowerStackIterLevels]
        have h :=
          archiveActive_towerStack_fourLevelThree_positiveTail_no_counter_reentry_twelve
            2 counter frameLevel 2 rest targetSeed middleSuffix targetSuffix
        simpa [middle, middlePayload, frame, target, hlevels', archiveFrame,
          archivePayload, archiveActive, applyLOArguments] using h
  exact hnot htail

#print axioms positiveTwoLevel_iterated_no_counter_reentry_twelve_after_growth

/-- At every positive growth round, offset thirteen after the exact growth
prefix is also excluded. The final stack split follows the next forced
leftmost-outermost contraction and retains all accumulated history. -/
theorem positiveTwoLevel_iterated_no_counter_reentry_thirteen_after_growth
    (predecessor tailLevel rounds counter frameLevel : Nat)
    (targetSeed : Tpl) (hrounds : 1 ≤ rounds)
    (sourceSuffix targetSuffix : List Tpl) :
    ¬ LOStepsExact
      (rounds ^ 2 + 12 * rounds + 40)
      (applyLOArguments
        (archiveActive 2
          (archiveTowerStack [predecessor + 1, tailLevel + 1]
            (archiveFrame 2))) sourceSuffix)
      (applyLOArguments
        (archiveActive 2 (archivePayload counter frameLevel targetSeed))
        targetSuffix) := by
  obtain ⟨count, hroundsEq⟩ : ∃ count, rounds = count + 1 := by
    refine ⟨rounds - 1, ?_⟩
    omega
  let frame := archiveFrame 2
  let payload := archiveTowerStack [predecessor + 1, tailLevel + 1] frame
  let x := app (tower 3) payload
  let a := app (tower 3) x
  let seed := app (tower 3) a
  let branchSuffix :=
    [app (app (tower 1) a) seed,
     app (app (tower tailLevel) frame) a,
     app (app (tower predecessor) (archiveTowerStack [tailLevel + 1] frame)) a,
     app (app (tower 2) payload) a,
     app (app (tower 1) x) a,
     app (app (tower tailLevel) frame) x,
     app (app (tower predecessor) (archiveTowerStack [tailLevel + 1] frame)) x,
     app (app (tower 1) payload) x] ++ sourceSuffix
  let xRecord := app (app (tower 2) x) seed
  let payloadRecord := app (app (tower 2) payload) seed
  let nextArg := app (app (tower tailLevel) frame) seed
  let restSuffix :=
    [app (app (tower predecessor)
        (archiveTowerStack [tailLevel + 1] frame)) seed,
     payloadRecord, xRecord] ++ branchSuffix
  let baseMiddleSuffix := nextArg :: restSuffix
  let baseLevels := [3, 3, 3, predecessor + 1, tailLevel + 1]
  let levels := archiveTowerStackIterLevels 2 baseLevels rounds
  let middlePayload := archiveTowerStack levels frame
  let middleSuffix :=
    archiveTowerStackRunHistory 2 frame baseLevels rounds ++ baseMiddleSuffix
  let middle := applyLOArguments (archiveActive 2 middlePayload) middleSuffix
  let target := applyLOArguments
    (archiveActive 2 (archivePayload counter frameLevel targetSeed)) targetSuffix
  have hprefix : LOStepsExact (rounds ^ 2 + 12 * rounds + 27)
      (applyLOArguments (archiveActive 2 payload) sourceSuffix) middle := by
    have h := positiveTwoLevel_iterated_active_reentry_lo_exact
      predecessor tailLevel rounds sourceSuffix
    simpa [middle, middlePayload, middleSuffix, baseMiddleSuffix, baseLevels,
      levels, frame, payload, x, a, seed, branchSuffix, xRecord,
      payloadRecord, nextArg, restSuffix, archiveTowerStack, archiveFrame,
      tower, A, B, applyLOArguments, List.append_assoc] using h
  intro hreach
  have hwhole : LOStepsExact
      (13 + (rounds ^ 2 + 12 * rounds + 27))
      (applyLOArguments (archiveActive 2 payload) sourceSuffix) target := by
    have hcost : rounds ^ 2 + 12 * rounds + 40 =
        13 + (rounds ^ 2 + 12 * rounds + 27) := by omega
    rw [hcost] at hreach
    simpa [payload, frame, target] using hreach
  have htail := loStepsExact_cancel_prefix hprefix hwhole
  have hnot : ¬ LOStepsExact 13 middle target := by
    let tail := archiveTowerStackIterLevels 2
      [predecessor + 1, tailLevel + 1] count
    have hbaseFn : ∀ n, archiveTowerStackIterLevels 2
        [3, 3, 3, predecessor + 1, tailLevel + 1] n =
        [3, 3, 3] ++ archiveTowerStackIterLevels 2
          [predecessor + 1, tailLevel + 1] n := by
      intro n
      induction n with
      | zero => simp [archiveTowerStackIterLevels]
      | succ n ih =>
          simp only [archiveTowerStackIterLevels]
          rw [ih]
          simp [List.cons_append]
    have hbase := hbaseFn count
    have hlevels : levels = [3, 3, 3, 3] ++ tail := by
      simp only [levels]
      rw [hroundsEq, archiveTowerStackIterLevels]
      rw [hbase]
      rfl
    cases count with
    | zero =>
        have hlevels' : levels =
            [3, 3, 3, 3] ++ ((predecessor + 1) :: [tailLevel + 1]) := by
          rw [hlevels]
          simp [tail, archiveTowerStackIterLevels]
        have h :=
          archiveActive_towerStack_fourLevelThree_positiveTail_no_counter_reentry_thirteen
            2 counter frameLevel predecessor [tailLevel + 1]
            targetSeed middleSuffix targetSuffix
        simpa [middle, middlePayload, frame, target, hlevels', archiveFrame,
          archivePayload, archiveActive, applyLOArguments] using h
    | succ count =>
        let rest := archiveTowerStackIterLevels 2
          [predecessor + 1, tailLevel + 1] count
        have hlevels' : levels = [3, 3, 3, 3] ++ (3 :: rest) := by
          rw [hlevels]
          simp [tail, rest, archiveTowerStackIterLevels]
        have h :=
          archiveActive_towerStack_fourLevelThree_positiveTail_no_counter_reentry_thirteen
            2 counter frameLevel 2 rest targetSeed middleSuffix targetSuffix
        simpa [middle, middlePayload, frame, target, hlevels', archiveFrame,
          archivePayload, archiveActive, applyLOArguments] using h
  exact hnot htail

#print axioms positiveTwoLevel_iterated_no_counter_reentry_thirteen_after_growth

/-- Every positive growth round also excludes the fourteenth exact offset.
The residual endpoint split covers the archived frame, zero wrapper, and
positive wrapper cases together with their complete remaining stack tails. -/
theorem positiveTwoLevel_iterated_no_counter_reentry_fourteen_after_growth
    (predecessor tailLevel rounds counter frameLevel : Nat)
    (targetSeed : Tpl) (hrounds : 1 ≤ rounds)
    (sourceSuffix targetSuffix : List Tpl) :
    ¬ LOStepsExact
      (rounds ^ 2 + 12 * rounds + 41)
      (applyLOArguments
        (archiveActive 2
          (archiveTowerStack [predecessor + 1, tailLevel + 1]
            (archiveFrame 2))) sourceSuffix)
      (applyLOArguments
        (archiveActive 2 (archivePayload counter frameLevel targetSeed))
        targetSuffix) := by
  obtain ⟨count, hroundsEq⟩ : ∃ count, rounds = count + 1 := by
    refine ⟨rounds - 1, ?_⟩
    omega
  let frame := archiveFrame 2
  let payload := archiveTowerStack [predecessor + 1, tailLevel + 1] frame
  let x := app (tower 3) payload
  let a := app (tower 3) x
  let seed := app (tower 3) a
  let branchSuffix :=
    [app (app (tower 1) a) seed,
     app (app (tower tailLevel) frame) a,
     app (app (tower predecessor) (archiveTowerStack [tailLevel + 1] frame)) a,
     app (app (tower 2) payload) a,
     app (app (tower 1) x) a,
     app (app (tower tailLevel) frame) x,
     app (app (tower predecessor) (archiveTowerStack [tailLevel + 1] frame)) x,
     app (app (tower 1) payload) x] ++ sourceSuffix
  let xRecord := app (app (tower 2) x) seed
  let payloadRecord := app (app (tower 2) payload) seed
  let nextArg := app (app (tower tailLevel) frame) seed
  let restSuffix :=
    [app (app (tower predecessor)
        (archiveTowerStack [tailLevel + 1] frame)) seed,
     payloadRecord, xRecord] ++ branchSuffix
  let baseMiddleSuffix := nextArg :: restSuffix
  let baseLevels := [3, 3, 3, predecessor + 1, tailLevel + 1]
  let levels := archiveTowerStackIterLevels 2 baseLevels rounds
  let middlePayload := archiveTowerStack levels frame
  let middleSuffix :=
    archiveTowerStackRunHistory 2 frame baseLevels rounds ++ baseMiddleSuffix
  let middle := applyLOArguments (archiveActive 2 middlePayload) middleSuffix
  let target := applyLOArguments
    (archiveActive 2 (archivePayload counter frameLevel targetSeed)) targetSuffix
  have hprefix : LOStepsExact (rounds ^ 2 + 12 * rounds + 27)
      (applyLOArguments (archiveActive 2 payload) sourceSuffix) middle := by
    have h := positiveTwoLevel_iterated_active_reentry_lo_exact
      predecessor tailLevel rounds sourceSuffix
    simpa [middle, middlePayload, middleSuffix, baseMiddleSuffix, baseLevels,
      levels, frame, payload, x, a, seed, branchSuffix, xRecord,
      payloadRecord, nextArg, restSuffix, archiveTowerStack, archiveFrame,
      tower, A, B, applyLOArguments, List.append_assoc] using h
  intro hreach
  have hwhole : LOStepsExact
      (14 + (rounds ^ 2 + 12 * rounds + 27))
      (applyLOArguments (archiveActive 2 payload) sourceSuffix) target := by
    have hcost : rounds ^ 2 + 12 * rounds + 41 =
        14 + (rounds ^ 2 + 12 * rounds + 27) := by omega
    rw [hcost] at hreach
    simpa [payload, frame, target] using hreach
  have htail := loStepsExact_cancel_prefix hprefix hwhole
  have hnot : ¬ LOStepsExact 14 middle target := by
    let tail := archiveTowerStackIterLevels 2
      [predecessor + 1, tailLevel + 1] count
    have hbaseFn : ∀ n, archiveTowerStackIterLevels 2
        [3, 3, 3, predecessor + 1, tailLevel + 1] n =
        [3, 3, 3] ++ archiveTowerStackIterLevels 2
          [predecessor + 1, tailLevel + 1] n := by
      intro n
      induction n with
      | zero => simp [archiveTowerStackIterLevels]
      | succ n ih =>
          simp only [archiveTowerStackIterLevels]
          rw [ih]
          simp [List.cons_append]
    have hbase := hbaseFn count
    have hlevels : levels = [3, 3, 3, 3] ++ tail := by
      simp only [levels]
      rw [hroundsEq, archiveTowerStackIterLevels]
      rw [hbase]
      rfl
    cases count with
    | zero =>
        have hlevels' : levels =
            [3, 3, 3, 3] ++ ((predecessor + 1) :: [tailLevel + 1]) := by
          rw [hlevels]
          simp [tail, archiveTowerStackIterLevels]
        have h :=
          archiveActive_towerStack_fourLevelThree_positiveTail_no_counter_reentry_fourteen
            2 counter frameLevel predecessor [tailLevel + 1]
            targetSeed middleSuffix targetSuffix
        simpa [middle, middlePayload, frame, target, hlevels', archiveFrame,
          archivePayload, archiveActive, applyLOArguments] using h
    | succ count =>
        let rest := archiveTowerStackIterLevels 2
          [predecessor + 1, tailLevel + 1] count
        have hlevels' : levels = [3, 3, 3, 3] ++ (3 :: rest) := by
          rw [hlevels]
          simp [tail, rest, archiveTowerStackIterLevels]
        have h :=
          archiveActive_towerStack_fourLevelThree_positiveTail_no_counter_reentry_fourteen
            2 counter frameLevel 2 rest targetSeed middleSuffix targetSuffix
        simpa [middle, middlePayload, frame, target, hlevels', archiveFrame,
          archivePayload, archiveActive, applyLOArguments] using h
  exact hnot htail

#print axioms positiveTwoLevel_iterated_no_counter_reentry_fourteen_after_growth

/-- After any positive stack-growth round, exact offset fifteen is also
excluded from the active payload-counter grammar. The first round uses the
three-level residual; later rounds use the four-level positive-tail result. -/
theorem positiveTwoLevel_iterated_no_counter_reentry_fifteen_after_growth
    (predecessor tailLevel rounds counter frameLevel : Nat)
    (targetSeed : Tpl) (hrounds : 1 ≤ rounds)
    (sourceSuffix targetSuffix : List Tpl) :
    ¬ LOStepsExact
      (rounds ^ 2 + 12 * rounds + 42)
      (applyLOArguments
        (archiveActive 2
          (archiveTowerStack [predecessor + 1, tailLevel + 1]
            (archiveFrame 2))) sourceSuffix)
      (applyLOArguments
        (archiveActive 2 (archivePayload counter frameLevel targetSeed))
        targetSuffix) := by
  obtain ⟨count, hroundsEq⟩ : ∃ count, rounds = count + 1 := by
    refine ⟨rounds - 1, ?_⟩
    omega
  let frame := archiveFrame 2
  let payload := archiveTowerStack [predecessor + 1, tailLevel + 1] frame
  let x := app (tower 3) payload
  let a := app (tower 3) x
  let seed := app (tower 3) a
  let branchSuffix :=
    [app (app (tower 1) a) seed,
     app (app (tower tailLevel) frame) a,
     app (app (tower predecessor) (archiveTowerStack [tailLevel + 1] frame)) a,
     app (app (tower 2) payload) a,
     app (app (tower 1) x) a,
     app (app (tower tailLevel) frame) x,
     app (app (tower predecessor) (archiveTowerStack [tailLevel + 1] frame)) x,
     app (app (tower 1) payload) x] ++ sourceSuffix
  let xRecord := app (app (tower 2) x) seed
  let payloadRecord := app (app (tower 2) payload) seed
  let nextArg := app (app (tower tailLevel) frame) seed
  let restSuffix :=
    [app (app (tower predecessor)
        (archiveTowerStack [tailLevel + 1] frame)) seed,
     payloadRecord, xRecord] ++ branchSuffix
  let baseMiddleSuffix := nextArg :: restSuffix
  let baseLevels := [3, 3, 3, predecessor + 1, tailLevel + 1]
  let levels := archiveTowerStackIterLevels 2 baseLevels rounds
  let middlePayload := archiveTowerStack levels frame
  let middleSuffix :=
    archiveTowerStackRunHistory 2 frame baseLevels rounds ++ baseMiddleSuffix
  let middle := applyLOArguments (archiveActive 2 middlePayload) middleSuffix
  let target := applyLOArguments
    (archiveActive 2 (archivePayload counter frameLevel targetSeed)) targetSuffix
  have hprefix : LOStepsExact (rounds ^ 2 + 12 * rounds + 27)
      (applyLOArguments (archiveActive 2 payload) sourceSuffix) middle := by
    have h := positiveTwoLevel_iterated_active_reentry_lo_exact
      predecessor tailLevel rounds sourceSuffix
    simpa [middle, middlePayload, middleSuffix, baseMiddleSuffix, baseLevels,
      levels, frame, payload, x, a, seed, branchSuffix, xRecord,
      payloadRecord, nextArg, restSuffix, archiveTowerStack, archiveFrame,
      tower, A, B, applyLOArguments, List.append_assoc] using h
  intro hreach
  have hwhole : LOStepsExact
      (15 + (rounds ^ 2 + 12 * rounds + 27))
      (applyLOArguments (archiveActive 2 payload) sourceSuffix) target := by
    have hcost : rounds ^ 2 + 12 * rounds + 42 =
        15 + (rounds ^ 2 + 12 * rounds + 27) := by omega
    rw [hcost] at hreach
    simpa [payload, frame, target] using hreach
  have htail := loStepsExact_cancel_prefix hprefix hwhole
  have hnot : ¬ LOStepsExact 15 middle target := by
    let tail := archiveTowerStackIterLevels 2
      [predecessor + 1, tailLevel + 1] count
    have hbaseFn : ∀ n, archiveTowerStackIterLevels 2
        [3, 3, 3, predecessor + 1, tailLevel + 1] n =
        [3, 3, 3] ++ archiveTowerStackIterLevels 2
          [predecessor + 1, tailLevel + 1] n := by
      intro n
      induction n with
      | zero => simp [archiveTowerStackIterLevels]
      | succ n ih =>
          simp only [archiveTowerStackIterLevels]
          rw [ih]
          simp [List.cons_append]
    have hbase := hbaseFn count
    have hlevels : levels = [3, 3, 3, 3] ++ tail := by
      simp only [levels]
      rw [hroundsEq, archiveTowerStackIterLevels]
      rw [hbase]
      rfl
    cases count with
    | zero =>
        have hlevels' : levels =
            [3, 3, 3, 3] ++ ((predecessor + 1) :: [tailLevel + 1]) := by
          rw [hlevels]
          simp [tail, archiveTowerStackIterLevels]
        have h :=
          archiveActive_towerStack_fourLevelThree_positiveTail_no_counter_reentry_fifteen
            2 counter frameLevel predecessor tailLevel [] targetSeed
            middleSuffix targetSuffix
        simpa [middle, middlePayload, frame, target, hlevels', archiveFrame,
          archivePayload, archiveActive, applyLOArguments] using h
    | succ count =>
        let rest := archiveTowerStackIterLevels 2
          [predecessor + 1, tailLevel + 1] count
        have hlevels' : levels = [3, 3, 3, 3] ++ (3 :: rest) := by
          rw [hlevels]
          simp [tail, rest, archiveTowerStackIterLevels]
        cases count with
        | zero =>
            have hlevels'' : levels =
                [3, 3, 3, 3] ++ (3 :: (predecessor + 1) :: [tailLevel + 1]) := by
              rw [hlevels']
              simp [rest, archiveTowerStackIterLevels]
            have h :=
              archiveActive_towerStack_fourLevelThree_positiveTail_no_counter_reentry_fifteen
                2 counter frameLevel 2 predecessor [tailLevel + 1]
                targetSeed middleSuffix targetSuffix
            simpa [middle, middlePayload, frame, target, hlevels'', archiveFrame,
              archivePayload, archiveActive, applyLOArguments] using h
        | succ more =>
            let restTail := archiveTowerStackIterLevels 2
              [predecessor + 1, tailLevel + 1] more
            have hlevels'' : levels =
                [3, 3, 3, 3] ++ (3 :: 3 :: restTail) := by
              rw [hlevels']
              simp [rest, restTail, archiveTowerStackIterLevels]
            have h :=
              archiveActive_towerStack_fourLevelThree_positiveTail_no_counter_reentry_fifteen
                2 counter frameLevel 2 2 restTail targetSeed
                middleSuffix targetSuffix
            simpa [middle, middlePayload, frame, target, hlevels'', archiveFrame,
              archivePayload, archiveActive, applyLOArguments] using h
  exact hnot htail

#print axioms positiveTwoLevel_iterated_no_counter_reentry_fifteen_after_growth

/-- After every positive stack-growth round, exact offset sixteen is
excluded from the active payload-counter grammar. The first round has an
empty residual tail; later rounds expose two further positive layers before
the remaining iterated tail. -/
theorem positiveTwoLevel_iterated_no_counter_reentry_sixteen_after_growth
    (predecessor tailLevel rounds counter frameLevel : Nat)
    (targetSeed : Tpl) (hrounds : 1 ≤ rounds)
    (sourceSuffix targetSuffix : List Tpl) :
    ¬ LOStepsExact
      (rounds ^ 2 + 12 * rounds + 43)
      (applyLOArguments
        (archiveActive 2
          (archiveTowerStack [predecessor + 1, tailLevel + 1]
            (archiveFrame 2))) sourceSuffix)
      (applyLOArguments
        (archiveActive 2 (archivePayload counter frameLevel targetSeed))
        targetSuffix) := by
  obtain ⟨count, hroundsEq⟩ : ∃ count, rounds = count + 1 := by
    refine ⟨rounds - 1, ?_⟩
    omega
  let frame := archiveFrame 2
  let payload := archiveTowerStack [predecessor + 1, tailLevel + 1] frame
  let x := app (tower 3) payload
  let a := app (tower 3) x
  let seed := app (tower 3) a
  let branchSuffix :=
    [app (app (tower 1) a) seed,
     app (app (tower tailLevel) frame) a,
     app (app (tower predecessor) (archiveTowerStack [tailLevel + 1] frame)) a,
     app (app (tower 2) payload) a,
     app (app (tower 1) x) a,
     app (app (tower tailLevel) frame) x,
     app (app (tower predecessor) (archiveTowerStack [tailLevel + 1] frame)) x,
     app (app (tower 1) payload) x] ++ sourceSuffix
  let xRecord := app (app (tower 2) x) seed
  let payloadRecord := app (app (tower 2) payload) seed
  let nextArg := app (app (tower tailLevel) frame) seed
  let restSuffix :=
    [app (app (tower predecessor)
        (archiveTowerStack [tailLevel + 1] frame)) seed,
     payloadRecord, xRecord] ++ branchSuffix
  let baseMiddleSuffix := nextArg :: restSuffix
  let baseLevels := [3, 3, 3, predecessor + 1, tailLevel + 1]
  let levels := archiveTowerStackIterLevels 2 baseLevels rounds
  let middlePayload := archiveTowerStack levels frame
  let middleSuffix :=
    archiveTowerStackRunHistory 2 frame baseLevels rounds ++ baseMiddleSuffix
  let middle := applyLOArguments (archiveActive 2 middlePayload) middleSuffix
  let target := applyLOArguments
    (archiveActive 2 (archivePayload counter frameLevel targetSeed)) targetSuffix
  have hprefix : LOStepsExact (rounds ^ 2 + 12 * rounds + 27)
      (applyLOArguments (archiveActive 2 payload) sourceSuffix) middle := by
    have h := positiveTwoLevel_iterated_active_reentry_lo_exact
      predecessor tailLevel rounds sourceSuffix
    simpa [middle, middlePayload, middleSuffix, baseMiddleSuffix, baseLevels,
      levels, frame, payload, x, a, seed, branchSuffix, xRecord,
      payloadRecord, nextArg, restSuffix, archiveTowerStack, archiveFrame,
      tower, A, B, applyLOArguments, List.append_assoc] using h
  intro hreach
  have hwhole : LOStepsExact
      (16 + (rounds ^ 2 + 12 * rounds + 27))
      (applyLOArguments (archiveActive 2 payload) sourceSuffix) target := by
    have hcost : rounds ^ 2 + 12 * rounds + 43 =
        16 + (rounds ^ 2 + 12 * rounds + 27) := by omega
    rw [hcost] at hreach
    simpa [payload, frame, target] using hreach
  have htail := loStepsExact_cancel_prefix hprefix hwhole
  have hnot : ¬ LOStepsExact 16 middle target := by
    let tail := archiveTowerStackIterLevels 2
      [predecessor + 1, tailLevel + 1] count
    have hbaseFn : ∀ n, archiveTowerStackIterLevels 2
        [3, 3, 3, predecessor + 1, tailLevel + 1] n =
        [3, 3, 3] ++ archiveTowerStackIterLevels 2
          [predecessor + 1, tailLevel + 1] n := by
      intro n
      induction n with
      | zero => simp [archiveTowerStackIterLevels]
      | succ n ih =>
          simp only [archiveTowerStackIterLevels]
          rw [ih]
          simp [List.cons_append]
    have hbase := hbaseFn count
    have hlevels : levels = [3, 3, 3, 3] ++ tail := by
      simp only [levels]
      rw [hroundsEq, archiveTowerStackIterLevels]
      rw [hbase]
      rfl
    cases count with
    | zero =>
        have hlevels' : levels =
            [3, 3, 3, 3] ++ ((predecessor + 1) :: [tailLevel + 1]) := by
          rw [hlevels]
          simp [tail, archiveTowerStackIterLevels]
        have h :=
          archiveActive_towerStack_fourLevelThree_positiveTail_no_counter_reentry_sixteen
            counter frameLevel predecessor tailLevel [] targetSeed
            middleSuffix targetSuffix
        simpa [middle, middlePayload, frame, target, hlevels', archiveFrame,
          archivePayload, archiveActive, applyLOArguments] using h
    | succ count =>
        let rest := archiveTowerStackIterLevels 2
          [predecessor + 1, tailLevel + 1] count
        have hlevels' : levels = [3, 3, 3, 3] ++ (3 :: rest) := by
          rw [hlevels]
          simp [tail, rest, archiveTowerStackIterLevels]
        cases count with
        | zero =>
            have hlevels'' : levels =
                [3, 3, 3, 3] ++ (3 :: (predecessor + 1) :: [tailLevel + 1]) := by
              rw [hlevels']
              simp [rest, archiveTowerStackIterLevels]
            have h :=
              archiveActive_towerStack_fourLevelThree_positiveTail_no_counter_reentry_sixteen
                counter frameLevel 2 predecessor [tailLevel + 1]
                targetSeed middleSuffix targetSuffix
            simpa [middle, middlePayload, frame, target, hlevels'', archiveFrame,
              archivePayload, archiveActive, applyLOArguments] using h
        | succ more =>
            let restTail := archiveTowerStackIterLevels 2
              [predecessor + 1, tailLevel + 1] more
            have hlevels'' : levels =
                [3, 3, 3, 3] ++ (3 :: 3 :: restTail) := by
              rw [hlevels']
              simp [rest, restTail, archiveTowerStackIterLevels]
            have h :=
              archiveActive_towerStack_fourLevelThree_positiveTail_no_counter_reentry_sixteen
                counter frameLevel 2 2 restTail targetSeed
                middleSuffix targetSuffix
            simpa [middle, middlePayload, frame, target, hlevels'', archiveFrame,
              archivePayload, archiveActive, applyLOArguments] using h
  exact hnot htail

#print axioms positiveTwoLevel_iterated_no_counter_reentry_sixteen_after_growth

theorem positiveTwoLevel_no_counter_reentry_fourteen
    (frameLabel predecessor tailLevel counter frameLevel : Nat) (seed : Tpl)
    (sourceSuffix targetSuffix : List Tpl) :
    ¬ LOStepsExact 14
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
  let source := applyLOArguments (archiveActive 2 payload) sourceSuffix
  let targetPayload := archivePayload counter frameLevel seed
  let target := applyLOArguments (archiveActive 2 targetPayload) targetSuffix
  let afterFourteenth := positiveTwoLevelAfterFourteenth predecessor tailLevel
    frameLabel payload sourceSuffix
  have hforced : LOStepsExact 14 source afterFourteenth := by
    simpa [source, afterFourteenth, payload, frame] using
      positiveTwoLevel_fourteen_LOStepsExact
        frameLabel predecessor tailLevel sourceSuffix
  have htarget3 : (spineArgs target).take 3 =
      [s, tower 1, targetPayload] := by
    rw [terminalSpineArgs_applyLOArguments]
    simp [targetPayload, archiveActive, spineArgs, tower, B]
  intro hreach
  have heq := loStepsExact_functional hforced hreach
  cases frameLabel with
  | zero =>
      have hsource3 : (spineArgs afterFourteenth).take 3 =
          [s, tower 2, payload] := by
        dsimp only [afterFourteenth, positiveTwoLevelAfterFourteenth]
        rw [terminalSpineArgs_applyLOArguments]
        simp [spineArgs, payload, frame, archiveTowerStack,
          archiveFrame, tower, A, B]
      have hspine := congrArg (fun t => (spineArgs t).take 3) heq
      rw [hsource3, htarget3] at hspine
      have htail := (List.cons.inj hspine).2
      have hsecondEq := (List.cons.inj htail).1
      have hleaves := congrArg tplLeaves hsecondEq
      rw [tower_tpl_leaves, tower_tpl_leaves] at hleaves
      omega
  | succ k =>
      have hsource1 : (spineArgs afterFourteenth).take 1 = [frame] := by
        dsimp only [afterFourteenth, positiveTwoLevelAfterFourteenth]
        rw [terminalSpineArgs_applyLOArguments]
        simp [spineArgs, frame, archiveFrame, tower, A, B]
      have htarget1 : (spineArgs target).take 1 = [s] := by
        rw [terminalSpineArgs_applyLOArguments]
        simp [targetPayload, archiveActive, spineArgs, tower, B]
      have hspine := congrArg (fun t => (spineArgs t).take 1) heq
      rw [hsource1, htarget1] at hspine
      have hterm : frame = s := (List.cons.inj hspine).1
      have hframe : app (tower (k + 1)) (tower (k + 2)) = s := by
        simpa [frame, archiveFrame] using hterm
      exact app_ne_s (tower (k + 1)) (tower (k + 2)) hframe

#print axioms positiveTwoLevel_no_counter_reentry_fourteen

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
