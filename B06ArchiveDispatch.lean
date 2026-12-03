import A01Selector

namespace Lemora.PureS.B06ArchiveDispatch

open Lemora.PureS.A01
open Tpl

/-- The normal archive frame produced by `archive_increment_step`. -/
def archiveFrame (n : Nat) : Tpl :=
  app (app s (tower n)) (tower (n + 1))

/-- Feed a continuation into the retained pair of adjacent tower levels. -/
def archiveInvoke (n : Nat) (x : Tpl) : Tpl :=
  app (archiveFrame n) (app s x)

def archiveSeed (n : Nat) (x : Tpl) : Tpl :=
  app (tower (n + 1)) (app s x)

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

#print axioms archiveInvoke_frame_lo
#print axioms archiveInvoke_zero_lo
#print axioms archiveInvoke_positive_lo
#print axioms archiveInvoke_zero_callback_lo
#print axioms archiveInvoke_head_signal
#print axioms archiveInvoke_retains_marker

end Lemora.PureS.B06ArchiveDispatch
