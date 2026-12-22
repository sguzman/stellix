import Foundation

namespace Lemora.PureS

/-! A redex-local address record for the B10 one-hole obstruction. `false`
is a left edge and `true` is a right edge. This module formalizes the
position-only relaxation used in N-R199; its address paths do not assert that
the corresponding term redexes exist. -/

def b10HoleAddresses : Template → List (List Bool)
  | .s => []
  | .hole _ => [[]]
  | .app l r =>
      (b10HoleAddresses l).map (fun p => false :: p) ++
        (b10HoleAddresses r).map (fun p => true :: p)

def b10PrefixHoleAddresses (pre : List Bool)
    (paths : List (List Bool)) : List (List Bool) :=
  paths.map (fun path => pre ++ path)

theorem b10_hole_addresses_root (x y z : Template) :
    b10HoleAddresses (.app (.app (.app .s x) y) z) =
      b10PrefixHoleAddresses [false, false, true] (b10HoleAddresses x) ++
        b10PrefixHoleAddresses [false, true] (b10HoleAddresses y) ++
        b10PrefixHoleAddresses [true] (b10HoleAddresses z) ∧
    b10HoleAddresses (.app (.app x z) (.app y z)) =
      b10PrefixHoleAddresses [false, false] (b10HoleAddresses x) ++
        b10PrefixHoleAddresses [false, true] (b10HoleAddresses z) ++
        b10PrefixHoleAddresses [true, false] (b10HoleAddresses y) ++
        b10PrefixHoleAddresses [true, true] (b10HoleAddresses z) := by
  constructor <;>
    simp [b10HoleAddresses, b10PrefixHoleAddresses, Function.comp_def]

inductive B10AddressCopyStep : List Bool → List Bool → Prop where
  | firstSlot (q r : List Bool) :
      B10AddressCopyStep (q ++ ([false, false, true] ++ r))
        (q ++ ([false, false] ++ r))
  | secondSlot (q r : List Bool) :
      B10AddressCopyStep (q ++ ([false, true] ++ r))
        (q ++ ([true, false] ++ r))
  | thirdLeftCopy (q r : List Bool) :
      B10AddressCopyStep (q ++ ([true] ++ r))
        (q ++ ([false, true] ++ r))
  | thirdRightCopy (q r : List Bool) :
      B10AddressCopyStep (q ++ ([true] ++ r))
        (q ++ ([true, true] ++ r))

theorem b10_second_projection_address_steps :
    B10AddressCopyStep [false, false, true, true, true]
        [false, false, true, true] ∧
    B10AddressCopyStep [false, false, true, true]
        [false, false, true] := by
  constructor
  · exact B10AddressCopyStep.firstSlot [] [true, true]
  · exact B10AddressCopyStep.firstSlot [] [true]

theorem b10_third_projection_address_steps :
    B10AddressCopyStep [false, true, true, true, true]
        [false, false, true, true, true, true] ∧
    B10AddressCopyStep [false, false, true, true, true, true]
        [false, false, true, true, true] ∧
    B10AddressCopyStep [false, false, true, true, true]
        [false, false, true, true] ∧
    B10AddressCopyStep [false, false, true, true]
        [false, false, true] := by
  constructor
  · exact B10AddressCopyStep.thirdLeftCopy [false] [true, true, true]
  constructor
  · exact B10AddressCopyStep.firstSlot [] [true, true, true]
  constructor
  · exact B10AddressCopyStep.firstSlot [] [true, true]
  · exact B10AddressCopyStep.firstSlot [] [true]

#print axioms b10_hole_addresses_root
#print axioms b10_second_projection_address_steps
#print axioms b10_third_projection_address_steps

end Lemora.PureS
