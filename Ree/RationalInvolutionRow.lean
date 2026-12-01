/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.TowerRowSeparation
public import Ree.RationalFieldInvolution

@[expose] public noncomputable section

namespace Ree.RationalEquationField

open CoordinateChange

theorem fieldInvolution_row (n : ℕ) :
    (fun i => fieldInvolution n (involutionRow n (coordinates n) i)) =
      (fun i => (auxiliary₈ n (coordinates n))⁻¹ *
        Matrix.vecMul (involutionRow n (coordinates n)) (reeWeylMatrix (embeddedField n)) i) := by
  calc
    _ = involutionRow n
        (mapCoordinates (fieldInvolution n).toRingEquiv.toRingHom (coordinates n)) :=
      (map_involutionRow (fieldInvolution n).toRingEquiv.toRingHom n (coordinates n)).symm
    _ = involutionRow n (invertedCoordinates n) :=
      congrArg (involutionRow n) (fieldInvolution_coordinates n)
    _ = _ := involutionRow_weyl n (pole n) (coordinates n) (equations n)
      (auxiliary₈_ne_zero n)

end Ree.RationalEquationField
