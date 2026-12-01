/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.EllAdicCoefficientPullback

/-! The geometric coefficient pullback commutes with p-adic scalars. -/

@[expose] public noncomputable section
universe u v
namespace Ladic
open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {X Y : Scheme.{u}} (f : X ⟶ Y) (p : ℕ) [Fact p.Prime]

/-- Precomposition by the geometric projection respects constant scalars. -/
theorem ellAdicBaseChange_scalar (a : ℤ_[p]) :
    ellAdicCoefficientScalarAction Y p a ≫ ellAdicBaseChange f p =
      ellAdicBaseChange f p ≫
        ((proetaleBaseChange f).sheafPushforwardContinuous Ab.{u+1}
          (ProEt.topology Y) (ProEt.topology X)).map
            (ellAdicCoefficientScalarAction X p a) := by
  ext U s
  change ULift.{u+1} C(U.unop.left, ℤ_[p]) at s
  apply ULift.ext
  apply ContinuousMap.ext
  intro x
  rfl

/-- The same scalar square holds for the inverse-image coefficient map. -/
theorem ellAdicInverseImageMap_scalar (a : ℤ_[p]) :
    (proetaleAbInverseImage f).map (ellAdicCoefficientScalarAction Y p a) ≫
        ellAdicInverseImageMap f p =
      ellAdicInverseImageMap f p ≫ ellAdicCoefficientScalarAction X p a :=
  (proetaleAbInverseImageAdjunction f).homEquiv_naturality_right_square
    (ellAdicCoefficientScalarAction Y p a) (ellAdicBaseChange f p)
    (ellAdicBaseChange f p) (ellAdicCoefficientScalarAction X p a)
    (ellAdicBaseChange_scalar f p a)

end Ladic
