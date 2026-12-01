/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.ContinuousRationalCoefficient
import Ladic.EllAdicFiniteCoefficientPullback

/-! Continuous-Qp coefficient pullback is precomposition by the scheme
fiber-product projection, independently of H¹ comparison. -/
noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {X Y : Scheme.{u}} (f : X ⟶ Y) (p : ℕ) [Fact p.Prime]

def continuousRationalCoefficientBaseChange :
    continuousRationalCoefficient Y p ⟶
      ((proetaleBaseChange f).sheafPushforwardContinuous Ab.{u + 1}
        (ProEt.topology Y) (ProEt.topology X)).obj (continuousRationalCoefficient X p) :=
  continuousCoefficientAbBaseChange f (ULift.{u + 1} ℚ_[p])

def continuousRationalCoefficientInverseImageMap :
    (proetaleAbInverseImage f).obj (continuousRationalCoefficient Y p) ⟶
      continuousRationalCoefficient X p :=
  ((proetaleAbInverseImageAdjunction f).homEquiv _ _).symm
    (continuousRationalCoefficientBaseChange f p)

theorem continuousRationalCoefficientInverseImageMap_scalar (a : ℚ_[p]) :
    (proetaleAbInverseImage f).map (continuousRationalCoefficientScalarAction Y p a) ≫
        continuousRationalCoefficientInverseImageMap f p =
      continuousRationalCoefficientInverseImageMap f p ≫
        continuousRationalCoefficientScalarAction X p a :=
  (proetaleAbInverseImageAdjunction f).homEquiv_naturality_right_square
    (continuousRationalCoefficientScalarAction Y p a)
    (continuousRationalCoefficientBaseChange f p)
    (continuousRationalCoefficientBaseChange f p)
    (continuousRationalCoefficientScalarAction X p a)
    (continuousCoefficientAbBaseChange_scalar f (ULift.{u + 1} ℚ_[p]) (ULift.up a))

theorem integralRationalCoefficientMap_baseChange :
    integralRationalCoefficientMap Y p ≫ continuousRationalCoefficientBaseChange f p =
      ellAdicBaseChange f p ≫
        ((proetaleBaseChange f).sheafPushforwardContinuous Ab.{u + 1}
          (ProEt.topology Y) (ProEt.topology X)).map (integralRationalCoefficientMap X p) := by
  ext V s
  change ULift.{u + 1} C(V.unop.left, ℤ_[p]) at s
  apply ContinuousMap.ext
  intro z
  rfl

theorem integralRationalCoefficientMap_inverseImage :
    (proetaleAbInverseImage f).map (integralRationalCoefficientMap Y p) ≫
        continuousRationalCoefficientInverseImageMap f p =
      ellAdicInverseImageMap f p ≫ integralRationalCoefficientMap X p :=
  (proetaleAbInverseImageAdjunction f).homEquiv_naturality_right_square
    (integralRationalCoefficientMap Y p) (continuousRationalCoefficientBaseChange f p)
    (ellAdicBaseChange f p) (integralRationalCoefficientMap X p)
    (integralRationalCoefficientMap_baseChange f p)

end Ladic
