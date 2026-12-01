/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.ContinuousRationalCoefficientPullback
import Ladic.EllAdicCohomologyPullback
import Ladic.ContinuousRationalCohomologyComparisonMap

/-! Continuous-rational H pullback is induced by exact geometric inverse
image and original continuous coefficient maps. The original integral
comparison commutes with it, in every degree. -/
noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
open scoped TensorProduct
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {X Y : Scheme.{u}} (f : X ⟶ Y) (p : ℕ) [Fact p.Prime]

def continuousRationalCohomologyPullback (i : ℕ) :
    ContinuousRationalCohomology Y p i →+ ContinuousRationalCohomology X p i :=
  (Sheaf.H.map (continuousRationalCoefficientInverseImageMap f p) i).comp
    (proetaleCohomologyPullback f (continuousRationalCoefficient Y p) i)

theorem continuousRationalCohomologyPullback_smul (i : ℕ) (a : ℚ_[p])
    (x : ContinuousRationalCohomology Y p i) :
    continuousRationalCohomologyPullback f p i (a • x) =
      a • continuousRationalCohomologyPullback f p i x :=
  (proetaleCohomologyPullback_coefficient_square f
    (continuousRationalCoefficientScalarAction Y p a)
    (continuousRationalCoefficientScalarAction X p a)
    (continuousRationalCoefficientInverseImageMap f p)
    (continuousRationalCoefficientInverseImageMap f p)
    (continuousRationalCoefficientInverseImageMap_scalar f p a) i x).symm

def continuousRationalCohomologyPullbackLinearMap (i : ℕ) :
    ContinuousRationalCohomology Y p i →ₗ[ℚ_[p]] ContinuousRationalCohomology X p i where
  __ := continuousRationalCohomologyPullback f p i
  map_smul' := continuousRationalCohomologyPullback_smul f p i

theorem integralContinuousRationalCohomologyMap_pullback (i : ℕ)
    (x : Y.EllAdicCohomology p i) :
    integralContinuousRationalCohomologyMap X p i (ellAdicCohomologyPullback f p i x) =
      continuousRationalCohomologyPullback f p i
        (integralContinuousRationalCohomologyMap Y p i x) :=
  proetaleCohomologyPullback_coefficient_square f
    (integralRationalCoefficientMap Y p) (integralRationalCoefficientMap X p)
    (ellAdicInverseImageMap f p) (continuousRationalCoefficientInverseImageMap f p)
    (integralRationalCoefficientMap_inverseImage f p) i x

theorem continuousRationalCohomologyComparisonMap_pullback (i : ℕ) :
    (continuousRationalCohomologyComparisonMap X p i).comp
        ((ellAdicCohomologyPullbackLinearMap f p i).baseChange ℚ_[p]) =
      (continuousRationalCohomologyPullbackLinearMap f p i).comp
        (continuousRationalCohomologyComparisonMap Y p i) := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro a x
  rw [LinearMap.comp_apply, LinearMap.baseChange_tmul,
    continuousRationalCohomologyComparisonMap_tmul, LinearMap.comp_apply,
    continuousRationalCohomologyComparisonMap_tmul]
  change a • integralContinuousRationalCohomologyMap X p i
      (ellAdicCohomologyPullback f p i x) =
    continuousRationalCohomologyPullback f p i
      (a • integralContinuousRationalCohomologyMap Y p i x)
  rw [continuousRationalCohomologyPullback_smul, integralContinuousRationalCohomologyMap_pullback]

end Ladic
