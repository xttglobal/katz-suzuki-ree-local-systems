/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.ContinuousRationalCoefficient
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-! The integral-to-continuous-rational map and its scalar extension. This
constructs the comparison map; its bijectivity is a separate theorem. -/
noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
open scoped TensorProduct
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable (X : Scheme.{u}) (p : ℕ) [Fact p.Prime]

def integralContinuousRationalCohomologyMap (i : ℕ) :
    X.EllAdicCohomology p i →ₗ[ℤ_[p]] ContinuousRationalCohomology X p i where
  toFun := Sheaf.H.map.{u + 1, u + 1} (integralRationalCoefficientMap X p) i
  map_add' := (Sheaf.H.map.{u + 1, u + 1}
    (integralRationalCoefficientMap X p) i).map_add
  map_smul' a x := additiveFunctorScalarModule_map_smul
    (Sheaf.functorH.{u + 1, u + 1} (ProEt.topology X) i)
    (ellAdicCoefficientScalarAction X p)
    ((continuousRationalCoefficientScalarAction X p).comp (algebraMap ℤ_[p] ℚ_[p]))
    (integralRationalCoefficientMap X p)
    (integralRationalCoefficientMap_scalar X p) a x

theorem integralContinuousRationalCohomologyMap_apply (i : ℕ)
    (x : X.EllAdicCohomology p i) :
    integralContinuousRationalCohomologyMap X p i x =
      Sheaf.H.map.{u + 1, u + 1} (integralRationalCoefficientMap X p) i x := rfl

def continuousRationalCohomologyComparisonMap (i : ℕ) :
    ℚ_[p] ⊗[ℤ_[p]] X.EllAdicCohomology p i →ₗ[ℚ_[p]]
      ContinuousRationalCohomology X p i :=
  TensorProduct.AlgebraTensorModule.lift {
    toFun := fun a => a • integralContinuousRationalCohomologyMap X p i
    map_add' := fun a b => add_smul a b _
    map_smul' := fun a b => by
      change (a * b) • integralContinuousRationalCohomologyMap X p i =
        a • (b • integralContinuousRationalCohomologyMap X p i)
      exact (smul_smul _ _ _).symm }

theorem continuousRationalCohomologyComparisonMap_tmul (i : ℕ) (a : ℚ_[p])
    (x : X.EllAdicCohomology p i) :
    continuousRationalCohomologyComparisonMap X p i (a ⊗ₜ[ℤ_[p]] x) =
      a • Sheaf.H.map.{u + 1, u + 1} (integralRationalCoefficientMap X p) i x := rfl

end Ladic
