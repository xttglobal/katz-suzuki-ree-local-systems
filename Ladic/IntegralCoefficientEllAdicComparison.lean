/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.TorsionFreeCoefficientGlobalCohomology
public import Ladic.EllAdicCohomologyModule

/-! The continuous integral coefficient line and the original ell-adic sheaf
have the same derived cohomology. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable (X : Scheme.{0}) (p : ℕ) [Fact p.Prime] (degree : ℕ)

def integralCoefficientEllAdicObjIso :
    (forget₂ (ModuleCat.{1} ℤ_[p]) Ab.{1}).obj
      ((largeCoefficientGlobalCohomology ℤ_[p] X degree).obj
        (SheafOfModules.unit (largeCoefficientRing X ℤ_[p]))) ≅
    (Sheaf.functorH.{1,1} (ProEt.topology X) degree).obj
      ((sheafCompose (ProEt.topology X) AddCommGrpCat.uliftFunctor.{1}).obj
        (X.ellAdicSheaf p)) :=
  torsionFreeGlobalCohomologyForgetObjIso ℤ_[p] X
      (SheafOfModules.unit (largeCoefficientRing X ℤ_[p])) degree ≪≫
    (Sheaf.functorH.{1,1} (ProEt.topology X) degree).mapIso
      (ellAdicLiftCoefficientIso X p).symm

def integralCoefficientEllAdicAddEquiv :
    (largeCoefficientGlobalCohomology ℤ_[p] X degree).obj
        (SheafOfModules.unit (largeCoefficientRing X ℤ_[p])) ≃+
      X.EllAdicCohomology p degree :=
  (integralCoefficientEllAdicObjIso X p degree).addCommGroupIsoToAddEquiv

end Ladic
