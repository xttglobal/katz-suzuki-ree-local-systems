/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.EllAdicCohomologyModule

/-! The rational coefficient is the sheaf of continuous Qp-valued
functions. Its cohomology is defined before any integral comparison. -/
noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable (X : Scheme.{u}) (p : ℕ) [Fact p.Prime]

def continuousRationalCoefficient : Sheaf (ProEt.topology X) Ab.{u + 1} :=
  (sheafCompose (ProEt.topology X) (forget₂ RingCat Ab.{u + 1})).obj
    (coefficientRing X (ULift.{u + 1} ℚ_[p]))

def continuousRationalCoefficientScalarAction :
    ℚ_[p] →+* End (continuousRationalCoefficient X p) :=
  (continuousCoefficientScalarAction X (ULift.{u + 1} ℚ_[p])).comp
    ULift.ringEquiv.symm.toRingHom

abbrev ContinuousRationalCohomology (i : ℕ) :=
  Sheaf.H.{u + 1, u + 1} (continuousRationalCoefficient X p) i

instance continuousRationalCohomologyModule (i : ℕ) :
    Module ℚ_[p] (ContinuousRationalCohomology X p i) :=
  additiveFunctorScalarModule (Sheaf.functorH.{u + 1, u + 1} (ProEt.topology X) i)
    _ (continuousRationalCoefficientScalarAction X p)

instance continuousRationalCohomologyIntegralModule (i : ℕ) :
    Module ℤ_[p] (ContinuousRationalCohomology X p i) :=
  Module.compHom _ (algebraMap ℤ_[p] ℚ_[p])

instance continuousRationalCohomologyScalarTower (i : ℕ) :
    IsScalarTower ℤ_[p] ℚ_[p] (ContinuousRationalCohomology X p i) :=
  SMul.comp.isScalarTower (algebraMap ℤ_[p] ℚ_[p])

theorem continuousRationalCohomology_smul (i : ℕ) (a : ℚ_[p])
    (x : ContinuousRationalCohomology X p i) :
    a • x = Sheaf.H.map.{u + 1, u + 1}
      (continuousRationalCoefficientScalarAction X p a) i x := rfl

def liftedIntegralRationalCoefficientHom :
    ULift.{u + 1} ℤ_[p] →+* ULift.{u + 1} ℚ_[p] :=
  PadicInt.Coe.ringHom.ulift.{u + 1, u + 1}

theorem liftedIntegralRationalCoefficientHom_continuous :
    Continuous (liftedIntegralRationalCoefficientHom.{u} p) :=
  continuous_uliftUp.comp (continuous_subtype_val.comp continuous_uliftDown)

def integralRationalCoefficientMap :
    (sheafCompose (ProEt.topology X) AddCommGrpCat.uliftFunctor.{u + 1}).obj
      (X.ellAdicSheaf p) ⟶ continuousRationalCoefficient X p :=
  (ellAdicLiftCoefficientIso X p).hom ≫
    (sheafCompose (ProEt.topology X) (forget₂ RingCat Ab.{u + 1})).map
      (coefficientRingHom X (liftedIntegralRationalCoefficientHom.{u} p)
        (liftedIntegralRationalCoefficientHom_continuous.{u} p))

theorem integralRationalCoefficientMap_scalar (a : ℤ_[p]) :
    ellAdicCoefficientScalarAction X p a ≫ integralRationalCoefficientMap X p =
      integralRationalCoefficientMap X p ≫
        continuousRationalCoefficientScalarAction X p (algebraMap ℤ_[p] ℚ_[p] a) := by
  let e := ellAdicLiftCoefficientIso X p
  let V := sheafCompose (ProEt.topology X) (forget₂ RingCat Ab.{u + 1})
  let ρ := (continuousCoefficientScalarAction X (ULift.{u + 1} ℤ_[p])).comp
    ULift.ringEquiv.symm.toRingHom
  let f := V.map (coefficientRingHom X
    (liftedIntegralRationalCoefficientHom.{u} p)
    (liftedIntegralRationalCoefficientHom_continuous.{u} p))
  change scalarEndConjugate e ρ a ≫ (e.hom ≫ f) =
    (e.hom ≫ f) ≫ continuousRationalCoefficientScalarAction X p
      (algebraMap ℤ_[p] ℚ_[p] a)
  rw [← Category.assoc, scalarEndConjugate_hom, Category.assoc]
  exact congrArg (fun g => e.hom ≫ g)
    (continuousCoefficientScalarAction_naturality X
      (K := ULift.{u + 1} ℤ_[p]) (L := ULift.{u + 1} ℚ_[p])
      (liftedIntegralRationalCoefficientHom.{u} p)
      (liftedIntegralRationalCoefficientHom_continuous.{u} p) (ULift.up a))

end Ladic
