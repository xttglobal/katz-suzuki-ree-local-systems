/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.NativeModuleAbScalarIsoLinear
import Ladic.ContinuousCoefficientModuleCentralScalars
import Ladic.IntegralCoefficientEllAdicComparison
import Ladic.TorsionFreeCoefficientGlobalCohomologyNaturality

/-! The original continuous coefficient multiplication agrees with the
ell-adic coefficient endomorphism action. The integral derived
comparison is therefore linear. -/
noncomputable section
namespace Ladic
open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable (L : Type) [CommRing L] [Module.IsTorsionFree ℤ L]
  [TopologicalSpace L] [IsTopologicalRing L] (Y : Scheme.{0})

theorem torsionFreeCoefficientGlobalCohomologyScalar_naturality (a : L)
    (M : SheafOfModules.{1} (largeCoefficientRing Y L)) (degree : ℕ)
    (x : (largeCoefficientGlobalCohomology L Y degree).obj M) :
    (torsionFreeGlobalCohomologyForgetObjIso L Y M degree).hom (a • x) =
      (Sheaf.functorH.{1,1} (ProEt.topology Y) degree).map
        ((SheafOfModules.toSheaf.{1} (largeCoefficientRing Y L)).map
          (continuousCoefficientModuleScalarEnd L Y a M))
        ((torsionFreeGlobalCohomologyForgetObjIso L Y M degree).hom x) := by
  let τ := continuousCoefficientModuleScalarEnd L Y a M
  have hscalar : (largeCoefficientGlobalCohomology L Y degree).map τ x = a • x :=
    ConcreteCategory.congr_hom (continuousCoefficientGlobalCohomologyScalar L Y a M degree) x
  have hnat := ConcreteCategory.congr_hom
    ((torsionFreeGlobalCohomologyForgetNatIso L Y degree).hom.naturality τ) x
  have he : (torsionFreeGlobalCohomologyForgetNatIso L Y degree).hom.app M =
      (torsionFreeGlobalCohomologyForgetObjIso L Y M degree).hom :=
    congrArg Iso.hom (torsionFreeGlobalCohomologyForgetNatIso_app L Y M degree)
  change (torsionFreeGlobalCohomologyForgetNatIso L Y degree).hom.app M
      ((largeCoefficientGlobalCohomology L Y degree).map τ x) =
    (Sheaf.functorH.{1,1} (ProEt.topology Y) degree).map
      ((SheafOfModules.toSheaf.{1} (largeCoefficientRing Y L)).map τ)
      ((torsionFreeGlobalCohomologyForgetNatIso L Y degree).hom.app M x) at hnat
  rw [he, hscalar] at hnat
  exact hnat

variable (X : Scheme.{0}) (p : ℕ) [Fact p.Prime]

theorem integralCoefficientModuleScalar_forget (a : ℤ_[p]) :
    (SheafOfModules.toSheaf.{1} (largeCoefficientRing X ℤ_[p])).map
      (continuousCoefficientModuleScalarEnd ℤ_[p] X a
        (SheafOfModules.unit (largeCoefficientRing X ℤ_[p]))) =
      continuousCoefficientScalarAction X (ULift.{1} ℤ_[p]) (ULift.up a) := by
  ext U z
  rfl

theorem integralCoefficientScalar_lift_inverse (a : ℤ_[p]) :
    continuousCoefficientScalarAction X (ULift.{1} ℤ_[p]) (ULift.up a) ≫
        (ellAdicLiftCoefficientIso X p).inv =
      (ellAdicLiftCoefficientIso X p).inv ≫ ellAdicCoefficientScalarAction X p a := by
  change _ = (ellAdicLiftCoefficientIso X p).inv ≫
    ((ellAdicLiftCoefficientIso X p).hom ≫
      continuousCoefficientScalarAction X (ULift.{1} ℤ_[p]) (ULift.up a) ≫
        (ellAdicLiftCoefficientIso X p).inv)
  rw [← Category.assoc, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

def integralCoefficientGlobalCohomologyModule (degree : ℕ) : ModuleCat.{1} ℤ_[p] :=
  (largeCoefficientGlobalCohomology ℤ_[p] X degree).obj
    (SheafOfModules.unit (largeCoefficientRing X ℤ_[p]))

def integralCoefficientCohomologyAddEquiv (degree : ℕ) :
    integralCoefficientGlobalCohomologyModule X p degree ≃+ X.EllAdicCohomology p degree :=
  integralCoefficientEllAdicAddEquiv X p degree

theorem integralCoefficientEllAdicObjIso_scalar (degree : ℕ) (a : ℤ_[p]) :
    (forget₂ (ModuleCat.{1} ℤ_[p]) Ab.{1}).map
        (a • 𝟙 (integralCoefficientGlobalCohomologyModule X p degree)) ≫
      (integralCoefficientEllAdicObjIso X p degree).hom =
    (integralCoefficientEllAdicObjIso X p degree).hom ≫
      (Sheaf.functorH.{1,1} (ProEt.topology X) degree).map
        (ellAdicCoefficientScalarAction X p a) := by
  let M := SheafOfModules.unit (largeCoefficientRing X ℤ_[p])
  let F := largeCoefficientGlobalCohomology ℤ_[p] X degree
  let H := Sheaf.functorH.{1,1} (ProEt.topology X) degree
  let V := forget₂ (ModuleCat.{1} ℤ_[p]) Ab.{1}
  let η := torsionFreeGlobalCohomologyForgetObjIso ℤ_[p] X M degree
  let e := ellAdicLiftCoefficientIso X p
  let τ := continuousCoefficientModuleScalarEnd ℤ_[p] X a M
  have hnat := (torsionFreeGlobalCohomologyForgetNatIso ℤ_[p] X degree).hom.naturality τ
  have he : (torsionFreeGlobalCohomologyForgetNatIso ℤ_[p] X degree).hom.app M = η.hom :=
    congrArg Iso.hom (torsionFreeGlobalCohomologyForgetNatIso_app ℤ_[p] X M degree)
  change V.map (F.map τ) ≫
      (torsionFreeGlobalCohomologyForgetNatIso ℤ_[p] X degree).hom.app M =
    (torsionFreeGlobalCohomologyForgetNatIso ℤ_[p] X degree).hom.app M ≫
      H.map ((SheafOfModules.toSheaf.{1} (largeCoefficientRing X ℤ_[p])).map τ) at hnat
  rw [he, continuousCoefficientGlobalCohomologyScalar ℤ_[p] X a M degree,
    integralCoefficientModuleScalar_forget X p a] at hnat
  have hi : H.map (continuousCoefficientScalarAction X (ULift.{1} ℤ_[p]) (ULift.up a)) ≫
      (H.mapIso e.symm).hom =
    (H.mapIso e.symm).hom ≫ H.map (ellAdicCoefficientScalarAction X p a) :=
    (H.map_comp _ _).symm.trans
      ((congrArg H.map (integralCoefficientScalar_lift_inverse X p a)).trans (H.map_comp _ _))
  exact nativeScalarIso_comp η (H.mapIso e.symm)
    (V.map (a • 𝟙 (F.obj M)))
    (H.map (continuousCoefficientScalarAction X (ULift.{1} ℤ_[p]) (ULift.up a)))
    (H.map (ellAdicCoefficientScalarAction X p a)) hnat hi

def integralCoefficientEllAdicLinearEquiv (degree : ℕ) :
    integralCoefficientGlobalCohomologyModule X p degree ≃ₗ[ℤ_[p]]
      X.EllAdicCohomology p degree := by
  let N : Ab.{1} := (Sheaf.functorH.{1,1} (ProEt.topology X) degree).obj
    ((sheafCompose (ProEt.topology X) AddCommGrpCat.uliftFunctor.{1}).obj (X.ellAdicSheaf p))
  letI : Module ℤ_[p] N := inferInstanceAs (Module ℤ_[p] (X.EllAdicCohomology p degree))
  exact nativeModuleAbScalarIsoLinear
    (integralCoefficientGlobalCohomologyModule X p degree) N
    (integralCoefficientEllAdicObjIso X p degree)
    (fun a => (Sheaf.functorH.{1,1} (ProEt.topology X) degree).map
      (ellAdicCoefficientScalarAction X p a))
    (ellAdicCohomology_smul X p degree)
    (integralCoefficientEllAdicObjIso_scalar X p degree)

end Ladic
