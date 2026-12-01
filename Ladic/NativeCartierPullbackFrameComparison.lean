/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.NativeGeometricLinePullback
import Ladic.NativeModuleOverMonomorphism
import Ladic.NativeOverUnitEndomorphismCoefficientInjective
import Ladic.ConcreteSheafKernelExact
import Ladic.IdealSheafModule
import Ladic.EffectiveCartierDivisorData

/-! A comparison of the pulled-back Cartier ideal module with a
specified target Cartier ideal. The map to the structural unit is the
pullback of the original inclusion. Matching frame coefficients glues an
isomorphism which retains that inclusion. -/
noncomputable section
universe u v
namespace Ladic
open CategoryTheory AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

def nativeCartierPullbackInclusion {X Y : Scheme.{u}} (f : X ⟶ Y)
    (D : EffectiveCartierDivisorData Y) :
    (Scheme.Modules.pullback f).obj (idealSheafModule D.idealSheaf) ⟶
      SheafOfModules.unit X.ringCatSheaf :=
  (Scheme.Modules.pullback f).map (idealSheafModuleι D.idealSheaf) ≫
    (nativeModulePullbackUnitIso f).hom

theorem nativeCartierPullbackFrameIso_exists {X Y : Scheme.{u}} (f : X ⟶ Y)
    (D : EffectiveCartierDivisorData Y) (E : EffectiveCartierDivisorData X)
    {A : Type v} (U : A → Y.Opens)
    (cover : ∀ y : Y, ∃ a, y ∈ U a)
    (eD : ∀ a, (idealSheafModule D.idealSheaf).over (U a) ≅
      SheafOfModules.unit (Y.ringCatSheaf.over (U a)))
    (eE : ∀ a, (idealSheafModule E.idealSheaf).over (f ⁻¹ᵁ U a) ≅
      SheafOfModules.unit (X.ringCatSheaf.over (f ⁻¹ᵁ U a)))
    (hcoeff : ∀ a,
      nativeOverUnitEndomorphismCoefficient (f ⁻¹ᵁ U a)
        ((nativeModulePullbackLocalLineIso f (idealSheafModule D.idealSheaf)
            (U a) (eD a)).inv ≫ (nativeCartierPullbackInclusion f D).over (f ⁻¹ᵁ U a)) =
      nativeOverUnitEndomorphismCoefficient (f ⁻¹ᵁ U a)
        ((eE a).inv ≫ (idealSheafModuleι E.idealSheaf).over (f ⁻¹ᵁ U a))) :
    ∃ e : (Scheme.Modules.pullback f).obj (idealSheafModule D.idealSheaf) ≅
        idealSheafModule E.idealSheaf,
      e.hom ≫ idealSheafModuleι E.idealSheaf = nativeCartierPullbackInclusion f D := by
  let eP a := nativeModulePullbackLocalLineIso f
    (idealSheafModule D.idealSheaf) (U a) (eD a)
  let F a := eP a ≪≫ (eE a).symm
  letI : Mono (idealSheafModuleι E.idealSheaf) := by
    change Mono (sheafConcreteKernelι
      (schemeStructureModuleMap E.idealSheaf.subschemeι))
    infer_instance
  apply nativeOverCoverSectionFactorization_of_mono (fun a => f ⁻¹ᵁ U a)
    (fun x => cover (f x)) (idealSheafModuleι E.idealSheaf)
    (nativeCartierPullbackInclusion f D) F
  intro a
  have hc := nativeOverUnitEndomorphismCoefficient_injective (f ⁻¹ᵁ U a)
    (hcoeff a)
  apply (cancel_epi (eP a).inv).mp
  simpa only [F, Iso.trans_hom, Iso.symm_hom, ← Category.assoc,
    Iso.inv_hom_id, Category.id_comp] using hc.symm

end Ladic
