/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.AffineDifferentialLocalization
public import Ladic.AffineLocalizedSheafComparison
public import Ladic.NativeDifferentialUniversal

/-! The constant-relative differential sheaf on Spec R is canonically
the tilde sheaf of the ring differentials. No localization hypothesis is
left over: the basic-open maps supply the proof. -/
@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory AlgebraicGeometry Opposite
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {K R : CommRingCat.{u}} (k : K ⟶ R)

def affineDifferentialSheafIso :
    nativeDifferentialModuleSheaf (Spec R) K (affineDifferentialConstants k) ≅
      tilde (CommRingCat.KaehlerDifferential k) :=
  affineLocalizedSheafIso (affineDifferentialPresheaf k)
    (CommRingCat.KaehlerDifferential k) (affineDifferentialGlobalMap k)
      (affineDifferentialSectionMap_localized k)

def affineDifferentialSheafGlobalMap :
    CommRingCat.KaehlerDifferential k ⟶ moduleSpecΓFunctor.obj
      (nativeDifferentialModuleSheaf (Spec R) K (affineDifferentialConstants k)) :=
  affineLocalizedSheafHomEquiv (affineDifferentialPresheaf k)
    (CommRingCat.KaehlerDifferential k) (affineDifferentialGlobalMap k)
      (affineDifferentialSectionMap_localized k) _ (𝟙 _)

theorem affineDifferentialSheafGlobalMap_comparison :
    affineDifferentialSheafGlobalMap k ≫
      moduleSpecΓFunctor.map (affineDifferentialSheafIso k).hom =
        (tilde.isoTop (CommRingCat.KaehlerDifferential k)).hom := by
  have h := affineLocalizedSheafHomEquiv_naturality
    (affineDifferentialPresheaf k) (CommRingCat.KaehlerDifferential k)
    (affineDifferentialGlobalMap k) (affineDifferentialSectionMap_localized k)
    _ _ (𝟙 _) (affineDifferentialSheafIso k).hom
  simp only [Category.id_comp] at h
  exact h.symm.trans (affineLocalizedSheafIso_coefficient
    (affineDifferentialPresheaf k) (CommRingCat.KaehlerDifferential k)
    (affineDifferentialGlobalMap k) (affineDifferentialSectionMap_localized k))

def affineDifferentialSheafGlobalIso :
    CommRingCat.KaehlerDifferential k ≅ moduleSpecΓFunctor.obj
      (nativeDifferentialModuleSheaf (Spec R) K (affineDifferentialConstants k)) :=
  tilde.isoTop (CommRingCat.KaehlerDifferential k) ≪≫
    (moduleSpecΓFunctor.mapIso (affineDifferentialSheafIso k)).symm

theorem affineDifferentialSheafGlobalMap_eq_iso :
    affineDifferentialSheafGlobalMap k = (affineDifferentialSheafGlobalIso k).hom := by
  apply (cancel_mono (moduleSpecΓFunctor.map (affineDifferentialSheafIso k).hom)).mp
  rw [affineDifferentialSheafGlobalMap_comparison]
  simp only [affineDifferentialSheafGlobalIso, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_inv, Category.assoc, ← Functor.map_comp, Iso.inv_hom_id]
  exact (congrArg (fun j => (tilde.isoTop (CommRingCat.KaehlerDifferential k)).hom ≫ j)
    (moduleSpecΓFunctor.map_id (tilde (CommRingCat.KaehlerDifferential k)))).trans
      (Category.comp_id _)|>.symm

theorem affineDifferentialSheafGlobalIso_d (a : R) :
    (affineDifferentialSheafGlobalIso k).hom (CommRingCat.KaehlerDifferential.d a) =
      (nativeDifferentialSheafDerivation (Spec R) K (affineDifferentialConstants k)).d
        (X := .op ⊤) (algebraMap R Γ(Spec R, ⊤) a) := by
  rw [← affineDifferentialSheafGlobalMap_eq_iso]
  change (affineModulePresheafCoefficientsMap
    (PresheafOfModules.sheafificationHomEquiv (𝟙 (Spec R).ringCatSheaf.obj) (𝟙 _))).app
      (.op ⊤) (affineDifferentialSectionMap k ⊤ (CommRingCat.KaehlerDifferential.d a)) = _
  rw [affineDifferentialSectionMap_d]
  rfl

theorem affineDifferentialSheafIso_d (U : (Spec R).Opens) (a : R) :
    ((modulesSpecToSheaf.map (affineDifferentialSheafIso k).hom).hom.app (.op U))
      ((nativeDifferentialSheafDerivation (Spec R) K (affineDifferentialConstants k)).d
        (X := .op U) (algebraMap R Γ(Spec R, U) a)) =
      tilde.toOpen (CommRingCat.KaehlerDifferential k) U
        (CommRingCat.KaehlerDifferential.d a) := by
  let f := PresheafOfModules.sheafificationHomEquiv
    (𝟙 (Spec R).ringCatSheaf.obj) (affineDifferentialSheafIso k).hom
  have h := congrArg (fun j => j.app (.op U))
    (affineCoefficientHom_top_factor (affineDifferentialPresheaf k)
      (CommRingCat.KaehlerDifferential k) (affineDifferentialGlobalMap k)
      (tilde (CommRingCat.KaehlerDifferential k)) (affineModulePresheafCoefficientsMap f))
  change affineDifferentialSectionMap k U ≫
    (affineModulePresheafCoefficientsMap f).app (.op U) =
      affineLocalizedSheafHomEquiv (affineDifferentialPresheaf k)
        (CommRingCat.KaehlerDifferential k) (affineDifferentialGlobalMap k)
        (affineDifferentialSectionMap_localized k) _ (affineDifferentialSheafIso k).hom ≫
          (modulesSpecToSheaf.obj (tilde (CommRingCat.KaehlerDifferential k))).obj.map
            (homOfLE le_top).op at h
  erw [affineLocalizedSheafIso_coefficient] at h
  change affineDifferentialSectionMap k U ≫
    (affineModulePresheafCoefficientsMap f).app (.op U) =
      tilde.toOpen (CommRingCat.KaehlerDifferential k) ⊤ ≫ _ at h
  rw [tilde.toOpen_res] at h
  have hv := congrArg (fun j => j (CommRingCat.KaehlerDifferential.d a)) h
  simp only [ModuleCat.comp_apply, affineDifferentialSectionMap_d] at hv
  have hd := congrArg (fun d => d.d (X := .op U) (algebraMap R Γ(Spec R, U) a))
    (nativeDifferentialSheafHomEquiv_eq_postcomp (Spec R) K
      (affineDifferentialConstants k) _ (affineDifferentialSheafIso k).hom)
  exact hd.symm.trans hv

end Ladic
