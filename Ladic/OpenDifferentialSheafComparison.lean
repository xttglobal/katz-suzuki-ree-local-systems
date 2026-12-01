/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.OpenDifferentialPresheafComparison
public import Ladic.NativeDifferentialUniversal
public import Ladic.OpenAffineChartConstants
public import Ladic.AffineDifferentialSheafComparison

/-! Differential sheaves restrict canonically along open immersions,
including their universal derivatives. -/
@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory AlgebraicGeometry Opposite
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]
  (K : Type u) [CommRing K] (k : K →+* Γ(Y, ⊤))

def nativeDifferentialOpenIso :
    nativeDifferentialModuleSheaf X K (openImmersionDifferentialConstants f K k) ≅
      (Scheme.Modules.restrictFunctor f).obj (nativeDifferentialModuleSheaf Y K k) :=
  (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).mapIso
    (openDifferentialPresheafIso f K k).symm ≪≫
      openModuleSheafificationRestrictionIso f (nativeDifferentialPresheaf Y K k)

theorem nativeDifferentialOpenIso_presheaf_factor :
    PresheafOfModules.sheafificationHomEquiv (𝟙 X.ringCatSheaf.obj)
      (nativeDifferentialOpenIso f K k).hom =
    (openDifferentialPresheafIso f K k).inv ≫
      (openModulePresheafRestriction f).map
        ((PresheafOfModules.sheafificationAdjunction (𝟙 Y.ringCatSheaf.obj)).unit.app
          (nativeDifferentialPresheaf Y K k)) := by
  let adj := PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)
  change adj.homEquiv _ _
    ((PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).map
      (openDifferentialPresheafIso f K k).inv ≫
        openModuleSheafificationRestrictionMap f (nativeDifferentialPresheaf Y K k)) = _
  rw [adj.homEquiv_naturality_left]
  change _ ≫ (PresheafOfModules.sheafificationHomEquiv (𝟙 X.ringCatSheaf.obj))
    ((PresheafOfModules.sheafificationHomEquiv (𝟙 X.ringCatSheaf.obj)).symm _) = _
  rw [Equiv.apply_symm_apply]

theorem openDifferentialPresheafIso_inv_app (U : X.Opens) :
    (openDifferentialPresheafIso f K k).inv.app (.op U) =
      (openDifferentialSectionIso f K k U).inv := rfl

theorem nativeDifferentialOpenIso_d (U : X.Opens) (a : Γ(X, U)) :
    (Scheme.Modules.Hom.app (nativeDifferentialOpenIso f K k).hom U)
      ((nativeDifferentialSheafDerivation X K
        (openImmersionDifferentialConstants f K k)).d (X := .op U) a) =
      (nativeDifferentialSheafDerivation Y K k).d (X := .op (f ''ᵁ U))
        ((f.appIso U).inv a) := by
  have hd := congrArg (fun d => d.d (X := .op U) a)
    (nativeDifferentialSheafHomEquiv_eq_postcomp X K
      (openImmersionDifferentialConstants f K k) _ (nativeDifferentialOpenIso f K k).hom)
  have hf := congrArg (fun j => j.app (.op U))
    (nativeDifferentialOpenIso_presheaf_factor f K k)
  have hv := congrArg (fun j => j (CommRingCat.KaehlerDifferential.d a)) hf
  simp only [PresheafOfModules.comp_app, ModuleCat.comp_apply] at hv
  rw [openDifferentialPresheafIso_inv_app] at hv
  rw [openDifferentialSectionIso_inv_d] at hv
  have hu := (PresheafOfModules.sheafificationAdjunction
    (𝟙 Y.ringCatSheaf.obj)).homEquiv_unit (f := 𝟙
      (nativeDifferentialModuleSheaf Y K k))
  change _ = ((PresheafOfModules.sheafificationHomEquiv (𝟙 Y.ringCatSheaf.obj))
      (𝟙 (nativeDifferentialModuleSheaf Y K k))).app (.op (f ''ᵁ U))
        (CommRingCat.KaehlerDifferential.d ((f.appIso U).inv a))
  exact hd.symm.trans (hv.trans (congrArg (fun j => j.app (.op (f ''ᵁ U))
    (CommRingCat.KaehlerDifferential.d ((f.appIso U).inv a))) hu.symm))

variable {A B : CommRingCat.{u}} {Z : Scheme.{u}}

theorem openAffineDifferentialConstants (g : Spec A ⟶ Z) [IsOpenImmersion g]
    (p : Z ⟶ Spec B) (r : B ⟶ A) (w : g ≫ p = Spec.map r) :
    openImmersionDifferentialConstants g B (schemeGlobalConstants p) =
      affineDifferentialConstants r := by
  change ((Scheme.ΓSpecIso B).inv ≫ p.appTop ≫ g.appTop).hom =
    (r ≫ (Scheme.ΓSpecIso A).inv).hom
  rw [← Scheme.Hom.comp_appTop, w, ← Scheme.ΓSpecIso_inv_naturality]

end Ladic
