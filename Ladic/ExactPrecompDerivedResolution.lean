/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.InjectiveResolutionMap

/-! Compute the exact-precomposition comparison using any injective
resolution. Resolution morphism naturality proves independence from the
chosen resolution. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory Limits
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [Abelian C] [Abelian D] [Abelian E]
  [HasInjectiveResolutions C] [HasInjectiveResolutions D]
  (F : C ⥤ D) [F.Additive] [F.PreservesHomology] [F.PreservesInjectiveObjects]
  (G : D ⥤ E) [G.Additive]

theorem exactPrecompRightDerivedIso_hom_app_resolution
    {X : C} (I : InjectiveResolution X) (degree : ℕ) :
    (exactPrecompRightDerivedIso F G degree).hom.app X =
      ((mapInjectiveResolution F I).isoRightDerivedObj G degree).hom ≫
        (I.isoRightDerivedObj (F ⋙ G) degree).inv := by
  let J := injectiveResolution X
  let φ := InjectiveResolution.desc (𝟙 X) I J
  have hφ : J.ι.f 0 ≫ φ.f 0 = (𝟙 X) ≫ I.ι.f 0 := by
    simpa only [HomologicalComplex.comp_f, CochainComplex.single₀_map_f_zero] using
      congrArg (fun k => k.f 0) (InjectiveResolution.desc_commutes (𝟙 X) I J)
  have hFφ : (mapInjectiveResolution F J).ι.f 0 ≫
      ((F.mapHomologicalComplex _).map φ).f 0 =
        F.map (𝟙 X) ≫ (mapInjectiveResolution F I).ι.f 0 := by
    simpa only [mapInjectiveResolution_ι_f_zero, Functor.mapHomologicalComplex_map_f,
      Functor.map_comp] using congrArg F.map hφ
  have hG := InjectiveResolution.isoRightDerivedObj_hom_naturality
    (F.map (𝟙 X)) (mapInjectiveResolution F J) (mapInjectiveResolution F I)
    ((F.mapHomologicalComplex _).map φ) hFφ G degree
  have hFG := InjectiveResolution.isoRightDerivedObj_hom_naturality (𝟙 X) J I φ hφ
    (F ⋙ G) degree
  dsimp only [mapInjectiveResolution, Functor.mapHomologicalComplex] at hG ⊢
  simp only [CategoryTheory.Functor.map_id, Category.id_comp] at hG hFG
  apply (cancel_mono (I.isoRightDerivedObj (F ⋙ G) degree).hom).mp
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  dsimp only [exactPrecompRightDerivedIso, exactPrecompRightDerivedObjIso,
    NatIso.ofComponents_hom_app, Iso.trans_hom, Iso.symm_hom]
  rw [hFG]
  dsimp only [J, mapInjectiveResolution, Functor.mapHomologicalComplex] at hG ⊢
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  exact hG.symm

end Ladic
