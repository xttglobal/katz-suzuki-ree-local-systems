/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ExactPrecompDerivedResolution
public import Mathlib.CategoryTheory.Abelian.Exact

/-! Composition coherence of the exact direct-image derived comparison.
Mapped resolutions are compared by the identity cochain map and native
resolution naturality. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory Limits
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {C D E B : Type*} [Category* C] [Category* D] [Category* E] [Category* B]
  [Abelian C] [Abelian D] [Abelian E] [Abelian B]
  [HasInjectiveResolutions C] [HasInjectiveResolutions D] [HasInjectiveResolutions E]
  (F : C ⥤ D) (P : D ⥤ E) (G : E ⥤ B)
  [F.Additive] [P.Additive] [G.Additive]
  [F.PreservesHomology] [P.PreservesHomology]
  [F.PreservesInjectiveObjects] [P.PreservesInjectiveObjects]

instance exactPrecomp_preservesHomology_comp : (F ⋙ P).PreservesHomology :=
  Functor.preservesHomology_of_map_exact (F ⋙ P) (fun S hS => by
    simpa only [ShortComplex.map_comp] using (hS.map F).map P)

theorem mapInjectiveResolution_comp_isoRightDerivedObj_hom
    {X : C} (I : InjectiveResolution X) (degree : ℕ) :
    ((mapInjectiveResolution P (mapInjectiveResolution F I)).isoRightDerivedObj G degree).hom =
      ((mapInjectiveResolution (F ⋙ P) I).isoRightDerivedObj G degree).hom := by
  let J := mapInjectiveResolution P (mapInjectiveResolution F I)
  let K := mapInjectiveResolution (F ⋙ P) I
  let φ : J.cocomplex ⟶ K.cocomplex := by
    dsimp only [J, K, mapInjectiveResolution, Functor.mapHomologicalComplex]
    exact 𝟙 _
  have h₀ : J.ι.f 0 ≫ φ.f 0 = (𝟙 _) ≫ K.ι.f 0 := by
    simp only [φ, id_eq, J, K, mapInjectiveResolution_ι_f_zero, HomologicalComplex.id_f,
      Category.comp_id, Category.id_comp, Functor.comp_map]
    exact CategoryTheory.Category.comp_id _
  have h := InjectiveResolution.isoRightDerivedObj_hom_naturality
    (𝟙 (P.obj (F.obj X))) J K φ h₀ G degree
  let H := G.mapHomologicalComplex (ComplexShape.up ℕ) ⋙
    HomologicalComplex.homologyFunctor B (ComplexShape.up ℕ) degree
  have hφ : H.map φ =
      (𝟙 (H.obj J.cocomplex) : H.obj J.cocomplex ⟶ H.obj K.cocomplex) := by
    change H.map (𝟙 ((P.mapHomologicalComplex (ComplexShape.up ℕ)).obj
      ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex))) = 𝟙 _
    exact H.map_id _
  change (G.rightDerived degree).map (𝟙 _) ≫ (K.isoRightDerivedObj G degree).hom =
    (J.isoRightDerivedObj G degree).hom ≫ H.map φ at h
  rw [(G.rightDerived degree).map_id, Category.id_comp, hφ] at h
  exact (CategoryTheory.Category.comp_id _).symm.trans h.symm

theorem exactPrecompRightDerivedIso_comp_hom_app (X : C) (degree : ℕ) :
    (exactPrecompRightDerivedIso P G degree).hom.app (F.obj X) ≫
        (exactPrecompRightDerivedIso F (P ⋙ G) degree).hom.app X =
      (exactPrecompRightDerivedIso (F ⋙ P) G degree).hom.app X := by
  let I := injectiveResolution X
  rw [exactPrecompRightDerivedIso_hom_app_resolution P G (mapInjectiveResolution F I),
    exactPrecompRightDerivedIso_hom_app_resolution F (P ⋙ G) I,
    exactPrecompRightDerivedIso_hom_app_resolution (F ⋙ P) G I]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [mapInjectiveResolution_comp_isoRightDerivedObj_hom F P G I degree]
  rfl

end Ladic
