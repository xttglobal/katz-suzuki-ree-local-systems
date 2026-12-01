/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.RightDerivedExactPostcomp
public import Ladic.ExactPrecompDerivedResolution

/-! Exact precomposition and exact postcomposition comparisons commute.
The proof first computes the postcomposition map on an arbitrary
injective resolution. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory Limits HomologicalComplex
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

section Resolution
variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [Abelian C] [Abelian D] [Abelian E] [HasInjectiveResolutions C]
  (G : C ⥤ D) [G.Additive] (V : D ⥤ E) [V.Additive] [V.PreservesHomology]

theorem rightDerivedExactPostcompIso_hom_app_resolution
    {X : C} (I : InjectiveResolution X) (n : ℕ) :
    (rightDerivedExactPostcompIso G V n).hom.app X =
      (I.isoRightDerivedObj (G ⋙ V) n).hom ≫
        (exactFunctorHomologyIso V n).hom.app
          ((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex) ≫
        V.map (I.isoRightDerivedObj G n).inv := by
  let J := injectiveResolution X
  let φ := InjectiveResolution.desc (𝟙 X) I J
  have hφ : J.ι.f 0 ≫ φ.f 0 = (𝟙 X) ≫ I.ι.f 0 := by
    simpa only [HomologicalComplex.comp_f, CochainComplex.single₀_map_f_zero] using
      congrArg (fun k => k.f 0) (InjectiveResolution.desc_commutes (𝟙 X) I J)
  let ψ := (G.mapHomologicalComplex (ComplexShape.up ℕ)).map φ
  have hGV : (J.isoRightDerivedObj (G ⋙ V) n).hom ≫
      homologyMap ((V.mapHomologicalComplex (ComplexShape.up ℕ)).map ψ) n =
        (I.isoRightDerivedObj (G ⋙ V) n).hom := by
    have h := InjectiveResolution.isoRightDerivedObj_hom_naturality
      (𝟙 X) J I φ hφ (G ⋙ V) n
    simp only [CategoryTheory.Functor.map_id, Category.id_comp] at h
    dsimp only [Functor.comp_map, HomologicalComplex.homologyFunctor,
      Functor.mapHomologicalComplex, Functor.comp, ψ] at h ⊢
    exact h.symm
  have hG : (J.isoRightDerivedObj G n).inv =
      homologyMap ψ n ≫ (I.isoRightDerivedObj G n).inv := by
    have h := InjectiveResolution.isoRightDerivedObj_inv_naturality
      (𝟙 X) J I φ hφ G n
    simp only [CategoryTheory.Functor.map_id, Category.comp_id] at h
    dsimp only [Functor.comp_map, HomologicalComplex.homologyFunctor, ψ] at h ⊢
    exact h
  have hq : homologyMap ((V.mapHomologicalComplex (ComplexShape.up ℕ)).map ψ) n ≫
      (exactFunctorHomologyIso V n).hom.app
        ((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex) =
      (exactFunctorHomologyIso V n).hom.app
        ((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj J.cocomplex) ≫
          V.map (homologyMap ψ n) :=
    (exactFunctorHomologyIso V n).hom.naturality ψ
  change (J.isoRightDerivedObj (G ⋙ V) n).hom ≫
      (exactFunctorHomologyIso V n).hom.app
        ((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj J.cocomplex) ≫
      V.map (J.isoRightDerivedObj G n).inv = _
  rw [hG, V.map_comp]
  calc
    _ = (J.isoRightDerivedObj (G ⋙ V) n).hom ≫
        homologyMap ((V.mapHomologicalComplex (ComplexShape.up ℕ)).map ψ) n ≫
        (exactFunctorHomologyIso V n).hom.app
          ((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex) ≫
        V.map (I.isoRightDerivedObj G n).inv := by
      simpa only [Category.assoc] using congrArg
        (fun q => (J.isoRightDerivedObj (G ⋙ V) n).hom ≫ q ≫
          V.map (I.isoRightDerivedObj G n).inv) hq.symm
    _ = _ := by
      simpa only [Category.assoc] using congrArg
        (fun q => q ≫ (exactFunctorHomologyIso V n).hom.app
          ((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex) ≫
          V.map (I.isoRightDerivedObj G n).inv) hGV
end Resolution

section PrePost
variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  [HasInjectiveResolutions A] [HasInjectiveResolutions B]
  (F : A ⥤ B) [F.Additive] [F.PreservesHomology] [F.PreservesInjectiveObjects]
  (G : B ⥤ C) [G.Additive] (V : C ⥤ D) [V.Additive] [V.PreservesHomology]

theorem exactPrecompRightDerivedIso_exactPostcomp
    (n : ℕ) (X : A) :
    (exactPrecompRightDerivedIso F (G ⋙ V) n).hom.app X ≫
        (rightDerivedExactPostcompIso (F ⋙ G) V n).hom.app X =
      (rightDerivedExactPostcompIso G V n).hom.app (F.obj X) ≫
        V.map ((exactPrecompRightDerivedIso F G n).hom.app X) := by
  let I := injectiveResolution X
  rw [exactPrecompRightDerivedIso_hom_app_resolution F (G ⋙ V) I n,
    exactPrecompRightDerivedIso_hom_app_resolution F G I n,
    rightDerivedExactPostcompIso_hom_app_resolution (F ⋙ G) V I n,
    rightDerivedExactPostcompIso_hom_app_resolution G V (mapInjectiveResolution F I) n]
  dsimp only [Functor.comp, mapInjectiveResolution, Functor.mapHomologicalComplex]
  simp only [Functor.map_comp, Category.assoc, Iso.inv_hom_id_assoc,
    Iso.map_inv_hom_id_assoc]

end PrePost
end Ladic
