/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.RightDerivedExactPrePostcompCoherence

/-! The coefficient-forget comparison is assembled from its three
comparison Isos and computed on any injective resolution. The ordinary
comparison is an Iso of functors. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory Limits HomologicalComplex
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  [HasInjectiveResolutions A] [HasInjectiveResolutions B]
  (U : A ⥤ B) [U.Additive] [U.PreservesHomology] [U.PreservesInjectiveObjects]
  (G : A ⥤ C) [G.Additive] (S : B ⥤ D) [S.Additive]
  (V : C ⥤ D) [V.Additive] [V.PreservesHomology]
  (e : G ⋙ V ≅ U ⋙ S)

def derivedCoefficientForgetComparison (n : ℕ) :
    G.rightDerived n ⋙ V ≅ U ⋙ S.rightDerived n :=
  (rightDerivedExactPostcompIso G V n).symm ≪≫
    rightDerivedNatIso _ e n ≪≫ (exactPrecompRightDerivedIso U S n).symm

theorem derivedCoefficientForgetComparison_hom_app_resolution
    {X : A} (I : InjectiveResolution X) (n : ℕ) :
    (derivedCoefficientForgetComparison U G S V e n).hom.app X =
      V.map (I.isoRightDerivedObj G n).hom ≫
        ((exactFunctorHomologyIso V n).app
          ((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex)).inv ≫
        homologyMap ((e.hom.mapHomologicalComplex (ComplexShape.up ℕ)).app
          I.cocomplex) n ≫
        ((mapInjectiveResolution U I).isoRightDerivedObj S n).inv := by
  have hp : (rightDerivedExactPostcompIso G V n).app X =
      I.isoRightDerivedObj (G ⋙ V) n ≪≫
        (exactFunctorHomologyIso V n).app
          ((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex) ≪≫
        V.mapIso (I.isoRightDerivedObj G n).symm := by
    apply Iso.ext
    exact rightDerivedExactPostcompIso_hom_app_resolution G V I n
  have hpinv : (rightDerivedExactPostcompIso G V n).inv.app X =
      V.map (I.isoRightDerivedObj G n).hom ≫
        ((exactFunctorHomologyIso V n).app
          ((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex)).inv ≫
        (I.isoRightDerivedObj (G ⋙ V) n).inv := by
    change ((rightDerivedExactPostcompIso G V n).app X).inv = _
    rw [hp]
    simp only [Iso.trans_inv, Functor.mapIso_inv, Iso.symm_inv, Category.assoc]
  have hq : (exactPrecompRightDerivedIso U S n).app X =
      (mapInjectiveResolution U I).isoRightDerivedObj S n ≪≫
        (I.isoRightDerivedObj (U ⋙ S) n).symm := by
    apply Iso.ext
    exact exactPrecompRightDerivedIso_hom_app_resolution U S I n
  have hqinv : (exactPrecompRightDerivedIso U S n).inv.app X =
      (I.isoRightDerivedObj (U ⋙ S) n).hom ≫
        ((mapInjectiveResolution U I).isoRightDerivedObj S n).inv := by
    change ((exactPrecompRightDerivedIso U S n).app X).inv = _
    rw [hq]
    rfl
  have he : (e.hom.rightDerived n).app X =
      (I.isoRightDerivedObj (G ⋙ V) n).hom ≫
        homologyMap ((e.hom.mapHomologicalComplex (ComplexShape.up ℕ)).app
          I.cocomplex) n ≫ (I.isoRightDerivedObj (U ⋙ S) n).inv :=
    InjectiveResolution.rightDerived_app_eq e.hom I n
  change (rightDerivedExactPostcompIso G V n).inv.app X ≫
      (e.hom.rightDerived n).app X ≫
      (exactPrecompRightDerivedIso U S n).inv.app X = _
  rw [hpinv, he, hqinv]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

end Ladic
