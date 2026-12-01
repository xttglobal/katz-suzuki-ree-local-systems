/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.RightDerivedExactPostcomp

/-! Naturality of the exact postcomposition comparison in the functor
being derived. Every map is computed on the same injective resolution. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory Limits HomologicalComplex
variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [Abelian C] [Abelian D] [Abelian E] [HasInjectiveResolutions C]
  (F G : C ⥤ D) [F.Additive] [G.Additive]
  (V : D ⥤ E) [V.Additive] [V.PreservesHomology]
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem rightDerivedExactPostcompIso_naturality
    (α : F ⟶ G) (n : ℕ) (X : C) :
    ((Functor.whiskerRight α V).rightDerived n).app X ≫
        (rightDerivedExactPostcompIso G V n).hom.app X =
      (rightDerivedExactPostcompIso F V n).hom.app X ≫
        V.map ((α.rightDerived n).app X) := by
  let I := injectiveResolution X
  let φ := (α.mapHomologicalComplex (ComplexShape.up ℕ)).app I.cocomplex
  let φV := (V.mapHomologicalComplex (ComplexShape.up ℕ)).map φ
  have hα : (α.rightDerived n).app X =
      (I.isoRightDerivedObj F n).hom ≫ homologyMap φ n ≫
        (I.isoRightDerivedObj G n).inv :=
    InjectiveResolution.rightDerived_app_eq α I n
  have hαV : ((Functor.whiskerRight α V).rightDerived n).app X =
      (I.isoRightDerivedObj (F ⋙ V) n).hom ≫ homologyMap φV n ≫
        (I.isoRightDerivedObj (G ⋙ V) n).inv :=
    InjectiveResolution.rightDerived_app_eq (Functor.whiskerRight α V) I n
  have hq : homologyMap φV n ≫
      (exactFunctorHomologyIso V n).hom.app
        ((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex) =
      (exactFunctorHomologyIso V n).hom.app
        ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex) ≫
          V.map (homologyMap φ n) :=
    (exactFunctorHomologyIso V n).hom.naturality φ
  change ((Functor.whiskerRight α V).rightDerived n).app X ≫
      ((I.isoRightDerivedObj (G ⋙ V) n).hom ≫
        (exactFunctorHomologyIso V n).hom.app
          ((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex) ≫
        V.map (I.isoRightDerivedObj G n).inv) =
    ((I.isoRightDerivedObj (F ⋙ V) n).hom ≫
      (exactFunctorHomologyIso V n).hom.app
        ((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex) ≫
      V.map (I.isoRightDerivedObj F n).inv) ≫
        V.map ((α.rightDerived n).app X)
  rw [hα, hαV]
  simp only [Functor.map_comp, Category.assoc, Iso.inv_hom_id_assoc,
    Iso.map_inv_hom_id_assoc]
  simpa only [Category.assoc] using congrArg
    (fun q => (I.isoRightDerivedObj (F ⋙ V) n).hom ≫ q ≫
      V.map (I.isoRightDerivedObj G n).inv) hq

end Ladic
