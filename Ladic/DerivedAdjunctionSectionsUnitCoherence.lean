/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.ExactPrecompDerivedNaturality
import Ladic.ExactPrecompDerivedComposition
import Ladic.ExactPrecompDerivedPostNaturality

/-! The ordinary adjunction unit followed by direct-image sections gives
its derived unit map. This is proved on the same injective resolutions,
without using represented module-unit Ext coordinates. -/
noncomputable section
namespace Ladic
open CategoryTheory Limits
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

private theorem exactPrecompIdentity_hom
    {C E : Type*} [Category* C] [Category* E] [Abelian C] [Abelian E]
    [HasInjectiveResolutions C] (S : C ⥤ E) [S.Additive]
    (n : ℕ) (A : C) :
    (exactPrecompRightDerivedIso (𝟭 C) S n).hom.app A =
      𝟙 ((S.rightDerived n).obj A) := by
  let I := injectiveResolution A
  let J := mapInjectiveResolution (𝟭 C) I
  let φ : J.cocomplex ⟶ I.cocomplex :=
    (Functor.mapHomologicalComplexIdIso C (ComplexShape.up ℕ)).hom.app I.cocomplex
  have hφ : J.ι.f 0 ≫ φ.f 0 = (𝟙 A) ≫ I.ι.f 0 := by
    have hι : J.ι.f 0 = I.ι.f 0 :=
      mapInjectiveResolution_ι_f_zero (𝟭 C) I
    have h₀ : φ.f 0 = 𝟙 (I.cocomplex.X 0) := rfl
    exact (congrArg₂ (fun f g => f ≫ g) hι h₀).trans
      ((Category.comp_id _).trans (Category.id_comp _).symm)
  have hmap : (S.mapHomologicalComplex (ComplexShape.up ℕ)).map φ =
      𝟙 ((S.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex) := by
    ext i
    change S.map (𝟙 (I.cocomplex.X i)) = 𝟙 _
    exact S.map_id _
  have h := InjectiveResolution.isoRightDerivedObj_hom_naturality
    (𝟙 A) J I φ hφ S n
  rw [(S.rightDerived n).map_id, Category.id_comp] at h
  change (I.isoRightDerivedObj S n).hom =
    (J.isoRightDerivedObj S n).hom ≫
      (HomologicalComplex.homologyFunctor E (ComplexShape.up ℕ) n).map
        ((S.mapHomologicalComplex (ComplexShape.up ℕ)).map φ) at h
  let H := HomologicalComplex.homologyFunctor E (ComplexShape.up ℕ) n
  have hm : H.map ((S.mapHomologicalComplex (ComplexShape.up ℕ)).map φ) =
      𝟙 (H.obj ((S.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex)) :=
    (congrArg H.map hmap).trans
      (H.map_id ((S.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex))
  have hh : (I.isoRightDerivedObj S n).hom = (J.isoRightDerivedObj S n).hom :=
    h.trans ((congrArg (fun z => (J.isoRightDerivedObj S n).hom ≫ z) hm).trans
      (Category.comp_id _))
  dsimp only [exactPrecompRightDerivedIso, NatIso.ofComponents_hom_app,
    exactPrecompRightDerivedObjIso, Iso.trans_hom, Iso.symm_hom]
  change (J.isoRightDerivedObj S n).hom ≫ (I.isoRightDerivedObj S n).inv = 𝟙 _
  rw [← hh]
  exact (I.isoRightDerivedObj S n).hom_inv_id

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [Abelian C] [Abelian D] [Abelian E]
  [HasInjectiveResolutions C] [HasInjectiveResolutions D]
  (L : C ⥤ D) (P : D ⥤ C)
  [L.Additive] [P.Additive]
  [L.PreservesHomology] [P.PreservesHomology]
  [L.PreservesInjectiveObjects] [P.PreservesInjectiveObjects]
  (adj : L ⊣ P) (S : C ⥤ E) (T : D ⥤ E)
  [S.Additive] [T.Additive] (ζ : P ⋙ S ≅ T)

/-- The map is the ordinary adjunction unit evaluated through the
original direct-image section isomorphism, before deriving anything. -/
def adjunctionUnitSectionsMap : S ⟶ L ⋙ T :=
  Functor.whiskerRight adj.unit S ≫ Functor.whiskerLeft L ζ.hom

/-- Exact precomposition identifies the derived ordinary unit map with
the original cohomology map of the adjunction unit and direct-image
section comparison. No action or cohomology compatibility is an input. -/
theorem adjunctionUnitSectionsMap_derived
    (n : ℕ) (A : C) :
    ((adjunctionUnitSectionsMap L P adj S T ζ).rightDerived n).app A ≫
        (exactPrecompRightDerivedIso L T n).inv.app A =
      (S.rightDerived n).map (adj.unit.app A) ≫
        (exactPrecompRightDerivedIso P S n).hom.app (L.obj A) ≫
        (ζ.hom.rightDerived n).app (L.obj A) := by
  have hn₀ := exactPrecompRightDerivedIso_naturality_functor
    (𝟭 C) (L ⋙ P) S adj.unit n A
  have hn : (S.rightDerived n).map (adj.unit.app A) ≫
      (exactPrecompRightDerivedIso (L ⋙ P) S n).hom.app A =
      ((Functor.whiskerRight adj.unit S).rightDerived n).app A :=
    hn₀.trans ((congrArg (fun z => z ≫
      ((Functor.whiskerRight adj.unit S).rightDerived n).app A)
        (exactPrecompIdentity_hom S n A)).trans (Category.id_comp _))
  have hp := exactPrecompRightDerivedIso_comp_hom_app L P S A n
  have hz := exactPrecompRightDerivedIso_naturality_post L (P ⋙ S) T ζ.hom n A
  have h : ((adjunctionUnitSectionsMap L P adj S T ζ).rightDerived n).app A =
      (S.rightDerived n).map (adj.unit.app A) ≫
        (exactPrecompRightDerivedIso P S n).hom.app (L.obj A) ≫
        (ζ.hom.rightDerived n).app (L.obj A) ≫
        (exactPrecompRightDerivedIso L T n).hom.app A := by
    calc
      _ = ((Functor.whiskerRight adj.unit S).rightDerived n).app A ≫
          ((Functor.whiskerLeft L ζ.hom).rightDerived n).app A := by
        simp only [adjunctionUnitSectionsMap, NatTrans.rightDerived_comp, NatTrans.comp_app]
      _ = ((S.rightDerived n).map (adj.unit.app A) ≫
          (exactPrecompRightDerivedIso (L ⋙ P) S n).hom.app A) ≫
          ((Functor.whiskerLeft L ζ.hom).rightDerived n).app A :=
        congrArg (fun z => z ≫
          ((Functor.whiskerLeft L ζ.hom).rightDerived n).app A) hn.symm
      _ = ((S.rightDerived n).map (adj.unit.app A) ≫
          ((exactPrecompRightDerivedIso P S n).hom.app (L.obj A) ≫
            (exactPrecompRightDerivedIso L (P ⋙ S) n).hom.app A)) ≫
          ((Functor.whiskerLeft L ζ.hom).rightDerived n).app A :=
        congrArg (fun z => ((S.rightDerived n).map (adj.unit.app A) ≫ z) ≫
          ((Functor.whiskerLeft L ζ.hom).rightDerived n).app A) hp.symm
      _ = _ := by
        simpa only [Category.assoc] using congrArg
          (fun z => (S.rightDerived n).map (adj.unit.app A) ≫
            (exactPrecompRightDerivedIso P S n).hom.app (L.obj A) ≫ z) hz.symm
  have hc := congrArg (fun z => z ≫
    (exactPrecompRightDerivedIso L T n).inv.app A) h
  let r : (S.rightDerived n).obj A ⟶ (L ⋙ T.rightDerived n).obj A :=
    (S.rightDerived n).map (adj.unit.app A) ≫
      (exactPrecompRightDerivedIso P S n).hom.app (L.obj A) ≫
      (ζ.hom.rightDerived n).app (L.obj A)
  have hc' : ((adjunctionUnitSectionsMap L P adj S T ζ).rightDerived n).app A ≫
      (exactPrecompRightDerivedIso L T n).inv.app A =
      r ≫ ((exactPrecompRightDerivedIso L T n).hom.app A ≫
        (exactPrecompRightDerivedIso L T n).inv.app A) := by
    simpa only [r, Category.assoc] using hc
  have he : (exactPrecompRightDerivedIso L T n).hom.app A ≫
      (exactPrecompRightDerivedIso L T n).inv.app A =
      𝟙 ((L ⋙ T.rightDerived n).obj A) :=
    (exactPrecompRightDerivedIso L T n).hom_inv_id_app A
  exact hc'.trans ((congrArg (fun z => r ≫ z) he).trans (Category.comp_id r))

end Ladic
