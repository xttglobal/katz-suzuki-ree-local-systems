/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.ExtRightDerivedExactFunctorTransport
import Ladic.ExactPrecompDerivedPostNaturality
import Ladic.RightDerivedExactPostcomp

/-! An ordinary represented-sections square induces the all-degree
Ext/right-derived square. This abstracts only categorical coherence;
geometric applications must prove their ordinary square. -/

noncomputable section
namespace Ladic
open CategoryTheory Limits CategoryTheory.Abelian Opposite
universe w w' u u' v
variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  [HasInjectiveResolutions C]
  {D : Type u'} [Category.{v} D] [Abelian D] [HasExt.{w'} D]
  [HasInjectiveResolutions D]
  (F : C ⥤ D) [F.Additive] [F.PreservesHomology] [F.PreservesInjectiveObjects]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  {A : C} {A' : D} (a : A' ⟶ F.obj A)
  (ΓC : C ⥤ Ab.{v}) [ΓC.Additive] (ΓD : D ⥤ Ab.{v}) [ΓD.Additive]
  (eC : preadditiveCoyoneda.obj (op A) ≅ ΓC)
  (eD : preadditiveCoyoneda.obj (op A') ≅ ΓD)
  (ψ : ΓC ⟶ F ⋙ ΓD)
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem representedRightDerived_exactFunctor_square
    (hψ : eC.hom ≫ ψ = exactFunctorCoyonedaTransport F a ≫
      Functor.whiskerLeft F eD.hom) (n : ℕ) (Y : C) :
    (exactSourceCoyonedaRightDerivedMap F a n).app Y ≫
        (eD.hom.rightDerived n).app (F.obj Y) =
      (eC.hom.rightDerived n).app Y ≫ (ψ.rightDerived n).app Y ≫
        (exactPrecompRightDerivedIso F ΓD n).inv.app Y := by
  let GD := preadditiveCoyoneda.obj (op A')
  have hpost : (exactPrecompRightDerivedIso F GD n).inv.app Y ≫
      (eD.hom.rightDerived n).app (F.obj Y) =
      ((Functor.whiskerLeft F eD.hom).rightDerived n).app Y ≫
        (exactPrecompRightDerivedIso F ΓD n).inv.app Y := by
    have h := exactPrecompRightDerivedIso_naturality_post F GD ΓD eD.hom n Y
    have h' := congrArg
        (fun q => (exactPrecompRightDerivedIso F GD n).inv.app Y ≫ q ≫
          (exactPrecompRightDerivedIso F ΓD n).inv.app Y) h
    simp only [Category.assoc, Iso.inv_hom_id_app_assoc,
      Iso.hom_inv_id_app] at h'
    dsimp only [Functor.comp_obj] at h'
    have hid := Category.comp_id
      ((exactPrecompRightDerivedIso F GD n).inv.app Y ≫
        (eD.hom.rightDerived n).app (F.obj Y))
    exact hid.symm.trans ((Category.assoc _ _ _).trans h')
  have hord : (eC.hom.rightDerived n).app Y ≫ (ψ.rightDerived n).app Y =
      ((exactFunctorCoyonedaTransport F a).rightDerived n).app Y ≫
        ((Functor.whiskerLeft F eD.hom).rightDerived n).app Y := by
    have h := congrArg (fun q => (q.rightDerived n).app Y) hψ
    simpa only [NatTrans.rightDerived_comp, NatTrans.comp_app] using h
  change (((exactFunctorCoyonedaTransport F a).rightDerived n).app Y ≫
      (exactPrecompRightDerivedIso F GD n).inv.app Y) ≫
      (eD.hom.rightDerived n).app (F.obj Y) = _
  calc
    _ = ((exactFunctorCoyonedaTransport F a).rightDerived n).app Y ≫
        ((Functor.whiskerLeft F eD.hom).rightDerived n).app Y ≫
        (exactPrecompRightDerivedIso F ΓD n).inv.app Y := by
      simpa only [Category.assoc] using congrArg
        (fun q => ((exactFunctorCoyonedaTransport F a).rightDerived n).app Y ≫ q) hpost
    _ = _ := by
      simpa only [Category.assoc] using congrArg
        (fun q => q ≫ (exactPrecompRightDerivedIso F ΓD n).inv.app Y) hord.symm

theorem representedExtRightDerived_sourceExactFunctor
    (hψ : eC.hom ≫ ψ = exactFunctorCoyonedaTransport F a ≫
      Functor.whiskerLeft F eD.hom) (n : ℕ) (Y : C) (x : Ext.{w} A Y n) :
    ((extRightDerivedCoyonedaAddEquiv A' (F.obj Y) n).trans
        (((Ladic.rightDerivedNatIso _ eD n).app (F.obj Y)).addCommGroupIsoToAddEquiv))
        (exactFunctorSourceExtTransport F a Y n x) =
      ((ψ.rightDerived n).app Y ≫
        (exactPrecompRightDerivedIso F ΓD n).inv.app Y)
        (((extRightDerivedCoyonedaAddEquiv A Y n).trans
          (((Ladic.rightDerivedNatIso _ eC n).app Y).addCommGroupIsoToAddEquiv)) x) := by
  change (eD.hom.rightDerived n).app (F.obj Y)
      (extRightDerivedCoyonedaAddEquiv A' (F.obj Y) n
        (exactFunctorSourceExtTransport F a Y n x)) = _
  rw [extRightDerivedCoyonedaAddEquiv_sourceExactFunctor]
  exact ConcreteCategory.congr_hom
    (representedRightDerived_exactFunctor_square F a ΓC ΓD eC eD ψ hψ n Y)
    (extRightDerivedCoyonedaAddEquiv A Y n x)

end Ladic
