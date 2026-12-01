/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.ExtInjectiveResolutionExactFunctorTransport
import Ladic.ExtRightDerivedCoyonedaResolution
import Ladic.ExactPrecompDerivedResolution

/-! The all-degree Ext map is compared with the right-derived
ordinary-Hom natural transformation and the exact-precomposition
isomorphism. -/

noncomputable section
namespace Ladic
open CategoryTheory Limits CategoryTheory.Abelian Opposite HomologicalComplex CochainComplex
universe w w' u u' v
variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  [HasInjectiveResolutions C]
  {D : Type u'} [Category.{v} D] [Abelian D] [HasExt.{w'} D]
  [HasInjectiveResolutions D]
  (F : C ⥤ D) [F.Additive] [F.PreservesHomology] [F.PreservesInjectiveObjects]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

def exactSourceCoyonedaRightDerivedMap {A : C} {A' : D}
    (a : A' ⟶ F.obj A) (n : ℕ) :
    (preadditiveCoyoneda.obj (op A)).rightDerived n ⟶
      F ⋙ (preadditiveCoyoneda.obj (op A')).rightDerived n :=
  (exactFunctorCoyonedaTransport F a).rightDerived n ≫
    (exactPrecompRightDerivedIso F (preadditiveCoyoneda.obj (op A')) n).inv

theorem extRightDerivedCoyonedaAddEquiv_sourceExactFunctor
    {A : C} {A' : D} (a : A' ⟶ F.obj A) (Y : C) (n : ℕ) (x : Ext.{w} A Y n) :
    extRightDerivedCoyonedaAddEquiv A' (F.obj Y) n
        (exactFunctorSourceExtTransport F a Y n x) =
      (exactSourceCoyonedaRightDerivedMap F a n).app Y
        (extRightDerivedCoyonedaAddEquiv A Y n x) := by
  let I := injectiveResolution Y
  let J := mapInjectiveResolution F I
  let GC := preadditiveCoyoneda.obj (op A)
  let GD := preadditiveCoyoneda.obj (op A')
  let e := exactPrecompRightDerivedIso F GD n
  let α := exactFunctorCoyonedaTransport F a
  let φ := (α.mapHomologicalComplex (.up ℕ)).app I.cocomplex
  have he : e.app Y = J.isoRightDerivedObj GD n ≪≫
      (I.isoRightDerivedObj (F ⋙ GD) n).symm := by
    apply Iso.ext
    exact exactPrecompRightDerivedIso_hom_app_resolution F GD I n
  have hei : e.inv.app Y = (I.isoRightDerivedObj (F ⋙ GD) n).hom ≫
      (J.isoRightDerivedObj GD n).inv := by
    change (e.app Y).inv = _
    rw [he]
    rfl
  have hα : (α.rightDerived n).app Y =
      (I.isoRightDerivedObj GC n).hom ≫ homologyMap φ n ≫
        (I.isoRightDerivedObj (F ⋙ GD) n).inv :=
    InjectiveResolution.rightDerived_app_eq α I n
  have hm : (I.isoRightDerivedObj GC n).inv ≫ (α.rightDerived n).app Y ≫
      e.inv.app Y = homologyMap φ n ≫ (J.isoRightDerivedObj GD n).inv := by
    rw [hα, hei]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [extRightDerivedCoyonedaAddEquiv_resolution A' J n,
    extInjectiveResolutionHomologyAddEquiv_sourceExactFunctor,
    extRightDerivedCoyonedaAddEquiv_resolution A I n]
  change (J.isoRightDerivedObj GD n).inv
      (homologyMap φ n (extInjectiveResolutionHomologyAddEquiv A I n x)) =
    ((α.rightDerived n).app Y ≫ e.inv.app Y)
      ((I.isoRightDerivedObj GC n).inv
        (extInjectiveResolutionHomologyAddEquiv A I n x))
  exact (ConcreteCategory.congr_hom hm
    (extInjectiveResolutionHomologyAddEquiv A I n x)).symm

end Ladic
