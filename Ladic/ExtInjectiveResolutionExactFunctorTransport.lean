/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.ExtResolutionSourcePrecomposition
import Ladic.HomComplexPrecompositionComposition
import Ladic.ExtendedCoyonedaExactFunctorHomology

/-! Yoneda Ext exact-functor/source transport is carried by its
injective-resolution comparison to ordinary-Hom transport on that same
mapped injective resolution, in every degree. -/

noncomputable section
namespace Ladic
open CategoryTheory Limits CategoryTheory.Abelian Opposite HomologicalComplex CochainComplex
universe w w' u u' v
variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {D : Type u'} [Category.{v} D] [Abelian D] [HasExt.{w'} D]
  (F : C ⥤ D) [F.Additive] [F.PreservesHomology] [F.PreservesInjectiveObjects]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

private theorem resolutionExactFunctorHomComplexMap_precomp
    {A : C} {A' : D} (a : A' ⟶ F.obj A) {Y : C} (I : InjectiveResolution Y) :
    resolutionExactFunctorHomComplexMap F A I ≫
        homComplexPrecomp ((singleFunctor D 0).map a)
          ((mapInjectiveResolution F I).cocomplex.extend ComplexShape.embeddingUpNat) =
      extendedSingleFunctorHomComplexMap F a I.cocomplex := by
  let K := (singleFunctor C 0).obj A
  let L := I.cocomplex.extend ComplexShape.embeddingUpNat
  let p := (singleMapHomologicalComplex F (.up ℤ) 0).inv.app A
  let t := (mapComplexExtendIso F I.cocomplex ComplexShape.embeddingUpNat).hom
  let s := (singleFunctor D 0).map a
  let m := homComplexAdditiveFunctorMap F K L
  have hcomm := homComplexPostcomp_precomp s t
  have hcomp := homComplexPrecomp_comp s p
    ((F.mapHomologicalComplex (.up ℤ)).obj L)
  change (m ≫ homComplexPrecomp p ((F.mapHomologicalComplex (.up ℤ)).obj L) ≫
      homComplexPostcomp ((singleFunctor D 0).obj (F.obj A)) t) ≫
      homComplexPrecomp s _ =
    (m ≫ homComplexPrecomp (s ≫ p) ((F.mapHomologicalComplex (.up ℤ)).obj L)) ≫
      homComplexPostcomp ((singleFunctor D 0).obj A') t
  calc
    _ = m ≫ homComplexPrecomp p ((F.mapHomologicalComplex (.up ℤ)).obj L) ≫
        homComplexPrecomp s ((F.mapHomologicalComplex (.up ℤ)).obj L) ≫
        homComplexPostcomp ((singleFunctor D 0).obj A') t := by
      simpa only [Category.assoc] using congrArg
        (fun q => m ≫ homComplexPrecomp p
          ((F.mapHomologicalComplex (.up ℤ)).obj L) ≫ q) hcomm
    _ = _ := by
      simpa only [Category.assoc] using congrArg
        (fun q => m ≫ q ≫ homComplexPostcomp ((singleFunctor D 0).obj A') t) hcomp

theorem extResolutionHomComplexAddEquiv_sourceExactFunctor
    {A : C} {A' : D} (a : A' ⟶ F.obj A) {Y : C} (I : InjectiveResolution Y)
    (n : ℕ) (x : Ext.{w} A Y n) :
    extResolutionHomComplexAddEquiv A' (mapInjectiveResolution F I) n
        (exactFunctorSourceExtTransport F a Y n x) =
      homologyMap (extendedSingleFunctorHomComplexMap F a I.cocomplex) (n : ℤ)
        (extResolutionHomComplexAddEquiv A I n x) := by
  change extResolutionHomComplexAddEquiv A' (mapInjectiveResolution F I) n
    ((Ext.mk₀ a).comp (x.mapExactFunctor F) (zero_add n)) = _
  rw [extResolutionHomComplexAddEquiv_precomp,
    extResolutionHomComplexAddEquiv_exactFunctor]
  rw [← resolutionExactFunctorHomComplexMap_precomp F a I]
  simp only [homologyMap_comp, AddCommGrpCat.comp_apply]
  rfl

theorem extInjectiveResolutionHomologyAddEquiv_sourceExactFunctor
    {A : C} {A' : D} (a : A' ⟶ F.obj A) {Y : C} (I : InjectiveResolution Y)
    (n : ℕ) (x : Ext.{w} A Y n) :
    extInjectiveResolutionHomologyAddEquiv A' (mapInjectiveResolution F I) n
        (exactFunctorSourceExtTransport F a Y n x) =
      homologyMap (((exactFunctorCoyonedaTransport F a).mapHomologicalComplex
        (.up ℕ)).app I.cocomplex) n
        (extInjectiveResolutionHomologyAddEquiv A I n x) := by
  rw [extInjectiveResolutionHomologyAddEquiv_factor,
    extInjectiveResolutionHomologyAddEquiv_factor]
  change (extendedCoyonedaHomologyIso A'
      ((F.mapHomologicalComplex (.up ℕ)).obj I.cocomplex) n).hom
      (extResolutionHomComplexAddEquiv A' (mapInjectiveResolution F I) n
        (exactFunctorSourceExtTransport F a Y n x)) = _
  rw [extResolutionHomComplexAddEquiv_sourceExactFunctor]
  exact ConcreteCategory.congr_hom
    (extendedCoyonedaHomologyIso_exactFunctor F a I.cocomplex n)
    (extResolutionHomComplexAddEquiv A I n x)

end Ladic
