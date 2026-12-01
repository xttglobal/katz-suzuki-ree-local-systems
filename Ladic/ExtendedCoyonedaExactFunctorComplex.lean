/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.HomComplexSingleCoyonedaExactFunctor
import Ladic.ComplexMapExtendFunctorCoherence
import Ladic.HomComplexPostcomposition

/-! The single-Hom and extension isomorphisms intertwine the independent
exact-functor cochain map with the ordinary Coyoneda transformation on
the original bounded-below coefficient complex. -/

noncomputable section
namespace Ladic
open CategoryTheory Limits Opposite HomologicalComplex CochainComplex
universe u u' u'' v
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {C : Type u} [Category.{v} C] [Abelian C]
  {D : Type u'} [Category.{v} D] [Abelian D]
  {E : Type u''} [Category.{v} E] [Abelian E]

private theorem extension_functor_transform_square
    (F : C ⥤ D) [F.Additive] (G : D ⥤ E) [G.Additive]
    (H : C ⥤ E) [H.Additive] (α : H ⟶ F ⋙ G)
    (K : CochainComplex C ℕ) :
    (α.mapHomologicalComplex (.up ℤ)).app (K.extend ComplexShape.embeddingUpNat) ≫
        (G.mapHomologicalComplex (.up ℤ)).map
          (mapComplexExtendIso F K ComplexShape.embeddingUpNat).hom ≫
        (mapComplexExtendIso G ((F.mapHomologicalComplex (.up ℕ)).obj K)
          ComplexShape.embeddingUpNat).hom =
      (mapComplexExtendIso H K ComplexShape.embeddingUpNat).hom ≫
        extendMap ((α.mapHomologicalComplex (.up ℕ)).app K)
          ComplexShape.embeddingUpNat := by
  have hc := mapComplexExtendIso_comp F G K ComplexShape.embeddingUpNat
  have hn := mapComplexExtendIso_functor_naturality α K ComplexShape.embeddingUpNat
  exact ((congrArg
    (fun f => (α.mapHomologicalComplex (.up ℤ)).app
      (K.extend ComplexShape.embeddingUpNat) ≫ f) hc).symm).trans hn

variable (F : C ⥤ D) [F.Additive] {A : C} {A' : D} (a : A' ⟶ F.obj A)
  (K : CochainComplex C ℕ)

theorem extendedCoyonedaComplex_exactFunctor :
    homComplexExactFunctorSingleMap F a (K.extend ComplexShape.embeddingUpNat) ≫
        homComplexPostcomp ((singleFunctor D 0).obj A')
          (mapComplexExtendIso F K ComplexShape.embeddingUpNat).hom ≫
        (homComplexSingleCoyonedaIso A'
          (((F.mapHomologicalComplex (.up ℕ)).obj K).extend
            ComplexShape.embeddingUpNat)).hom ≫
        (mapComplexExtendIso (preadditiveCoyoneda.obj (op A'))
          ((F.mapHomologicalComplex (.up ℕ)).obj K)
          ComplexShape.embeddingUpNat).hom =
      (homComplexSingleCoyonedaIso A (K.extend ComplexShape.embeddingUpNat)).hom ≫
        (mapComplexExtendIso (preadditiveCoyoneda.obj (op A)) K
          ComplexShape.embeddingUpNat).hom ≫
        extendMap (((exactFunctorCoyonedaTransport F a).mapHomologicalComplex
          (.up ℕ)).app K) ComplexShape.embeddingUpNat := by
  have hpost := homComplexSingleCoyonedaIso_naturality
    (mapComplexExtendIso F K ComplexShape.embeddingUpNat).hom A'
  have hsingle := homComplexSingleCoyonedaIso_exactFunctor F a
    (K.extend ComplexShape.embeddingUpNat)
  have hext := extension_functor_transform_square F
    (preadditiveCoyoneda.obj (op A')) (preadditiveCoyoneda.obj (op A))
    (exactFunctorCoyonedaTransport F a) K
  calc
    _ = homComplexExactFunctorSingleMap F a (K.extend ComplexShape.embeddingUpNat) ≫
        (homComplexSingleCoyonedaIso A'
          ((F.mapHomologicalComplex (.up ℤ)).obj
            (K.extend ComplexShape.embeddingUpNat))).hom ≫
        ((preadditiveCoyoneda.obj (op A')).mapHomologicalComplex (.up ℤ)).map
          (mapComplexExtendIso F K ComplexShape.embeddingUpNat).hom ≫
        (mapComplexExtendIso (preadditiveCoyoneda.obj (op A'))
          ((F.mapHomologicalComplex (.up ℕ)).obj K)
          ComplexShape.embeddingUpNat).hom := by
      simpa only [Category.assoc] using congrArg
        (fun q => homComplexExactFunctorSingleMap F a
          (K.extend ComplexShape.embeddingUpNat) ≫ q ≫
          (mapComplexExtendIso (preadditiveCoyoneda.obj (op A'))
            ((F.mapHomologicalComplex (.up ℕ)).obj K)
            ComplexShape.embeddingUpNat).hom) hpost
    _ = (homComplexSingleCoyonedaIso A (K.extend ComplexShape.embeddingUpNat)).hom ≫
        ((exactFunctorCoyonedaTransport F a).mapHomologicalComplex (.up ℤ)).app
          (K.extend ComplexShape.embeddingUpNat) ≫
        ((preadditiveCoyoneda.obj (op A')).mapHomologicalComplex (.up ℤ)).map
          (mapComplexExtendIso F K ComplexShape.embeddingUpNat).hom ≫
        (mapComplexExtendIso (preadditiveCoyoneda.obj (op A'))
          ((F.mapHomologicalComplex (.up ℕ)).obj K)
          ComplexShape.embeddingUpNat).hom := by
      simpa only [Category.assoc] using congrArg (fun q => q ≫
        ((preadditiveCoyoneda.obj (op A')).mapHomologicalComplex (.up ℤ)).map
          (mapComplexExtendIso F K ComplexShape.embeddingUpNat).hom ≫
        (mapComplexExtendIso (preadditiveCoyoneda.obj (op A'))
          ((F.mapHomologicalComplex (.up ℕ)).obj K)
          ComplexShape.embeddingUpNat).hom) hsingle
    _ = _ := congrArg (fun q =>
      (homComplexSingleCoyonedaIso A (K.extend ComplexShape.embeddingUpNat)).hom ≫ q) hext

end Ladic
