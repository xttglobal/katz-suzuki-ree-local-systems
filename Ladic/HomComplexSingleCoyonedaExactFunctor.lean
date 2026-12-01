/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.HomComplexExactFunctorSingleCoordinates
import Ladic.ExactFunctorCoyonedaTransport

/-! The single-source Homcomplex comparison intertwines the
exact-functor/source-map cochain morphism with the ordinary Coyoneda
natural transformation. -/

noncomputable section
namespace Ladic
open CategoryTheory Limits Opposite HomologicalComplex CochainComplex
universe u u' v
variable {C : Type u} [Category.{v} C] [Abelian C]
  {D : Type u'} [Category.{v} D] [Abelian D]
  (F : C ⥤ D) [F.Additive] {A : C} {A' : D} (a : A' ⟶ F.obj A)
  (K : CochainComplex C ℤ)
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem homComplexSingleCoyonedaIso_exactFunctor :
    homComplexExactFunctorSingleMap F a K ≫
        (homComplexSingleCoyonedaIso A'
          ((F.mapHomologicalComplex (.up ℤ)).obj K)).hom =
      (homComplexSingleCoyonedaIso A K).hom ≫
        ((exactFunctorCoyonedaTransport F a).mapHomologicalComplex (.up ℤ)).app K := by
  ext n α
  change HomComplex.Cochain.fromSingleEquiv (zero_add n)
      ((homComplexExactFunctorSingleMap F a K).f n α) =
    a ≫ F.map (HomComplex.Cochain.fromSingleEquiv (zero_add n) α)
  exact homComplexExactFunctorSingleMap_coordinate F a K n α

end Ladic
