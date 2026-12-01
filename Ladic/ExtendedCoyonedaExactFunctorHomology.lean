/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.ExtendedCoyonedaExactFunctorComplex
import Ladic.ExtendedCoyonedaHomologyNaturality

/-! The extended-Coyoneda homology comparison intertwines the
exact-functor/source/target cochain map with ordinary-Hom transport on
the original nonnegative complex. -/

noncomputable section
namespace Ladic
open CategoryTheory Limits Opposite HomologicalComplex CochainComplex
universe u u' v
variable {C : Type u} [Category.{v} C] [Abelian C]
  {D : Type u'} [Category.{v} D] [Abelian D]
  (F : C ⥤ D) [F.Additive] {A : C} {A' : D} (a : A' ⟶ F.obj A)
  (K : CochainComplex C ℕ)
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

def extendedSingleFunctorHomComplexMap :
    HomComplex ((singleFunctor C 0).obj A)
        (K.extend ComplexShape.embeddingUpNat) ⟶
      HomComplex ((singleFunctor D 0).obj A')
        (((F.mapHomologicalComplex (.up ℕ)).obj K).extend
          ComplexShape.embeddingUpNat) :=
  homComplexExactFunctorSingleMap F a (K.extend ComplexShape.embeddingUpNat) ≫
    homComplexPostcomp ((singleFunctor D 0).obj A')
      (mapComplexExtendIso F K ComplexShape.embeddingUpNat).hom

theorem extendedCoyonedaHomologyIso_exactFunctor (n : ℕ) :
    homologyMap (extendedSingleFunctorHomComplexMap F a K) (n : ℤ) ≫
        (extendedCoyonedaHomologyIso A'
          ((F.mapHomologicalComplex (.up ℕ)).obj K) n).hom =
      (extendedCoyonedaHomologyIso A K n).hom ≫
        homologyMap (((exactFunctorCoyonedaTransport F a).mapHomologicalComplex
          (.up ℕ)).app K) n := by
  let H := homologyFunctor AddCommGrpCat (.up ℤ) (n : ℤ)
  let GC := preadditiveCoyoneda.obj (op A)
  let GD := preadditiveCoyoneda.obj (op A')
  let KD := (F.mapHomologicalComplex (.up ℕ)).obj K
  let sC := (homComplexSingleCoyonedaIso A
    (K.extend ComplexShape.embeddingUpNat)).hom
  let sD := (homComplexSingleCoyonedaIso A'
    (KD.extend ComplexShape.embeddingUpNat)).hom
  let tC := (mapComplexExtendIso GC K ComplexShape.embeddingUpNat).hom
  let tD := (mapComplexExtendIso GD KD ComplexShape.embeddingUpNat).hom
  let φ := ((exactFunctorCoyonedaTransport F a).mapHomologicalComplex (.up ℕ)).app K
  let eC := ((GC.mapHomologicalComplex (.up ℕ)).obj K).extendHomologyIso
    ComplexShape.embeddingUpNat (j := n) rfl
  let eD := ((GD.mapHomologicalComplex (.up ℕ)).obj KD).extendHomologyIso
    ComplexShape.embeddingUpNat (j := n) rfl
  have hmap : H.map (extendedSingleFunctorHomComplexMap F a K) ≫
        H.map sD ≫ H.map tD =
      H.map sC ≫ H.map tC ≫ H.map (extendMap φ ComplexShape.embeddingUpNat) := by
    simpa only [extendedSingleFunctorHomComplexMap, H, GC, GD, KD, sC, sD,
      tC, tD, φ, Functor.map_comp, Category.assoc] using
      congrArg H.map (extendedCoyonedaComplex_exactFunctor F a K)
  have hext : H.map (extendMap φ ComplexShape.embeddingUpNat) ≫ eD.hom =
      eC.hom ≫ homologyMap φ n :=
    extendHomologyIso_hom_naturality φ ComplexShape.embeddingUpNat (j := n) rfl
  change H.map (extendedSingleFunctorHomComplexMap F a K) ≫
      (H.map sD ≫ H.map tD ≫ eD.hom) =
    (H.map sC ≫ H.map tC ≫ eC.hom) ≫ homologyMap φ n
  calc
    _ = H.map sC ≫ H.map tC ≫ H.map (extendMap φ ComplexShape.embeddingUpNat) ≫
        eD.hom := by
      simpa only [Category.assoc] using congrArg (fun q => q ≫ eD.hom) hmap
    _ = _ := by
      simpa only [Category.assoc] using congrArg (fun q => H.map sC ≫ H.map tC ≫ q) hext

end Ladic
