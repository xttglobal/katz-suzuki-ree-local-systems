/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.HomComplexDerivedCocycleComparison
public import Ladic.ExactFunctorDerivedShiftedCocycle

/-! The K-injective Homcomplex comparison commutes with an exact
additive functor. All homology classes have cocycle representatives; the
localized representative square determines the comparison in every
degree. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory Limits CategoryTheory.Abelian CochainComplex HomologicalComplex
universe u u' v
variable {C : Type u} [Category.{v} C] [Abelian C]
  {D : Type u'} [Category.{v} D] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D]
  (F : C ⥤ D) [F.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  (K L : CochainComplex C ℤ) [CochainComplex.IsKInjective L]
  [CochainComplex.IsKInjective ((F.mapHomologicalComplex (.up ℤ)).obj L)]
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem homComplexDerivedHomAddEquiv_exactFunctor
    (n : ℤ) (x : (HomComplex K L).homology n) :
    F.mapDerivedCategoryFactors.hom.app K ≫
      homComplexDerivedHomAddEquiv ((F.mapHomologicalComplex (.up ℤ)).obj K)
        ((F.mapHomologicalComplex (.up ℤ)).obj L) n
        (homologyMap (homComplexAdditiveFunctorMap F K L) n x) =
      F.mapDerivedCategory.map (homComplexDerivedHomAddEquiv K L n x) ≫
        (F.mapDerivedCategory.commShiftIso n).hom.app (DerivedCategory.Q.obj L) ≫
        (F.mapDerivedCategoryFactors.hom.app L)⟦n⟧' := by
  let e := HomComplex.homologyAddEquiv K L n
  let e' := HomComplex.homologyAddEquiv ((F.mapHomologicalComplex (.up ℤ)).obj K)
    ((F.mapHomologicalComplex (.up ℤ)).obj L) n
  obtain ⟨z, hz⟩ := HomComplex.CohomologyClass.mk_surjective (e x)
  have hx : x = e.symm (HomComplex.CohomologyClass.mk z) :=
    e.injective (hz.symm.trans (e.apply_symm_apply _).symm)
  subst x
  have hy : homologyMap (homComplexAdditiveFunctorMap F K L) n
      (e.symm (HomComplex.CohomologyClass.mk z)) =
      e'.symm (HomComplex.CohomologyClass.mk
        (homComplexAdditiveFunctorCocycle F K L n z)) := by
    apply e'.injective
    exact (homComplexHomologyAddEquiv_additiveFunctor F K L n _).trans
      ((congrArg (homComplexAdditiveFunctorCohomologyClass F K L n)
        (e.apply_symm_apply _)).trans
        ((homComplexAdditiveFunctorCohomologyClass_mk F K L n z).trans
          (e'.apply_symm_apply _).symm))
  have hleft := congrArg
    (fun y => F.mapDerivedCategoryFactors.hom.app K ≫
      homComplexDerivedHomAddEquiv ((F.mapHomologicalComplex (.up ℤ)).obj K)
        ((F.mapHomologicalComplex (.up ℤ)).obj L) n y) hy
  have hc := homComplexDerivedHomAddEquiv_cocycle K L n z
  have hd := homComplexDerivedHomAddEquiv_cocycle
    ((F.mapHomologicalComplex (.up ℤ)).obj K)
    ((F.mapHomologicalComplex (.up ℤ)).obj L) n
    (homComplexAdditiveFunctorCocycle F K L n z)
  exact hleft.trans
    ((congrArg (fun q => F.mapDerivedCategoryFactors.hom.app K ≫ q) hd).trans
      ((exactFunctorDerivedShiftedCocycle_square F K L n z).trans
        (congrArg (fun q => F.mapDerivedCategory.map q ≫
          (F.mapDerivedCategory.commShiftIso n).hom.app (DerivedCategory.Q.obj L) ≫
          (F.mapDerivedCategoryFactors.hom.app L)⟦n⟧') hc.symm)))

end Ladic
