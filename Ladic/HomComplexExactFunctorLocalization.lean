/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.HomComplexAdditiveFunctorHomotopy
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor

/-! The Homcomplex-to-homotopy map remains compatible after the
derived-category localization. The square uses Mathlib's exact-functor
localization comparison. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory Limits CochainComplex HomologicalComplex
universe u u' v t t'
variable {C : Type u} [Category.{v} C] [Abelian C]
  {D : Type u'} [Category.{v} D] [Abelian D]
  [HasDerivedCategory.{t} C] [HasDerivedCategory.{t'} D]
  (F : C ⥤ D) [F.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  (K L : CochainComplex C ℤ)
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem homComplexExactFunctor_localization_square
    (n : ℤ) (x : HomComplex.CohomologyClass K L n) :
    F.mapDerivedCategoryFactorsh.hom.app
        ((HomotopyCategory.quotient C (.up ℤ)).obj K) ≫
      DerivedCategory.Qh.map
        (HomComplex.CohomologyClass.homAddEquiv
          (homComplexAdditiveFunctorCohomologyClass F K L n x)) =
    F.mapDerivedCategory.map
        (DerivedCategory.Qh.map (HomComplex.CohomologyClass.homAddEquiv x)) ≫
      F.mapDerivedCategoryFactorsh.hom.app
        ((HomotopyCategory.quotient C (.up ℤ)).obj (L⟦n⟧)) ≫
      DerivedCategory.Qh.map
        ((HomotopyCategory.quotient D (.up ℤ)).map
          (((F.mapHomologicalComplex (.up ℤ)).commShiftIso n).hom.app L)) := by
  let a := F.mapDerivedCategoryFactorsh.hom.app
    ((HomotopyCategory.quotient C (.up ℤ)).obj K)
  let b := DerivedCategory.Qh.map
    ((F.mapHomotopyCategory (.up ℤ)).map
      (HomComplex.CohomologyClass.homAddEquiv x))
  let c := DerivedCategory.Qh.map
    ((HomotopyCategory.quotient D (.up ℤ)).map
      (((F.mapHomologicalComplex (.up ℤ)).commShiftIso n).hom.app L))
  have hq : DerivedCategory.Qh.map
      (HomComplex.CohomologyClass.homAddEquiv
        (homComplexAdditiveFunctorCohomologyClass F K L n x)) = b ≫ c := by
    have h := congrArg
      (fun q : (HomotopyCategory.quotient D (.up ℤ)).obj
          ((F.mapHomologicalComplex (.up ℤ)).obj K) ⟶
        (HomotopyCategory.quotient D (.up ℤ)).obj
          (((F.mapHomologicalComplex (.up ℤ)).obj L)⟦n⟧) =>
        DerivedCategory.Qh.map q)
      (homComplexCohomologyHomAddEquiv_additiveFunctor F K L n x)
    exact h.trans (DerivedCategory.Qh.map_comp _ _)
  have hn : F.mapDerivedCategory.map
      (DerivedCategory.Qh.map (HomComplex.CohomologyClass.homAddEquiv x)) ≫
        F.mapDerivedCategoryFactorsh.hom.app
          ((HomotopyCategory.quotient C (.up ℤ)).obj (L⟦n⟧)) = a ≫ b :=
    F.mapDerivedCategoryFactorsh.hom.naturality
      (HomComplex.CohomologyClass.homAddEquiv x)
  exact (congrArg (fun q => a ≫ q) hq).trans
    ((Category.assoc a b c).symm.trans
      ((congrArg (fun q => q ≫ c) hn.symm).trans (Category.assoc _ _ c)))

end Ladic
