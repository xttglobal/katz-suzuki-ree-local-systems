/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.HomComplexExactFunctorLocalization

/-! Exact-functor localization comparisons retain their quotient and
shift components. These identities expose precisely the comparison
factors needed for the Ext/Homcomplex maps. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory Limits CochainComplex HomologicalComplex
universe u u' v t t'
variable {C : Type u} [Category.{v} C] [Abelian C]
  {D : Type u'} [Category.{v} D] [Abelian D]
  [HasDerivedCategory.{t} C] [HasDerivedCategory.{t'} D]
  (F : C ⥤ D) [F.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem exactFunctorDerivedHomotopyFactors_component (K : CochainComplex C ℤ) :
    F.mapDerivedCategoryFactorsh.hom.app
        ((HomotopyCategory.quotient C (.up ℤ)).obj K) =
      F.mapDerivedCategory.map ((DerivedCategory.quotientCompQhIso C).hom.app K) ≫
        F.mapDerivedCategoryFactors.hom.app K ≫
        (DerivedCategory.quotientCompQhIso D).inv.app
          ((F.mapHomologicalComplex (.up ℤ)).obj K) := by
  let a := F.mapDerivedCategory.map
    ((DerivedCategory.quotientCompQhIso C).hom.app K)
  let b := F.mapDerivedCategoryFactors.hom.app K
  let c := (DerivedCategory.quotientCompQhIso D).inv.app
    ((F.mapHomologicalComplex (.up ℤ)).obj K)
  have hi : DerivedCategory.Qh.map
      ((F.mapHomotopyCategoryFactors (.up ℤ)).inv.app K) =
      𝟙 (DerivedCategory.Qh.obj ((HomotopyCategory.quotient D (.up ℤ)).obj
        ((F.mapHomologicalComplex (.up ℤ)).obj K))) := by
    change DerivedCategory.Qh.map
      (𝟙 ((HomotopyCategory.quotient D (.up ℤ)).obj
        ((F.mapHomologicalComplex (.up ℤ)).obj K))) = _
    exact DerivedCategory.Qh.map_id _
  exact (F.mapDerivedCategoryFactorsh_hom_app K).trans
    ((congrArg (fun q => a ≫ b ≫ c ≫ q) hi).trans
      (congrArg (fun q => a ≫ b ≫ q) (Category.comp_id c)))

theorem exactFunctorDerivedFactors_shift_component
    (L : CochainComplex C ℤ) (n : ℤ) :
    F.mapDerivedCategoryFactors.hom.app (L⟦n⟧) ≫
        DerivedCategory.Q.map
          (((F.mapHomologicalComplex (.up ℤ)).commShiftIso n).hom.app L) ≫
        (DerivedCategory.Q.commShiftIso n).hom.app
          ((F.mapHomologicalComplex (.up ℤ)).obj L) =
      F.mapDerivedCategory.map ((DerivedCategory.Q.commShiftIso n).hom.app L) ≫
        (F.mapDerivedCategory.commShiftIso n).hom.app (DerivedCategory.Q.obj L) ≫
        (F.mapDerivedCategoryFactors.hom.app L)⟦n⟧' := by
  simpa only [Functor.commShiftIso_comp_hom_app, Category.assoc] using
    (NatTrans.shift_app_comm F.mapDerivedCategoryFactors.hom n L).symm

end Ladic
