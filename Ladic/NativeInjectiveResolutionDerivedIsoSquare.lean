/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.InjectiveResolutionDerivedExactFunctor
public import Ladic.HomComplexDerivedNaturality

/-! The injective-resolution derived isomorphism has precisely the
original augmentation as its hom. Its exact-functor square is therefore
the proved augmentation square, with the single-object and extension
comparison morphisms. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory Limits HomologicalComplex CochainComplex
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D]
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem injectiveResolutionDerivedIso_hom_unit {Y : C} (I : InjectiveResolution Y) :
    (injectiveResolutionDerivedIso I).hom =
      DerivedCategory.Q.map (extendedResolutionUnit I) := by
  rw [injectiveResolutionDerivedIso_hom]
  change 𝟙 _ ≫ DerivedCategory.Q.map (extendedResolutionUnit I) = _
  exact Category.id_comp _

theorem injectiveResolutionDerivedIso_exactFunctor
    (F : C ⥤ D) [F.Additive] [F.PreservesHomology] [F.PreservesInjectiveObjects]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {Y : C} (I : InjectiveResolution Y) :
    (F.mapDerivedCategorySingleFunctor 0).inv.app Y ≫
      F.mapDerivedCategory.map (injectiveResolutionDerivedIso I).hom ≫
      F.mapDerivedCategoryFactors.hom.app
        (I.cocomplex.extend ComplexShape.embeddingUpNat) ≫
      DerivedCategory.Q.map
        (mapComplexExtendIso F I.cocomplex ComplexShape.embeddingUpNat).hom =
      (injectiveResolutionDerivedIso (mapInjectiveResolution F I)).hom := by
  simp only [injectiveResolutionDerivedIso_hom_unit]
  exact derivedResolutionUnit_exactFunctor F I

end Ladic
