/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ExtendedInjectiveResolutionExactFunctor
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor

/-! The localized injective-resolution augmentation commutes with the
exact derived functor, including its single-object comparison. This uses
the proved complex augmentation square. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory Limits HomologicalComplex CochainComplex
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D]
  (F : C ⥤ D) [F.Additive] [F.PreservesHomology] [F.PreservesInjectiveObjects]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  {Y : C} (I : InjectiveResolution Y)
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem localizedResolutionUnit_exactFunctor :
    DerivedCategory.Q.map ((singleMapHomologicalComplex F (.up ℤ) 0).inv.app Y) ≫
      DerivedCategory.Q.map
        ((F.mapHomologicalComplex (.up ℤ)).map (extendedResolutionUnit I)) ≫
      DerivedCategory.Q.map
        (mapComplexExtendIso F I.cocomplex ComplexShape.embeddingUpNat).hom =
    DerivedCategory.Q.map (extendedResolutionUnit (mapInjectiveResolution F I)) := by
  have h := congrArg (fun f => DerivedCategory.Q.map f)
    (extendedResolutionUnit_exactFunctor F I)
  simpa only [DerivedCategory.Q.map_comp, Category.assoc] using h

theorem derivedResolutionUnit_exactFunctor :
    (F.mapDerivedCategorySingleFunctor 0).inv.app Y ≫
      F.mapDerivedCategory.map (DerivedCategory.Q.map (extendedResolutionUnit I)) ≫
      F.mapDerivedCategoryFactors.hom.app
        (I.cocomplex.extend ComplexShape.embeddingUpNat) ≫
      DerivedCategory.Q.map
        (mapComplexExtendIso F I.cocomplex ComplexShape.embeddingUpNat).hom =
    DerivedCategory.Q.map (extendedResolutionUnit (mapInjectiveResolution F I)) := by
  have hn := F.mapDerivedCategoryFactors.hom.naturality (extendedResolutionUnit I)
  have hs := F.mapDerivedCategorySingleFunctor_inv_app_mapDerivedCategoryFactors_hom_app Y
  calc
    _ = (F.mapDerivedCategorySingleFunctor 0).inv.app Y ≫
        F.mapDerivedCategoryFactors.hom.app ((singleFunctor C 0).obj Y) ≫
        DerivedCategory.Q.map
          ((F.mapHomologicalComplex (.up ℤ)).map (extendedResolutionUnit I)) ≫
        DerivedCategory.Q.map
          (mapComplexExtendIso F I.cocomplex ComplexShape.embeddingUpNat).hom := by
      have hp := congrArg
        (fun f => (F.mapDerivedCategorySingleFunctor 0).inv.app Y ≫ f ≫
          DerivedCategory.Q.map
            (mapComplexExtendIso F I.cocomplex ComplexShape.embeddingUpNat).hom) hn
      dsimp only [injectiveResolutionPlus, Functor.comp_obj, Functor.comp_map] at hp ⊢
      simpa only [Category.assoc] using hp
    _ = DerivedCategory.Q.map
        ((singleMapHomologicalComplex F (.up ℤ) 0).inv.app Y) ≫
        DerivedCategory.Q.map
          ((F.mapHomologicalComplex (.up ℤ)).map (extendedResolutionUnit I)) ≫
        DerivedCategory.Q.map
          (mapComplexExtendIso F I.cocomplex ComplexShape.embeddingUpNat).hom := by
      have hp := congrArg
        (fun f => f ≫ DerivedCategory.Q.map
          ((F.mapHomologicalComplex (.up ℤ)).map (extendedResolutionUnit I)) ≫
          DerivedCategory.Q.map
            (mapComplexExtendIso F I.cocomplex ComplexShape.embeddingUpNat).hom) hs
      dsimp only [Functor.comp_obj, Functor.mapCochainComplexSingleFunctor,
        CochainComplex.singleFunctor, CochainComplex.singleFunctors] at hp ⊢
      simpa only [Category.assoc] using hp
    _ = _ := localizedResolutionUnit_exactFunctor F I

end Ladic
