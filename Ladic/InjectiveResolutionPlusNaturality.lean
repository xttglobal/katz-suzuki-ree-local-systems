/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.InjectiveResolutionPlus
public import Ladic.ComplexExtendNaturality

@[expose] public section
open CategoryTheory Limits HomologicalComplex
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace Ladic
variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
  {M N : C} (I : InjectiveResolution M) (J : InjectiveResolution N)

noncomputable def injectiveResolutionPlusMap (φ : I.cocomplex ⟶ J.cocomplex) :
    injectiveResolutionPlus I ⟶ injectiveResolutionPlus J :=
  ObjectProperty.homMk (extendMap φ ComplexShape.embeddingUpNat)

noncomputable def extendedResolutionUnit :
    (CochainComplex.singleFunctor C 0).obj M ⟶ (injectiveResolutionPlus I).obj :=
  (extendSingleIso ComplexShape.embeddingUpNat M 0 0 rfl).inv ≫
    extendMap I.ι ComplexShape.embeddingUpNat

@[reassoc]
theorem extendedResolutionUnit_naturality (f : M ⟶ N)
    (φ : I.cocomplex ⟶ J.cocomplex)
    (hφ : I.ι ≫ φ = (CochainComplex.single₀ C).map f ≫ J.ι) :
    (CochainComplex.singleFunctor C 0).map f ≫ extendedResolutionUnit J =
      extendedResolutionUnit I ≫ (injectiveResolutionPlusMap I J φ).hom := by
  dsimp only [extendedResolutionUnit, injectiveResolutionPlusMap]
  rw [← Category.assoc, extendSingleUpNatIso_inv_naturality, Category.assoc,
    ← extendMap_comp, ← hφ, extendMap_comp, Category.assoc]
  rfl

@[reassoc]
theorem derivedPlusQInclusionIso_inv_naturality {A B : CochainComplex.Plus C} (φ : A ⟶ B) :
    DerivedCategory.Q.map φ.hom ≫ (derivedPlusQInclusionIso B).inv =
      (derivedPlusQInclusionIso A).inv ≫ DerivedCategory.Plus.ι.map (DerivedCategory.Plus.Q.map φ) :=
  (DerivedCategory.quotientCompQhIso C).inv.naturality φ.hom

theorem injectiveResolutionPlusSingleIso_hom_map :
    DerivedCategory.Plus.ι.map (injectiveResolutionPlusSingleIso I).hom =
      DerivedCategory.Q.map (extendedResolutionUnit I) ≫
        (derivedPlusQInclusionIso (injectiveResolutionPlus I)).inv := by
  change DerivedCategory.Plus.ι.map (DerivedCategory.Plus.ι.preimage _) = _
  rw [Functor.map_preimage]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, asIso_hom]
  change 𝟙 _ ≫ _ = _
  simp only [Category.id_comp, Category.assoc, extendedResolutionUnit, Functor.map_comp]

@[reassoc]
theorem injectiveResolutionPlusSingleIso_naturality (f : M ⟶ N)
    (φ : I.cocomplex ⟶ J.cocomplex)
    (hφ : I.ι ≫ φ = (CochainComplex.single₀ C).map f ≫ J.ι) :
    (DerivedCategory.Plus.singleFunctor C 0).map f ≫ (injectiveResolutionPlusSingleIso J).hom =
      (injectiveResolutionPlusSingleIso I).hom ≫
        DerivedCategory.Plus.Q.map (injectiveResolutionPlusMap I J φ) := by
  apply DerivedCategory.Plus.ι.map_injective
  simp only [Functor.map_comp, injectiveResolutionPlusSingleIso_hom_map]
  change DerivedCategory.Q.map ((CochainComplex.singleFunctor C 0).map f) ≫
    (DerivedCategory.Q.map (extendedResolutionUnit J) ≫ _) = _
  rw [← Category.assoc, ← Functor.map_comp, extendedResolutionUnit_naturality I J f φ hφ,
    Functor.map_comp, Category.assoc, derivedPlusQInclusionIso_inv_naturality,
    ← Category.assoc]
end Ladic
