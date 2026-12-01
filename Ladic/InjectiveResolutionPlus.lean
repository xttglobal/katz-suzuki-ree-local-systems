/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.CategoryTheory.Abelian.Injective.Resolution
public import Mathlib.Algebra.Homology.DerivedCategory.Plus
public import Mathlib.Algebra.Homology.Embedding.ExtendHomology

@[expose] public section
open CategoryTheory Limits HomologicalComplex
namespace Ladic
variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
  {M : C} (I : InjectiveResolution M)

noncomputable def injectiveResolutionPlus : CochainComplex.Plus C :=
  ⟨I.cocomplex.extend ComplexShape.embeddingUpNat, ⟨0, inferInstance⟩⟩

instance injectiveResolutionPlus_injective (n : ℤ) :
    Injective ((injectiveResolutionPlus I).obj.X n) := by
  change Injective ((I.cocomplex.extend ComplexShape.embeddingUpNat).X n)
  infer_instance

noncomputable def derivedPlusQInclusionIso (K : CochainComplex.Plus C) :
    DerivedCategory.Plus.ι.obj (DerivedCategory.Plus.Q.obj K) ≅ DerivedCategory.Q.obj K.obj :=
  (DerivedCategory.quotientCompQhIso C).app K.obj

noncomputable def injectiveResolutionPlusSingleIso :
    (DerivedCategory.Plus.singleFunctor C 0).obj M ≅
      DerivedCategory.Plus.Q.obj (injectiveResolutionPlus I) :=
  DerivedCategory.Plus.ι.preimageIso
    ((DerivedCategory.singleFunctorIsoCompQ C 0).app M ≪≫
      DerivedCategory.Q.mapIso
        (HomologicalComplex.extendSingleIso ComplexShape.embeddingUpNat M 0 0 rfl).symm ≪≫
      asIso (DerivedCategory.Q.map (HomologicalComplex.extendMap I.ι ComplexShape.embeddingUpNat)) ≪≫
      (derivedPlusQInclusionIso (injectiveResolutionPlus I)).symm)
end Ladic
