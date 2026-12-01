/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.FiniteEtaleFundamentalFieldEndomorphism
public import Mathlib.FieldTheory.Normal.Basic
public import Mathlib.Data.Set.Finite.Range

/-! The field endomorphism reconstructed from finite-etale monodromy is
bijective by normal algebraic field theory. Over a finite constant field it
reproduces the action on every finite etale algebra embedding, not only on the
selected canonical finite-subfield points. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry
open scoped IntermediateField
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {k Ω : Type u} [Field k] [Field Ω] [IsSepClosed Ω]
  [Algebra k Ω] [Algebra.IsSeparable k Ω] [Normal k Ω]

/-- Finite-etale fiber automorphisms give constant-field Galois
automorphisms; normality proves bijectivity. -/
def finiteEtaleFundamentalFieldAutomorphism
    (α : FiniteEtaleFundamentalGroup (Spec.map (CommRingCat.ofHom (algebraMap k Ω)))) :
    Ω ≃ₐ[k] Ω :=
  AlgEquiv.ofBijective (finiteEtaleFundamentalFieldEndomorphism α)
    (AlgHom.normal_bijective k Ω Ω (finiteEtaleFundamentalFieldEndomorphism α))

local instance finiteSeparableIntermediateEtaleComparison
    (E : IntermediateField k Ω) [FiniteDimensional k E] : Algebra.Etale k E := by
  letI : Algebra.IsSeparable k E :=
    Algebra.IsSeparable.of_algHom k Ω (IntermediateField.val E)
  letI : Algebra.FormallyEtale k E := Algebra.FormallyEtale.of_isSeparable k E
  letI : Algebra.FinitePresentation k E := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  exact {}

/-- The reconstructed Galois automorphism agrees with the fiber action on every
embedding of every finite etale algebra over the finite constant field. The
finite image field and factorization are built from the embedding. -/
theorem finiteEtaleFundamentalFieldAutomorphism_embeddingAction
    [Fintype k] {A : Type u} [CommRing A] [Algebra k A]
    [Module.Finite k A] [Algebra.Etale k A]
    (α : FiniteEtaleFundamentalGroup (Spec.map (CommRingCat.ofHom (algebraMap k Ω))))
    (f : A →ₐ[k] Ω) :
    (finiteEtaleFundamentalFieldAutomorphism α).toAlgHom.comp f =
      finiteEtaleFundamentalAlgebraEmbeddingAction α f := by
  letI : Finite A := Finite.of_injective (Module.finBasis k A).equivFun
    (Module.finBasis k A).equivFun.injective
  let E := IntermediateField.adjoin k (Set.range f)
  letI : FiniteDimensional k E := IntermediateField.finiteDimensional_adjoin
    (fun x _ => (Algebra.IsSeparable.isSeparable k x).isIntegral)
  have hf : ∀ x : A, f x ∈ E := fun x =>
    IntermediateField.subset_adjoin k (Set.range f) ⟨x, rfl⟩
  let f' : A →ₐ[k] E := f.codRestrict E.toSubalgebra hf
  have hfac : (IntermediateField.val E).comp f' = f := rfl
  have ht := finiteEtaleFundamentalAlgebraEmbeddingAction_natural α f'
    (IntermediateField.val E)
  rw [hfac] at ht
  apply AlgHom.ext
  intro x
  change finiteEtaleFundamentalFieldEndomorphism α (f x) =
    finiteEtaleFundamentalAlgebraEmbeddingAction α f x
  have he := finiteEtaleFundamentalFieldEndomorphism_finiteSubfield α E (f' x)
  exact he.trans (AlgHom.congr_fun ht x).symm

end Ladic
