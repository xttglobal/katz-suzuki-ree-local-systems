/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.FiniteEtaleFundamentalFieldEmbeddingAction
public import Mathlib.RingTheory.Etale.Field
public import Mathlib.FieldTheory.PrimitiveElement

/-! A finite-etale fundamental-group automorphism reconstructs an algebra
endomorphism of a separable algebraic closure. Its finite subfield embeddings
are obtained from the Spec-valued fiber action, and ring compatibility is
derived from naturality. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry
open scoped IntermediateField
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {k Ω : Type u} [Field k] [Field Ω] [IsSepClosed Ω]
  [Algebra k Ω] [Algebra.IsSeparable k Ω]

local instance finiteSeparableIntermediateEtale
    (E : IntermediateField k Ω) [FiniteDimensional k E] : Algebra.Etale k E := by
  letI : Algebra.IsSeparable k E :=
    Algebra.IsSeparable.of_algHom k Ω (IntermediateField.val E)
  letI : Algebra.FormallyEtale k E := Algebra.FormallyEtale.of_isSeparable k E
  letI : Algebra.FinitePresentation k E := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  exact {}

/-- The algebra endomorphism reconstructed from the finite-etale fiber
automorphism. Every field element is evaluated in its finite separable simple
subfield, and the common primitive-element field proves the ring laws. -/
def finiteEtaleFundamentalFieldEndomorphism
    (α : FiniteEtaleFundamentalGroup (Spec.map (CommRingCat.ofHom (algebraMap k Ω)))) :
    Ω →ₐ[k] Ω := by
  let g (x : Ω) : k⟮x⟯ →ₐ[k] Ω := by
    letI := IntermediateField.adjoin.finiteDimensional
      (Algebra.IsSeparable.isSeparable k x).isIntegral
    exact finiteEtaleFundamentalAlgebraEmbeddingAction α (IntermediateField.val k⟮x⟯)
  have hg : ∀ x y (h : x ∈ k⟮y⟯),
      g y ⟨x, h⟩ = g x (IntermediateField.AdjoinSimple.gen k x) := by
    intro x y h
    letI := IntermediateField.adjoin.finiteDimensional
      (Algebra.IsSeparable.isSeparable k x).isIntegral
    letI := IntermediateField.adjoin.finiteDimensional
      (Algebra.IsSeparable.isSeparable k y).isIntegral
    have e : k⟮x⟯ ≤ k⟮y⟯ := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ rfl
      exact h
    have ht := finiteEtaleFundamentalAlgebraEmbeddingAction_natural α
      (IntermediateField.inclusion e) (IntermediateField.val k⟮y⟯)
    have hv : (IntermediateField.val k⟮y⟯).comp (IntermediateField.inclusion e) =
        IntermediateField.val k⟮x⟯ := rfl
    rw [hv] at ht
    exact (AlgHom.congr_fun ht (IntermediateField.AdjoinSimple.gen k x)).symm
  have H : ∀ x y : Ω, ∃ z : Ω, x ∈ k⟮z⟯ ∧ y ∈ k⟮z⟯ := by
    intro x y
    have : FiniteDimensional k k⟮x, y⟯ := by
      apply IntermediateField.finiteDimensional_adjoin
      intro z _
      exact (Algebra.IsSeparable.isSeparable k z).isIntegral
    have := Algebra.IsSeparable.of_algHom k Ω (IntermediateField.val k⟮x, y⟯)
    obtain ⟨⟨z, hz⟩, he⟩ := Field.exists_primitive_element k k⟮x, y⟯
    apply_fun (IntermediateField.map (IntermediateField.val _)) at he
    rw [IntermediateField.adjoin_map, ← AlgHom.fieldRange_eq_map] at he
    simp only [IntermediateField.coe_val, Set.image_singleton,
      IntermediateField.fieldRange_val] at he
    exact ⟨z, he ▸ IntermediateField.subset_adjoin k {x, y} (by simp),
      he ▸ IntermediateField.subset_adjoin k {x, y} (by simp)⟩
  refine {
    toFun := fun x => g x (IntermediateField.AdjoinSimple.gen k x)
    map_one' := ?_
    map_mul' := ?_
    map_zero' := ?_
    map_add' := ?_
    commutes' := ?_ }
  · change g 1 1 = 1
    exact map_one _
  · intro x y
    obtain ⟨z, hx, hy⟩ := H x y
    simp only [← hg _ _ hx, ← hg _ _ hy, ← map_mul, ← hg _ _ (mul_mem hx hy)]
    rfl
  · change g 0 0 = 0
    exact map_zero _
  · intro x y
    obtain ⟨z, hx, hy⟩ := H x y
    simp only [← hg _ _ hx, ← hg _ _ hy, ← map_add, ← hg _ _ (add_mem hx hy)]
    rfl
  · intro r
    change g _ (algebraMap k _ r) = _
    exact AlgHom.commutes _ r

/-- The reconstructed field endomorphism agrees with the action on every finite
subfield, not only on the selected simple-field test objects. -/
theorem finiteEtaleFundamentalFieldEndomorphism_finiteSubfield
    (α : FiniteEtaleFundamentalGroup (Spec.map (CommRingCat.ofHom (algebraMap k Ω))))
    (E : IntermediateField k Ω) [FiniteDimensional k E] (x : E) :
    finiteEtaleFundamentalFieldEndomorphism α (x : Ω) =
      finiteEtaleFundamentalAlgebraEmbeddingAction α (IntermediateField.val E) x := by
  letI := IntermediateField.adjoin.finiteDimensional
    (Algebra.IsSeparable.isSeparable k (x : Ω)).isIntegral
  have e : k⟮(x : Ω)⟯ ≤ E := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ rfl
    exact x.property
  have ht := finiteEtaleFundamentalAlgebraEmbeddingAction_natural α
    (IntermediateField.inclusion e) (IntermediateField.val E)
  have hv : (IntermediateField.val E).comp (IntermediateField.inclusion e) =
      IntermediateField.val k⟮(x : Ω)⟯ := rfl
  rw [hv] at ht
  exact AlgHom.congr_fun ht (IntermediateField.AdjoinSimple.gen k (x : Ω))

end Ladic
