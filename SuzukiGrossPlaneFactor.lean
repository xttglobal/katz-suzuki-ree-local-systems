/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiGrossMonodromyMarked
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.RingTheory.TensorProduct.Basic

/-! The plane coordinates on a completed branch of the Suzuki cover.
The tensor product of the global function field with the completed
base surjects onto each completed field factor. The marked Borel's
affine action on the first plane coordinate supplies the invariant. -/
noncomputable section
namespace Suzuki.GrossMonodromy
open scoped TensorProduct

section Generation
variable {K₀ K F L : Type} [Field K₀] [Field K] [Field F] [Field L]
  [Algebra K₀ K] [Algebra K₀ F] [Algebra F L] [Algebra K₀ L] [IsScalarTower K₀ F L]
  (π : F ⊗[K₀] K →ₐ[F] L)

def factorMap : K →ₐ[K₀] L := (π.restrictScalars K₀).comp Algebra.TensorProduct.includeRight

/-- The two coordinates that generate the global field generate every
completed factor over its completed base. -/
theorem completedFactorGenerated (onto : Function.Surjective π) (r z : K)
    (global : IntermediateField.adjoin K₀ ({r, z} : Set K) = ⊤) :
    IntermediateField.adjoin F ({factorMap π r, factorMap π z} : Set L) = ⊤ := by
  let A := IntermediateField.adjoin F ({factorMap π r, factorMap π z} : Set L)
  have right (b : K) : factorMap π b ∈ A := by
    let B := (A.restrictScalars K₀).comap (factorMap π)
    have gen : IntermediateField.adjoin K₀ ({r, z} : Set K) ≤ B := by
      apply IntermediateField.adjoin_le_iff.mpr
      rintro _ (rfl | hb)
      · exact IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)
      · rw [Set.mem_singleton_iff] at hb
        subst hb
        exact IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    rw [global] at gen
    exact gen (show b ∈ (⊤ : IntermediateField K₀ K) from trivial)
  apply top_unique
  intro x hx
  clear hx
  obtain ⟨t, rfl⟩ := onto x
  induction t using TensorProduct.induction_on with
  | zero => simpa only [map_zero] using A.zero_mem
  | tmul a b =>
    have ht : a ⊗ₜ[K₀] b = algebraMap F (F ⊗[K₀] K) a * (1 ⊗ₜ[K₀] b) := by
      simp [Algebra.TensorProduct.algebraMap_apply]
    rw [ht, map_mul, π.commutes]
    exact A.mul_mem (A.algebraMap_mem a) (right b)
  | add x y hx hy => simpa only [map_add] using A.add_mem hx hy
end Generation

section Invariant
variable {F L : Type} [Field F] [Field L] [CharP L 2] [Algebra F L]
  [FiniteDimensional F L] [IsGalois F L] (n : ℕ) (c : SuzukiField n →+* L)

/-- Every Borel automorphism sends R to ηR+a. Thus the quantity
(R^q+R)^(q−1) descends to the completed quotient field. -/
theorem markedInvariant (R : L)
    (affine : ∀ σ : L ≃ₐ[F] L, ∃ (η : (SuzukiField n)ˣ) (a : SuzukiField n),
      σ R = c (η : SuzukiField n) * R + c a) :
    ∃ U : F, algebraMap F L U = (R ^ q n + R) ^ (q n - 1) := by
  apply (IsGalois.mem_range_algebraMap_iff_fixed _).mpr
  intro σ
  obtain ⟨η, a, h⟩ := affine σ
  have powUnit : (η : SuzukiField n) ^ (q n - 1) = 1 := by
    letI := Fintype.ofFinite (SuzukiField n)
    rw [← field_card, Nat.card_eq_fintype_card]
    exact FiniteField.pow_card_sub_one_eq_one _ η.ne_zero
  rw [map_pow, map_add, map_pow, h, add_pow_q, mul_pow,
    ← map_pow, ← map_pow, field_pow_q, field_pow_q, add_add_add_comm,
    CharTwo.add_self_eq_zero, add_zero, ← mul_add, mul_pow, ← map_pow, powUnit, map_one, one_mul]
end Invariant

section Plane
variable {k K₀ K L : Type} [Field k] [CharP k 2] [Field K₀] [Field K] [Field L] [CharP L 2]
  [Algebra K₀ K] [Algebra K₀ (LaurentSeries k)] [Algebra (LaurentSeries k) L]
  [Algebra K₀ L] [IsScalarTower K₀ (LaurentSeries k) L]
  [FiniteDimensional (LaurentSeries k) L] [IsGalois (LaurentSeries k) L]
  (n : ℕ) (c : SuzukiField n →+* K)
  (π : LaurentSeries k ⊗[K₀] K →ₐ[LaurentSeries k] L)

def grossPlaneCoordinatesOfMarkedAction (onto : Function.Surjective π) (r z : K)
    (equation : z ^ q n + z = r ^ h n * (r ^ q n + r))
    (generates : IntermediateField.adjoin K₀ ({r, z} : Set K) = ⊤)
    (action : ∀ σ : L ≃ₐ[LaurentSeries k] L, ∃ (η : (SuzukiField n)ˣ) (a : SuzukiField n),
      σ (factorMap π r) = factorMap π (c η * r + c a))
    (v : Valuation L (WithZero (Multiplicative ℤ)))
    (pole : v (factorMap π r) = WithZero.exp (q n : ℤ))
    (ramification : ∀ x : LaurentSeries k,
      v (algebraMap (LaurentSeries k) L x) = Valued.v x ^ (q n ^ 2 * (q n - 1))) :
    GrossPlaneCoordinates (k := k) (L := L) n := by
  let b := factorMap π
  have affine (σ : L ≃ₐ[LaurentSeries k] L) : ∃ (η : (SuzukiField n)ˣ) (a : SuzukiField n),
      σ (b r) = (b.toRingHom.comp c) η * b r + (b.toRingHom.comp c) a := by
    obtain ⟨η, a, he⟩ := action σ
    refine ⟨η, a, ?_⟩
    change σ (factorMap π r) = factorMap π (c (η : SuzukiField n)) * factorMap π r + factorMap π (c a)
    simpa only [map_add, map_mul] using he
  let inv := markedInvariant (F := LaurentSeries k) n (b.toRingHom.comp c) (b r) affine
  refine ⟨inv.choose, b r, b z, ?_, inv.choose_spec, completedFactorGenerated π onto r z generates,
    v, pole, ramification _⟩
  simpa only [map_add, map_mul, map_pow] using congrArg b equation
end Plane

end Suzuki.GrossMonodromy
