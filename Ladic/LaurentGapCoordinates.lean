/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.LaurentSupportWindow
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Exact finite gap between two Laurent lattices. The coordinate map and its
section are independent constructions. The quotient has one coordinate for
each surviving exponent, rather than an assumed dimension. -/

@[expose] public noncomputable section
namespace Ladic
open LaurentPolynomial
variable (K : Type*) [Field K] (d : ℕ)

def laurentGapProjection : LaurentPolynomial K →ₗ[K] (Fin d → K) where
  toFun p i := p.coeff (-((i.val + 1 : ℕ) : ℤ))
  map_add' p q := by funext i; rfl
  map_smul' a p := by funext i; rfl

def laurentGapSection : (Fin d → K) →ₗ[K] LaurentPolynomial K where
  toFun f := ∑ i : Fin d, LaurentPolynomial.C (f i) * T (-((i.val + 1 : ℕ) : ℤ))
  map_add' f g := by
    simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  map_smul' a f := by
    simp only [Pi.smul_apply, smul_eq_mul, map_mul,
      Algebra.smul_def, C_eq_algebraMap, mul_assoc, RingHom.id_apply, ← Finset.mul_sum]

theorem laurentGapProjection_section (f : Fin d → K) :
    laurentGapProjection K d (laurentGapSection K d f) = f := by
  funext i
  change (∑ j : Fin d, C (f j) * T (-((j.val + 1 : ℕ) : ℤ))).coeff
    (-((i.val + 1 : ℕ) : ℤ)) = f i
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  change (∑ j : Fin d, (C (f j) * T (-((j.val + 1 : ℕ) : ℤ))).coeff
    (-((i.val + 1 : ℕ) : ℤ))) = f i
  have h (j : Fin d) :
      (C (f j) * T (-((j.val + 1 : ℕ) : ℤ))).coeff (-((i.val + 1 : ℕ) : ℤ)) =
        if j = i then f j else 0 := by
    rw [← single_eq_C_mul_T]
    simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases he : j = i
    · subst j
      simp
    · have hz : -((j.val + 1 : ℕ) : ℤ) ≠ -((i.val + 1 : ℕ) : ℤ) := by
        intro hz
        apply he
        apply Fin.ext
        omega
      simp only [hz, if_false, if_neg he]
  simp_rw [h]
  simp

theorem laurentGapProjection_surjective : Function.Surjective (laurentGapProjection K d) :=
  fun f => ⟨laurentGapSection K d f, laurentGapProjection_section K d f⟩

def laurentGapTails : Submodule K (LaurentPolynomial K) :=
  laurentBelow K 0 ⊔ laurentAbove K (-((d + 1 : ℕ) : ℤ))

theorem laurentGapTails_mem_iff (p : LaurentPolynomial K) :
    p ∈ laurentGapTails K d ↔ ∀ i : Fin d, p.coeff (-((i.val + 1 : ℕ) : ℤ)) = 0 := by
  have hsup : laurentGapTails K d =
      AddMonoidAlgebra.supported K K
        (Set.Ici (0 : ℤ) ∪ Set.Iic (-((d + 1 : ℕ) : ℤ))) := by
    simp only [laurentGapTails, laurentBelow, laurentAbove,
      AddMonoidAlgebra.supported_eq_map, Finsupp.supported_union, Submodule.map_sup]
  rw [hsup, AddMonoidAlgebra.mem_supported']
  constructor
  · intro h i
    apply h
    simp only [Set.mem_union, Set.mem_Ici, Set.mem_Iic, not_or]
    constructor <;> omega
  · intro h z hz
    simp only [Set.mem_union, Set.mem_Ici, Set.mem_Iic, not_or, not_le] at hz
    let i : Fin d := ⟨Int.toNat (-z - 1), by omega⟩
    have hi : -((i.val + 1 : ℕ) : ℤ) = z := by
      dsimp [i]
      omega
    simpa only [hi] using h i

theorem laurentGapProjection_ker :
    (laurentGapProjection K d).ker = laurentGapTails K d := by
  ext p
  rw [LinearMap.mem_ker, laurentGapTails_mem_iff]
  exact funext_iff

def laurentGapQuotientEquiv :
    (LaurentPolynomial K ⧸ laurentGapTails K d) ≃ₗ[K] (Fin d → K) :=
  (Submodule.quotEquivOfEq _ _ (laurentGapProjection_ker K d).symm).trans
    ((laurentGapProjection K d).quotKerEquivOfSurjective (laurentGapProjection_surjective K d))

instance laurentGapQuotient_finite :
    Module.Finite K (LaurentPolynomial K ⧸ laurentGapTails K d) :=
  Module.Finite.of_injective (laurentGapQuotientEquiv K d).toLinearMap
    (laurentGapQuotientEquiv K d).injective

theorem laurentGapQuotient_finrank :
    Module.finrank K (LaurentPolynomial K ⧸ laurentGapTails K d) = d := by
  rw [(laurentGapQuotientEquiv K d).finrank_eq]
  simp

end Ladic
