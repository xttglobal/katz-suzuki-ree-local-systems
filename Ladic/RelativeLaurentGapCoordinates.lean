/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Algebra.MonoidAlgebra.Support
public import Mathlib.Data.Int.Interval
public import Mathlib.LinearAlgebra.Isomorphisms

/-! Exact finite gap between two Laurent lattices. The coordinate map and its
section are independent constructions. The quotient has one coordinate for
each surviving exponent over arbitrary, possibly nonreduced rings. -/

@[expose] public noncomputable section
namespace Ladic
open LaurentPolynomial
variable (K : Type*) [CommRing K] (d : ℕ)

def relativeLaurentGapProjection : LaurentPolynomial K →ₗ[K] (Fin d → K) where
  toFun p i := p.coeff (-((i.val + 1 : ℕ) : ℤ))
  map_add' p q := by funext i; rfl
  map_smul' a p := by funext i; rfl

def relativeLaurentGapSection : (Fin d → K) →ₗ[K] LaurentPolynomial K where
  toFun f := ∑ i : Fin d, LaurentPolynomial.C (f i) * T (-((i.val + 1 : ℕ) : ℤ))
  map_add' f g := by
    simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  map_smul' a f := by
    simp only [Pi.smul_apply, smul_eq_mul, map_mul,
      Algebra.smul_def, C_eq_algebraMap, mul_assoc, RingHom.id_apply, ← Finset.mul_sum]

theorem relativeLaurentGapProjection_section (f : Fin d → K) :
    relativeLaurentGapProjection K d (relativeLaurentGapSection K d f) = f := by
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

theorem relativeLaurentGapProjection_surjective : Function.Surjective (relativeLaurentGapProjection K d) :=
  fun f => ⟨relativeLaurentGapSection K d f, relativeLaurentGapProjection_section K d f⟩

def relativeLaurentGapTails : Submodule K (LaurentPolynomial K) :=
  AddMonoidAlgebra.supported K K (Set.Ici (0 : ℤ)) ⊔
    AddMonoidAlgebra.supported K K (Set.Iic (-((d + 1 : ℕ) : ℤ)))

theorem relativeLaurentGapTails_mem_iff (p : LaurentPolynomial K) :
    p ∈ relativeLaurentGapTails K d ↔ ∀ i : Fin d, p.coeff (-((i.val + 1 : ℕ) : ℤ)) = 0 := by
  have hsup : relativeLaurentGapTails K d =
      AddMonoidAlgebra.supported K K
        (Set.Ici (0 : ℤ) ∪ Set.Iic (-((d + 1 : ℕ) : ℤ))) := by
    simp only [relativeLaurentGapTails,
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

theorem relativeLaurentGapProjection_ker :
    (relativeLaurentGapProjection K d).ker = relativeLaurentGapTails K d := by
  ext p
  rw [LinearMap.mem_ker, relativeLaurentGapTails_mem_iff]
  exact funext_iff

def relativeLaurentGapQuotientEquiv :
    (LaurentPolynomial K ⧸ relativeLaurentGapTails K d) ≃ₗ[K] (Fin d → K) :=
  (Submodule.quotEquivOfEq _ _ (relativeLaurentGapProjection_ker K d).symm).trans
    ((relativeLaurentGapProjection K d).quotKerEquivOfSurjective (relativeLaurentGapProjection_surjective K d))

end Ladic
