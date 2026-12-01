/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.PrincipalRoot
public import Ree.TowerCoordinateAction

@[expose] public section

/-! Bounded changes of the Ree Borel quotient coordinate lift to the tower.
The principal root inherits the given wild/tame weights by uniqueness.
Identifying this quotient with the Gross curve remains separate. -/

namespace Ree.CoordinateChange

variable {K Γ : Type*} [Field K] [CharP K 3] [LinearOrderedCommGroupWithZero Γ]

theorem quotient_error_bound (v : Valuation K Γ) (n : ℕ) (S E : K)
    (hE : v E ≤ 1) : v (E / S ^ (q n - 1)) ≤ (v S ^ (q n - 1))⁻¹ := by
  rw [v.map_div, map_pow, div_eq_mul_inv]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hE (show 0 ≤ (v S ^ (q n - 1))⁻¹ from zero_le)

theorem quotient_error_lt_one (v : Valuation K Γ) (n : ℕ) (S E : K)
    (hS : 1 < v S) (hE : v E ≤ 1) : v (E / S ^ (q n - 1)) < 1 := by
  apply (quotient_error_bound v n S E hE).trans_lt
  apply (inv_lt_one₀ (pow_pos (zero_lt_one.trans hS) _)).mpr
  exact one_lt_pow₀ hS (by have := q_gt_one n; omega)

theorem quotient_root_exists (v : Valuation K Γ) [HenselianLocalRing v.valuationSubring]
    (n : ℕ) (S E : K) (hS : 1 < v S) (hE : v E ≤ 1) :
    ∃ u : K, u ^ (q n - 1) = 1 + E / S ^ (q n - 1) ∧ v (u - 1) < 1 ∧
      (S*u) ^ (q n - 1) = S ^ (q n - 1) + E ∧
      v (S*u-S) ≤ (v S ^ (q n - 2))⁻¹ := by
  obtain ⟨u, hu, hnear, hval⟩ := Ladic.valued_principal_root_exists v 3 (2*n+1)
    (q_gt_one n) (E / S ^ (q n - 1)) (quotient_error_lt_one v n S E hS hE)
  change u ^ (q n - 1) = 1 + E / S ^ (q n - 1) at hu
  have hSv : v S ≠ 0 := (zero_lt_one.trans hS).ne'
  have hS₀ : S ≠ 0 := v.ne_zero_iff.mp hSv
  refine ⟨u, hu, hnear, ?_, ?_⟩
  · rw [mul_pow, hu, mul_add, mul_one, mul_div_cancel₀ E (pow_ne_zero _ hS₀)]
  · rw [show S*u-S = S*(u-1) by ring, map_mul, hval]
    apply (mul_le_mul_of_nonneg_left (quotient_error_bound v n S E hE) zero_le).trans_eq
    rw [show q n - 1 = (q n - 2) + 1 by have := q_gt_one n; omega,
      pow_succ, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hSv, one_mul]

/-- If the quotient and its bounded error are fixed, the lifted parameter
inherits any specified weight of S. This includes wild weight one. -/
theorem quotient_root_weight (v : Valuation K Γ) (n : ℕ) (S E u η : K)
    (hS : 1 < v S) (hE : v E ≤ 1)
    (hu : u ^ (q n - 1) = 1 + E / S ^ (q n - 1)) (hnear : v (u-1) < 1)
    (f : K →+* K) (hf : ∀ a, v (f a) = v a)
    (hfS : f S = η * S) (hfT : f (S ^ (q n - 1)) = S ^ (q n - 1)) (hfE : f E = E) :
    f (S*u) = η * (S*u) := by
  have hfb : f (E / S ^ (q n - 1)) = E / S ^ (q n - 1) := by
    rw [map_div₀, hfE, hfT]
  have hfu := Ladic.principal_root_fixed v 3 (2*n+1) (q_gt_one n) hu hnear
    (quotient_error_lt_one v n S E hS hE) f hf hfb
  rw [map_mul, hfS, hfu, mul_assoc]

/-- A bounded quotient-coordinate perturbation produces a nearby tower in
the original field. The root remains available for the equivariance theorem. -/
theorem tower_of_bounded_quotient_change (v : Valuation K Γ)
    [HenselianLocalRing v.valuationSubring] {n : ℕ} (hn : 1 ≤ n) (S E : K)
    (x : Coordinates K) (hx : IsSolution n S x) (hS : 1 < v S) (hE : v E ≤ 1) :
    ∃ (u : K) (y : Coordinates K),
      u ^ (q n - 1) = 1 + E / S ^ (q n - 1) ∧ v (u-1) < 1 ∧
      (S*u) ^ (q n - 1) = S ^ (q n - 1) + E ∧
      IsSolution n (S*u) y ∧ Close v y x := by
  obtain ⟨u, hu, hnear, hquot, hbound⟩ := quotient_root_exists v n S E hS hE
  obtain ⟨y, hy, hc, _⟩ := exists_corrected v hn S (S*u-S) x hx hS hbound
  refine ⟨u, y, hu, hnear, hquot, ?_, hc⟩
  rw [show S + (S*u-S) = S*u by ring] at hy
  exact hy

end Ree.CoordinateChange
