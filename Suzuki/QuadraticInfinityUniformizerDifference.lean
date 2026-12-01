/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.QuadraticInfinityLocalAutomorphism

/-! Exact valuations of the differences of the infinity uniformizer
under the cyclic generator and its square. These use the local
automorphism and the DVR's additive valuation.
-/

namespace Suzuki

open IsDiscreteValuationRing

theorem dvr_addVal_ringEquiv {R S : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CommRing S] [IsDomain S] [IsDiscreteValuationRing S] (f : R ≃+* S) (x : R) :
    addVal S (f x) = addVal R x := by
  by_cases hx : x = 0
  · simp only [hx, map_zero, addVal_zero]
  obtain ⟨π, hπ⟩ := exists_irreducible R
  obtain ⟨m, u, rfl⟩ := eq_unit_mul_pow_irreducible hx hπ
  have hπ' : Irreducible (f π) := hπ.map f.toMulEquiv
  rw [map_mul, map_pow, addVal_mul, (addVal_eq_zero_iff.mpr (u.isUnit.map f)), zero_add,
    hπ'.addVal_pow, addVal_def' u hπ]

variable {K : Type*} [Field K] [CharP K 2]

noncomputable def quadraticInfinityDifferenceFactor (n : ℕ) : QuadraticInfinityLocalRing K n :=
  1 + quadraticInfinityLocalW n + quadraticInfinityLocalW n * quadraticInfinityLocalZ n ^ (h n - 1) +
    quadraticInfinityLocalW n * quadraticInfinityLocalZ n ^ h n

omit [CharP K 2] in
theorem quadraticInfinityDifferenceFactor_reduction (n : ℕ) :
    quadraticInfinityLocalReduction (K := K) n (quadraticInfinityDifferenceFactor n) = 1 := by
  simp only [quadraticInfinityDifferenceFactor, map_add, map_one, map_mul,
    quadraticInfinityLocalReduction_W, zero_mul, add_zero]

omit [CharP K 2] in
theorem quadraticInfinityDifferenceFactor_isUnit (n : ℕ) :
    IsUnit (quadraticInfinityDifferenceFactor (K := K) n) := by
  rw [quadraticInfinityLocal_isUnit_iff, quadraticInfinityDifferenceFactor_reduction]
  exact one_ne_zero

theorem quadraticInfinityLocal_one_add_Z_pow (n : ℕ) :
    (1 + quadraticInfinityLocalZ (K := K) n) ^ (h n + 1) =
      1 + quadraticInfinityLocalZ n + quadraticInfinityLocalZ n ^ h n +
        quadraticInfinityLocalZ n ^ (h n + 1) := by
  rw [pow_succ, h, add_pow_char_pow, one_pow]
  ring

theorem quadraticInfinityLocal_difference_numerator (n : ℕ) :
    quadraticInfinityLocalW (K := K) n + quadraticInfinityLocalZ n -
        quadraticInfinityLocalW n * (1 + quadraticInfinityLocalZ n) ^ (h n + 1) =
      quadraticInfinityLocalZ n * quadraticInfinityDifferenceFactor n := by
  have hp : h n - 1 + 1 = h n := by
    have hh : 0 < h n := by simp [h]
    omega
  have hz : quadraticInfinityLocalZ (K := K) n ^ h n =
      quadraticInfinityLocalZ n * quadraticInfinityLocalZ n ^ (h n - 1) := by
    rw [← pow_succ', hp]
  rw [quadraticInfinityLocal_one_add_Z_pow, quadraticInfinityDifferenceFactor, pow_succ, hz]
  ring_nf
  simp only [CharTwo.neg_eq, sub_eq_add_neg]

theorem quadraticInfinityLocalDeckEquiv_W_difference (n : ℕ) :
    quadraticInfinityLocalDeckEquiv (K := K) n (quadraticInfinityLocalW n) - quadraticInfinityLocalW n =
      quadraticInfinityLocalZ n * quadraticInfinityDifferenceFactor n *
        Ring.inverse (1 + quadraticInfinityLocalZ n) ^ (h n + 1) := by
  have hu := quadraticInfinityLocal_one_add_Z_isUnit (K := K) n
  have hi : Ring.inverse (1 + quadraticInfinityLocalZ (K := K) n) ^ (h n + 1) *
      (1 + quadraticInfinityLocalZ n) ^ (h n + 1) = 1 := by
    rw [← mul_pow, Ring.inverse_mul_cancel _ hu, one_pow]
  apply mul_right_cancel₀ (pow_ne_zero (h n + 1) hu.ne_zero)
  rw [quadraticInfinityLocalDeckEquiv_W, quadraticInfinityLocalShiftW]
  calc
    _ = (quadraticInfinityLocalW n + quadraticInfinityLocalZ n) *
          (Ring.inverse (1 + quadraticInfinityLocalZ n) ^ (h n + 1) *
            (1 + quadraticInfinityLocalZ n) ^ (h n + 1)) -
          quadraticInfinityLocalW n * (1 + quadraticInfinityLocalZ n) ^ (h n + 1) := by ring
    _ = quadraticInfinityLocalZ n * quadraticInfinityDifferenceFactor n := by
      rw [hi, mul_one, quadraticInfinityLocal_difference_numerator]
    _ = _ := by rw [mul_assoc, mul_assoc, hi, mul_one]

theorem quadraticInfinityLocalDeckEquiv_W_difference_associated (n : ℕ) :
    Associated (quadraticInfinityLocalZ (K := K) n)
      (quadraticInfinityLocalDeckEquiv n (quadraticInfinityLocalW n) - quadraticInfinityLocalW n) := by
  have hu : IsUnit (quadraticInfinityDifferenceFactor (K := K) n *
      Ring.inverse (1 + quadraticInfinityLocalZ n) ^ (h n + 1)) :=
    (quadraticInfinityDifferenceFactor_isUnit n).mul
      ((quadraticInfinityLocal_one_add_Z_isUnit n).ringInverse.pow _)
  obtain ⟨u, hu⟩ := hu
  refine ⟨u, ?_⟩
  rw [hu, quadraticInfinityLocalDeckEquiv_W_difference, mul_assoc]

theorem quadraticInfinityLocalDeckEquiv_W_difference_addVal (n : ℕ) :
    addVal (QuadraticInfinityLocalRing K n)
      (quadraticInfinityLocalDeckEquiv n (quadraticInfinityLocalW n) - quadraticInfinityLocalW n) = 2 := by
  rw [← (addVal_eq_iff_associated _ _).mpr (quadraticInfinityLocalDeckEquiv_W_difference_associated n)]
  exact quadraticInfinityLocalZ_addVal n

theorem quadraticInfinityLocalDeckEquiv_square_W_difference (n : ℕ) :
    quadraticInfinityLocalDeckEquiv (K := K) n
      (quadraticInfinityLocalDeckEquiv n (quadraticInfinityLocalW n)) - quadraticInfinityLocalW n =
      quadraticInfinityLocalZ n ^ (h n + 1) := by
  rw [quadraticInfinityLocalDeckEquiv_square_W, add_sub_cancel_left]

theorem quadraticInfinityLocalDeckEquiv_square_W_difference_addVal (n : ℕ) :
    addVal (QuadraticInfinityLocalRing K n)
      (quadraticInfinityLocalDeckEquiv n
        (quadraticInfinityLocalDeckEquiv n (quadraticInfinityLocalW n)) - quadraticInfinityLocalW n) =
      (2 * h n + 2 : ℕ) := by
  rw [quadraticInfinityLocalDeckEquiv_square_W_difference, addVal_pow, quadraticInfinityLocalZ_addVal]
  simp only [nsmul_eq_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  ring

theorem quadraticInfinityLocalDeckEquiv_addVal (n : ℕ) (x : QuadraticInfinityLocalRing K n) :
    addVal (QuadraticInfinityLocalRing K n) (quadraticInfinityLocalDeckEquiv n x) =
      addVal (QuadraticInfinityLocalRing K n) x :=
  dvr_addVal_ringEquiv (quadraticInfinityLocalDeckEquiv n).toRingEquiv x

theorem quadraticInfinityLocalDeckEquiv_cube_W_difference_addVal (n : ℕ) :
    addVal (QuadraticInfinityLocalRing K n)
      (quadraticInfinityLocalDeckEquiv n (quadraticInfinityLocalDeckEquiv n
        (quadraticInfinityLocalDeckEquiv n (quadraticInfinityLocalW n))) - quadraticInfinityLocalW n) = 2 := by
  rw [← quadraticInfinityLocalDeckEquiv_addVal n, map_sub]
  have hh : quadraticInfinityLocalDeckEquiv (K := K) n (quadraticInfinityLocalDeckEquiv n
      (quadraticInfinityLocalDeckEquiv n (quadraticInfinityLocalDeckEquiv n (quadraticInfinityLocalW n)))) =
      quadraticInfinityLocalW n := quadraticInfinityLocalDeckHom_fourfold n _
  rw [hh, show quadraticInfinityLocalW n - quadraticInfinityLocalDeckEquiv n (quadraticInfinityLocalW n) =
      -(quadraticInfinityLocalDeckEquiv n (quadraticInfinityLocalW n) - quadraticInfinityLocalW n) by abel,
    AddValuation.map_neg, quadraticInfinityLocalDeckEquiv_W_difference_addVal]

end Suzuki
