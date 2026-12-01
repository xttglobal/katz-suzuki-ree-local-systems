/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.QuadraticASGenericDeck

/-! The extended cyclic generator in the infinity coordinates of the
generic field. Its square changes `w` by `z^(h+1)`.
-/

namespace Suzuki

variable {K : Type*} [Field K] [CharP K 2]

attribute [local instance] quadraticASGenericField

theorem quadraticASGenericU_add_one_ne_zero (n : ℕ) (a : K) (ha : a ≠ 0) :
    quadraticASGenericU (K := K) n + 1 ≠ 0 := by
  rw [← quadraticASGenericDeckGenerator_U n a ha]
  exact (map_ne_zero (quadraticASGenericDeckGenerator n a ha)).mpr (quadraticASGenericU_ne_zero n)

omit [CharP K 2] in
theorem quadraticASInfinity_one_add_Z (n : ℕ) :
    1 + quadraticASInfinityZ (K := K) n =
      (quadraticASGenericU n + 1) / quadraticASGenericU n := by
  rw [quadraticASInfinityZ]
  field_simp [quadraticASGenericU_ne_zero n]

theorem quadraticASInfinity_one_add_Z_ne_zero (n : ℕ) (a : K) (ha : a ≠ 0) :
    1 + quadraticASInfinityZ (K := K) n ≠ 0 := by
  rw [quadraticASInfinity_one_add_Z]
  exact div_ne_zero (quadraticASGenericU_add_one_ne_zero n a ha) (quadraticASGenericU_ne_zero n)

theorem quadraticASGenericDeckGenerator_Z (n : ℕ) (a : K) (ha : a ≠ 0) :
    quadraticASGenericDeckGenerator n a ha (quadraticASInfinityZ n) =
      quadraticASInfinityZ n / (1 + quadraticASInfinityZ n) := by
  rw [quadraticASInfinity_one_add_Z, quadraticASInfinityZ, map_inv₀, quadraticASGenericDeckGenerator_U]
  field_simp [quadraticASGenericU_ne_zero n, quadraticASGenericU_add_one_ne_zero n a ha]

theorem quadraticASGenericDeckGenerator_W (n : ℕ) (a : K) (ha : a ≠ 0) :
    quadraticASGenericDeckGenerator n a ha (quadraticASInfinityW n) =
      (quadraticASInfinityW n + quadraticASInfinityZ n) / (1 + quadraticASInfinityZ n) ^ (h n + 1) := by
  change quadraticASGenericDeckGenerator n a ha
    (quadraticASGenericV n * quadraticASInfinityZ n ^ (h n + 1)) = _
  rw [map_mul, map_pow, quadraticASGenericDeckGenerator_V, quadraticASGenericDeckGenerator_Z,
    div_pow, ← mul_div_assoc, add_mul]
  congr 1
  change quadraticASInfinityW n + quadraticASGenericU n ^ h n *
    (quadraticASGenericU n)⁻¹ ^ (h n + 1) = quadraticASInfinityW n + quadraticASInfinityZ n
  rw [inverse_power_cancel _ (quadraticASGenericU_ne_zero n), pow_one]
  rfl

theorem quadraticASGenericDeckGenerator_square_Z (n : ℕ) (a : K) (ha : a ≠ 0) :
    quadraticASGenericDeckGenerator n a ha
      (quadraticASGenericDeckGenerator n a ha (quadraticASInfinityZ n)) = quadraticASInfinityZ n := by
  rw [quadraticASInfinityZ, map_inv₀, map_inv₀, quadraticASGenericDeckGenerator_square_U]

theorem quadraticASGenericDeckGenerator_square_W (n : ℕ) (a : K) (ha : a ≠ 0) :
    quadraticASGenericDeckGenerator n a ha
      (quadraticASGenericDeckGenerator n a ha (quadraticASInfinityW n)) =
      quadraticASInfinityW n + quadraticASInfinityZ n ^ (h n + 1) := by
  rw [quadraticASInfinityW, map_mul, map_pow, map_mul, map_pow,
    quadraticASGenericDeckGenerator_square_V, quadraticASGenericDeckGenerator_square_Z,
    add_mul, one_mul]

theorem quadraticASGenericDeckGenerator_square_W_difference (n : ℕ) (a : K) (ha : a ≠ 0) :
    quadraticASGenericDeckGenerator n a ha
      (quadraticASGenericDeckGenerator n a ha (quadraticASInfinityW n)) - quadraticASInfinityW n =
      quadraticASInfinityZ n ^ (h n + 1) := by
  rw [quadraticASGenericDeckGenerator_square_W, add_sub_cancel_left]

end Suzuki
