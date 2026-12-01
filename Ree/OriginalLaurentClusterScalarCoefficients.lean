/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.OriginalLaurentCriticalClusterScalars

/- The source's lambda and mu are constructed in the original tower.
Their finite-field descent and the exact phase coordinate conversion
are conclusions, rather than supplied coefficient equations. -/
noncomputable section
namespace Ree.LaurentTower
set_option autoImplicit false

theorem originalClusterDelta_even_pow_q (n d : ℕ) (hd : Even d) :
    (originalClusterNativeDelta n ^ d) ^ q n = originalClusterNativeDelta n ^ d := by
  rw [← pow_mul, Nat.mul_comm d (q n), pow_mul, originalClusterNativeDelta_pow_q,
    neg_pow, hd.neg_one_pow, one_mul]

theorem even_three_h_add_one (n : ℕ) : Even (3 * h n + 1) := by
  obtain ⟨j, hj⟩ := even_h_sub_one n
  have hp := h_pos n
  exact ⟨3 * j + 2, by omega⟩

theorem even_three_h_add_three (n : ℕ) : Even (3 * h n + 3) := by
  obtain ⟨j, hj⟩ := even_h_sub_one n
  have hp := h_pos n
  exact ⟨3 * j + 3, by omega⟩

def originalClusterMu (n : ℕ) (eta : (FiniteConstants n)ˣ) : Extension n :=
  originalClusterNativeDelta n ^ (3 * h n + 3) * constantEmbedding n eta.val

def originalClusterLambda (n : ℕ) (eta : (FiniteConstants n)ˣ) : Extension n :=
  -(originalClusterNativeDelta n ^ (3 * h n + 1) * constantEmbedding n eta.val ^ h n)

theorem originalClusterMu_pow_q (n : ℕ) (eta : (FiniteConstants n)ˣ) :
    originalClusterMu n eta ^ q n = originalClusterMu n eta := by
  rw [originalClusterMu, mul_pow,
    originalClusterDelta_even_pow_q n _ (even_three_h_add_three n), constant_pow_q]

theorem originalClusterLambda_pow_q (n : ℕ) (eta : (FiniteConstants n)ˣ) :
    originalClusterLambda n eta ^ q n = originalClusterLambda n eta := by
  rw [originalClusterLambda, (odd_q n).neg_pow, mul_pow,
    originalClusterDelta_even_pow_q n _ (even_three_h_add_one n),
    CoordinateChange.fixed_pow n _ (constant_pow_q n eta.val)]

theorem originalClusterMu_pow_h (n : ℕ) (eta : (FiniteConstants n)ˣ) :
    originalClusterMu n eta ^ h n = originalClusterLambda n eta := by
  have he : (3 * h n + 3) * h n = q n + 3 * h n := by rw [q_eq]; ring
  rw [originalClusterMu, originalClusterLambda, mul_pow, ← pow_mul, he,
    pow_add, originalClusterNativeDelta_pow_q, pow_succ]
  ring

theorem originalClusterLambda_finiteField (n : ℕ) (eta : (FiniteConstants n)ˣ) :
    ∃ lam : FiniteConstants n, constantEmbedding n lam = originalClusterLambda n eta :=
  fixed_constant_in_range n _ (originalClusterLambda_pow_q n eta)

theorem originalClusterMu_finiteField (n : ℕ) (eta : (FiniteConstants n)ˣ) :
    ∃ mu : FiniteConstants n, constantEmbedding n mu = originalClusterMu n eta :=
  fixed_constant_in_range n _ (originalClusterMu_pow_q n eta)

theorem originalClusterLambda_ne_zero (n : ℕ) (eta : (FiniteConstants n)ˣ) :
    originalClusterLambda n eta ≠ 0 := by
  apply neg_ne_zero.mpr
  apply mul_ne_zero (pow_ne_zero _ (originalClusterNativeDelta_ne_zero n))
  apply pow_ne_zero
  intro he
  exact eta.ne_zero ((constantEmbedding n).injective (he.trans (map_zero _).symm))

theorem originalCluster_reducedScalar_coordinate (n : ℕ) (eta : (FiniteConstants n)ˣ)
    (a : FiniteConstants n) :
    originalClusterZeta n eta * originalClusterR n a ^ (3 * h n + 2) +
      originalClusterZeta n eta ^ h n * originalClusterR n a ^ (2 * h n + 1) =
    originalClusterMu n eta * ((coordinates n).R + constantEmbedding n a) ^ (3 * h n + 2) -
      originalClusterLambda n eta * ((coordinates n).R + constantEmbedding n a) ^ (2 * h n + 1) := by
  have hmu : originalClusterNativeDelta n ^ (3 * h n + 3) =
      originalClusterNativeDelta n * originalClusterNativeDelta n ^ (3 * h n + 2) := by
    rw [show 3 * h n + 3 = (3 * h n + 2) + 1 by omega, pow_succ]
    ring
  have hlam : originalClusterNativeDelta n ^ (3 * h n + 1) =
      originalClusterNativeDelta n ^ h n * originalClusterNativeDelta n ^ (2 * h n + 1) := by
    rw [← pow_add]
    congr 1
    omega
  rw [originalClusterZeta, originalClusterR, originalClusterMu, originalClusterLambda,
    mul_pow, mul_pow, mul_pow, hmu, hlam]
  ring

end Ree.LaurentTower
