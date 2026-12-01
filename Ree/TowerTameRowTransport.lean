/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.KLMTameRowComparison

@[expose] public section

namespace Ree.CoordinateChange

variable {K L : Type*} [Field K] [Field L]

theorem map_tameRowWeights (f : K →+* L) (n : ℕ) (a : K) :
    tameRowWeights n (f a) = fun i => f (tameRowWeights n a i) := by
  funext i
  fin_cases i <;> simp [tameRowWeights, map_pow]

theorem tameRowMatrix_klm (n : ℕ) (c : ReeField n →+* K) (a : (ReeField n)ˣ) :
    Matrix.diagonal (tameRowWeights n (c a)) = (c a) ^ (3 * h n + 2) •
      ((klmTameGL n a⁻¹ : Matrix (Fin 7) (Fin 7) (ReeField n)).map
        (c.comp (frobenius (ReeField n) 3))) := by
  change Matrix.diagonal _ = (c a) ^ (3 * h n + 2) •
    (Matrix.diagonal (fun i =>
      (klmTorusWeights n (thetaUnit n (thetaUnit n a⁻¹)) i : ReeField n))).map _
  rw [Matrix.diagonal_map (map_zero _), ← Matrix.diagonal_smul]
  congr 1
  funext i
  change tameRowWeights n (c a) i = (c a) ^ (3 * h n + 2) *
    c ((klmTorusWeights n (thetaUnit n (thetaUnit n a⁻¹)) i : ReeField n) ^ 3)
  rw [congrFun (map_tameRowWeights c n (a : ReeField n)) i,
    tameRowWeights_klm_normalized, map_mul, map_pow]

theorem involutionRow_tame_klm [CharP K 3] (n : ℕ) (c : ReeField n →+* K)
    (a : (ReeField n)ˣ) (S : K) (x : Coordinates K) (hx : IsSolution n S x) :
    involutionRow n (tame n (c a) x) = (c a) ^ (3 * h n + 2) •
      Matrix.vecMul (involutionRow n x)
        ((klmTameGL n a⁻¹ : Matrix (Fin 7) (Fin 7) (ReeField n)).map
          (c.comp (frobenius (ReeField n) 3))) := by
  classical
  letI := Fintype.ofFinite (ReeField n)
  have ha : (c a) ^ q n = c a := by
    rw [← map_pow]
    congr 1
    simpa only [Fintype.card_eq_nat_card, reeField_card] using FiniteField.pow_card (a : ReeField n)
  rw [involutionRow_tame n S (c a) x ha hx, tameRowMatrix_klm, Matrix.vecMul_smul]

end Ree.CoordinateChange
