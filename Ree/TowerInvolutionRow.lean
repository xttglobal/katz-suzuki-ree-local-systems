/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.TowerInvolutionInverse
public import Ree.MatrixGroup

@[expose] public section

namespace Ree.CoordinateChange

variable {K : Type*} [Field K] [CharP K 3]

theorem involutionCoordinates_auxiliary₃ (n : ℕ) (S : K) (x : Coordinates K)
    (hx : IsSolution n S x) (hd : auxiliary₈ n x ≠ 0) :
    auxiliary₃ n (involutionCoordinates n x) = auxiliary₁ n x / auxiliary₈ n x := by
  have hy := involutionCoordinates_isSolution n S x hx hd
  have hdy : auxiliary₈ n (involutionCoordinates n x) ≠ 0 := by
    rw [involutionCoordinates_auxiliary₈ n S x hx hd]
    exact div_ne_zero one_ne_zero hd
  have h := involutionCoordinates_auxiliary₁ n _ _ hy hdy
  rw [involutionCoordinates_involutive n S x hx hd,
    involutionCoordinates_auxiliary₈ n S x hx hd] at h
  apply (eq_div_iff hd).2
  simpa only [one_div, div_inv_eq_mul] using h.symm

/-- Seven rational functions in the signed row convention of the Weyl matrix. -/
def involutionRow (n : ℕ) (x : Coordinates K) : Fin 7 → K :=
  ![1, -x.R, auxiliary₁ n x, -auxiliary₂ n x, -auxiliary₃ n x,
    auxiliary₆ n x, -auxiliary₈ n x]

theorem involutionRow_image (n : ℕ) (S : K) (x : Coordinates K)
    (hx : IsSolution n S x) (hd : auxiliary₈ n x ≠ 0) :
    involutionRow n (involutionCoordinates n x) =
      ![1, -auxiliary₆ n x / auxiliary₈ n x,
        auxiliary₃ n x / auxiliary₈ n x, auxiliary₂ n x / auxiliary₈ n x,
        -auxiliary₁ n x / auxiliary₈ n x, x.R / auxiliary₈ n x,
        -(1 / auxiliary₈ n x)] := by
  change ![1, -(auxiliary₆ n x / auxiliary₈ n x),
    auxiliary₁ n (involutionCoordinates n x), -auxiliary₂ n (involutionCoordinates n x),
    -auxiliary₃ n (involutionCoordinates n x), auxiliary₆ n (involutionCoordinates n x),
    -auxiliary₈ n (involutionCoordinates n x)] = _
  rw [involutionCoordinates_auxiliary₁ n S x hx hd,
    involutionCoordinates_auxiliary₂ n S x hx hd,
    involutionCoordinates_auxiliary₃ n S x hx hd,
    involutionCoordinates_auxiliary₆ n S x hx hd,
    involutionCoordinates_auxiliary₈ n S x hx hd]
  simp only [neg_div, neg_neg]

omit [CharP K 3] in
theorem vecMul_reeWeylMatrix (v : Fin 7 → K) :
    Matrix.vecMul v (reeWeylMatrix K) = fun i => -v i.rev := by
  funext i
  fin_cases i <;>
    simp [Matrix.vecMul, dotProduct, reeWeylMatrix, Fin.sum_univ_succ, Fin.rev]

theorem involutionRow_weyl (n : ℕ) (S : K) (x : Coordinates K)
    (hx : IsSolution n S x) (hd : auxiliary₈ n x ≠ 0) :
    involutionRow n (involutionCoordinates n x) =
      (auxiliary₈ n x)⁻¹ • Matrix.vecMul (involutionRow n x) (reeWeylMatrix K) := by
  rw [involutionRow_image n S x hx hd, vecMul_reeWeylMatrix]
  funext i
  fin_cases i <;> simp [involutionRow, Fin.rev, div_eq_mul_inv, hd, mul_comm]

end Ree.CoordinateChange
