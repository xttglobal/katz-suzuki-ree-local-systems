/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.FourierPhasePolynomial
@[expose] public section
namespace Ree
open Polynomial
variable {K : Type} [Field K] [CharP K 3]

/-- The cubic phase after the degree-e descent, in variable z. -/
noncomputable def descendedCubicPhase (n : ℕ) (u : K) : K[X] :=
  (phasePoly n).comp (C u⁻¹ * X ^ e n) + X

theorem fourierFiberPhase_descent (n : ℕ) (t : K) (ht : t ≠ 0) :
    (katzPoly n + C t * X).comp (C t⁻¹ * X) =
      descendedCubicPhase n (t ^ e n) := by
  have hinner : (X ^ e n : K[X]).comp (C t⁻¹ * X) =
      C ((t ^ e n)⁻¹) * X ^ e n := by
    simp only [pow_comp, X_comp, mul_pow, ← C_pow, inv_pow]
  have hlinear : (C t * X : K[X]).comp (C t⁻¹ * X) = X := by
    rw [mul_comp, C_comp, X_comp, ← mul_assoc, ← C_mul,
      mul_inv_cancel₀ ht, C_1, one_mul]
  change (katzPoly n + C t * X).comp (C t⁻¹ * X) =
    (phasePoly n).comp (C ((t ^ e n)⁻¹) * X ^ e n) + X
  rw [add_comp, katzPoly, comp_assoc, hinner, hlinear]

theorem descendedCubicPhase_local (n : ℕ) (s : K) (hs : s ≠ 0) :
    (descendedCubicPhase n (s ^ (q n * (q n - 1)))).comp (C (s ^ a n) * X) =
      descentPhase n s := by
  have hp : s ^ (a n * e n) = s ^ (q n * (q n - 1)) * s := by
    rw [Nat.mul_comm (a n), ← D_eq_e_mul_a, D_sub_one, pow_succ]
  have hc : (s ^ (q n * (q n - 1)))⁻¹ * (s ^ a n) ^ e n = s := by
    rw [← pow_mul, hp, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hs), one_mul]
  have hinner :
      (C ((s ^ (q n * (q n - 1)))⁻¹) * X ^ e n : K[X]).comp
        (C (s ^ a n) * X) = C s * X ^ e n := by
    simp only [mul_comp, C_comp, pow_comp, X_comp, mul_pow, ← C_pow]
    rw [← mul_assoc, ← C_mul, hc]
  rw [descendedCubicPhase, add_comp, comp_assoc, hinner, X_comp,
    descentPhase_eq]

/-- The concrete polynomial of the quadratic cover, using ordinary inverses
instead of negative natural-number exponents. -/
noncomputable def quadraticLocalCubicPhase (n : ℕ) (s : K) : K[X] :=
  (phasePoly n).comp (C (s * (s ^ e n)⁻¹) * X ^ (2 * e n)) +
    C (s ^ a n * s⁻¹) * X ^ 2

theorem descentPhase_quadratic (n : ℕ) (s : K) :
    (descentPhase n s).comp (C s⁻¹ * X ^ 2) =
      quadraticLocalCubicPhase n s := by
  rw [descentPhase_eq, add_comp, comp_assoc]
  simp only [mul_comp, C_comp, pow_comp, X_comp, mul_pow,
    ← C_pow, inv_pow, ← pow_mul]
  simp only [← mul_assoc, ← C_mul, quadraticLocalCubicPhase]

end Ree
