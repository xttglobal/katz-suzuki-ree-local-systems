/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReePrymInfinity
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Derivative

/-! Smooth charts above infinity for the two Prym equations. For degree
2 modulo 3 use a scaled y. For degree 1 modulo 3 use a scaled y². The
second change is birational because y(y²-1)=f. -/
noncomputable section
namespace Ree.DefiningField
open Polynomial
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [CharP K 3]

/-- At the target use the square of the Artin–Schreier coordinate. -/
theorem square_as_cubic (y a : K) (eqn : y^3-y = a) :
    (y^2)^3 - 2*(y^2)^2 + y^2 = a^2 ∧ y*(y^2-1) = a := by
  subst a
  constructor <;> ring

theorem square_as_inverse (y a : K) (eqn : y^3-y = a) (nz : a ≠ 0) :
    y = a/(y^2-1) := by
  have p := (square_as_cubic y a eqn).2
  have hy : y^2-1 ≠ 0 := fun h => nz (by simpa [h] using p.symm)
  exact (eq_div_iff hy).mpr p

/-- One bivariate equation, viewed as a polynomial in the inverse
abscissa s after fixing the second coordinate z. -/
def atInfinityLinear (k : ℕ) (f : K[X]) (z : K) : K[X] :=
  C (z^3) - X^(2*k)*C z - X*f.reverse

def atInfinitySquare (k : ℕ) (f : K[X]) (z : K) : K[X] :=
  C (z^3) - C 2 * X^k * C (z^2) + X^(2*k)*C z - X*f.reverse^2

/-- In either chart the fiber over s=0 has the unique K-point z=0. -/
theorem infinity_equations_at_zero (k : ℕ) (pos : 0 < k) (f : K[X]) (z : K) :
    ((atInfinityLinear k f z).eval 0 = 0 ↔ z = 0) ∧
    ((atInfinitySquare k f z).eval 0 = 0 ↔ z = 0) := by
  have h : 2*k ≠ 0 := by omega
  simp [atInfinityLinear, atInfinitySquare, pos.ne', h]

/-- The derivative with respect to s is a unit at that point. -/
theorem infinity_equations_smooth (k : ℕ) (f : K[X]) (nz : f ≠ 0) :
    (atInfinityLinear k f 0).derivative.eval 0 ≠ 0 ∧
    (atInfinitySquare k f 0).derivative.eval 0 ≠ 0 := by
  have nonzero : f.reverse.eval 0 ≠ 0 := by
    rw [← coeff_zero_eq_eval_zero, coeff_zero_reverse]
    exact leadingCoeff_ne_zero.mpr nz
  simp [atInfinityLinear, atInfinitySquare, derivative_mul, nonzero]

private theorem reverse_on_torus (f : K[X]) (s : K) (nonzero : s ≠ 0) :
    f.reverse.eval s = s^f.natDegree * f.eval s⁻¹ := by
  letI : Invertible s := invertibleOfNonzero nonzero
  letI : Invertible s⁻¹ := invertibleOfNonzero (inv_ne_zero nonzero)
  have h := eval₂_reverse_mul_pow (RingHom.id K) s⁻¹ f
  simp only [invOf_eq_inv, inv_inv, eval₂_id, inv_pow] at h
  have h' := congrArg (fun a : K => s^f.natDegree * a) h
  simpa [← mul_assoc, mul_comm, mul_left_comm, pow_ne_zero _ nonzero] using h'

/-- On the common torus these equations contain the images of points on
the original Artin–Schreier curve. -/
theorem infinity_linear_on_torus (f : K[X]) (k : ℕ) (deg : 3*k = f.natDegree+1)
    (s y : K) (nz : s ≠ 0) (h : y^3-y = f.eval s⁻¹) :
    (atInfinityLinear k f (s^k*y)).eval s = 0 := by
  simp only [atInfinityLinear, eval_sub, eval_mul, eval_C, eval_X, eval_pow, reverse_on_torus f s nz]
  rw [show s*(s^f.natDegree*f.eval s⁻¹) = s^(3*k)*f.eval s⁻¹ by rw [deg, pow_succ]; ring]
  rw [mul_pow, ← pow_mul, show k*3=3*k by omega, ← h]
  ring_nf

theorem infinity_square_on_torus (f : K[X]) (k : ℕ) (deg : 3*k = 2*f.natDegree+1)
    (s y : K) (nz : s ≠ 0) (h : y^3-y = f.eval s⁻¹) :
    (atInfinitySquare k f (s^k*y^2)).eval s = 0 := by
  simp only [atInfinitySquare, eval_sub, eval_add, eval_mul, eval_C, eval_X, eval_pow, reverse_on_torus f s nz]
  rw [show s*(s^f.natDegree*f.eval s⁻¹)^2 = s^(3*k)*(f.eval s⁻¹)^2 by
    rw [deg, show 2*f.natDegree+1 = f.natDegree+f.natDegree+1 by omega, pow_add, pow_add]
    ring]
  rw [← h]
  simp only [mul_pow, ← pow_mul]
  ring_nf

/-- The pole charts apply at the exact degrees of the two Katz phases. -/
theorem prym_infinity_exponents (n : ℕ) (t : K) :
    (∃ k > 0, 3*k = 2*(prymPhase n t).natDegree+1) ∧
    (∃ k > 0, 3*k = ((prymPhase n t).comp (X^2)).natDegree+1) := by
  rw [natDegree_comp, natDegree_X_pow, prymPhase_degree]
  have h := D_mod_three n
  constructor <;> exact ⟨(2*D n+1)/3, by omega, by omega⟩

end Ree.DefiningField
