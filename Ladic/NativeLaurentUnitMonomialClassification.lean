/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.Degree.Units

/-! Laurent units over a field have a unique integer exponent. The
argument uses the localization at X and prime-power divisors in the
original polynomial ring. This supplies the overlap algebra for the
rational base's Picard torsion argument. -/
noncomputable section
namespace Ladic
open LaurentPolynomial
variable {K : Type*} [Field K]

theorem nativeLaurentUnit_exists_monomial (f : LaurentPolynomial K)
    (hf : IsUnit f) : ∃ a : K, a ≠ 0 ∧ ∃ n : ℤ, f = C a * T n := by
  induction f using LaurentPolynomial.induction_on_mul_T with
  | mul_T p k =>
    have hp : IsUnit (Polynomial.toLaurent p) := by
      have h := hf.mul (isUnit_T (k : ℤ))
      simpa only [mul_T_assoc, neg_add_cancel, T_zero, mul_one] using h
    have hp' : IsUnit (algebraMap (Polynomial K) (LaurentPolynomial K) p) := hp
    obtain ⟨m, hm⟩ :=
      (IsLocalization.Away.algebraMap_isUnit_iff (Polynomial.X : Polynomial K)).mp hp'
    obtain ⟨j, _, hj⟩ := (dvd_prime_pow (Polynomial.prime_X (R := K)) m).mp hm
    obtain ⟨u, hu⟩ := hj.symm
    obtain ⟨a, ha, hau⟩ := Polynomial.isUnit_iff.mp u.isUnit
    have heq : p = Polynomial.C a * Polynomial.X ^ j := by
      rw [← hu, ← hau, mul_comm]
    refine ⟨a, ha.ne_zero, (j : ℤ) - k, ?_⟩
    rw [heq, Polynomial.toLaurent_C_mul_X_pow]
    simp only [mul_T_assoc, sub_eq_add_neg]

theorem nativeLaurentMonomial_exponent_eq {a b : K} (ha : a ≠ 0) (hb : b ≠ 0)
    {m n : ℤ} (h : (C a * T m : LaurentPolynomial K) = C b * T n) : m = n := by
  have hd := congrArg LaurentPolynomial.degree h
  rw [degree_C_mul_T m a ha, degree_C_mul_T n b hb] at hd
  exact_mod_cast hd

theorem nativeLaurentUnit_unique_exponent (f : LaurentPolynomial K) (hf : IsUnit f) :
    ∃! n : ℤ, ∃ a : K, a ≠ 0 ∧ f = C a * T n := by
  obtain ⟨a, ha, n, hn⟩ := nativeLaurentUnit_exists_monomial f hf
  refine ⟨n, ⟨a, ha, hn⟩, ?_⟩
  rintro m ⟨b, hb, hm⟩
  exact nativeLaurentMonomial_exponent_eq hb ha (hm.symm.trans hn)

end Ladic
