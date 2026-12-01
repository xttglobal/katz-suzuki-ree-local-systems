/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.NativeLaurentUnitMonomialClassification

/-! Integer exponent of Laurent units and the constant-power criterion
needed to rule out torsion in rational-chart transition data. -/
noncomputable section
namespace Ladic
open LaurentPolynomial
variable {K : Type*} [Field K]

def nativeLaurentUnitExponent (u : (LaurentPolynomial K)ˣ) : ℤ :=
  Classical.choose (nativeLaurentUnit_unique_exponent (u : LaurentPolynomial K) u.isUnit)

theorem nativeLaurentUnitExponent_spec (u : (LaurentPolynomial K)ˣ) :
    ∃ a : K, a ≠ 0 ∧ (u : LaurentPolynomial K) = C a * T (nativeLaurentUnitExponent u) :=
  (Classical.choose_spec
    (nativeLaurentUnit_unique_exponent (u : LaurentPolynomial K) u.isUnit)).1

theorem nativeLaurentUnitExponent_eq (u : (LaurentPolynomial K)ˣ)
    {a : K} (ha : a ≠ 0) {n : ℤ} (h : (u : LaurentPolynomial K) = C a * T n) :
    nativeLaurentUnitExponent u = n := by
  obtain ⟨b, hb, he⟩ := nativeLaurentUnitExponent_spec u
  exact nativeLaurentMonomial_exponent_eq hb ha (he.symm.trans h)

theorem nativeLaurentUnitExponent_mul (u v : (LaurentPolynomial K)ˣ) :
    nativeLaurentUnitExponent (u * v) = nativeLaurentUnitExponent u + nativeLaurentUnitExponent v := by
  obtain ⟨a, ha, hu⟩ := nativeLaurentUnitExponent_spec u
  obtain ⟨b, hb, hv⟩ := nativeLaurentUnitExponent_spec v
  apply nativeLaurentUnitExponent_eq (u * v) (mul_ne_zero ha hb)
  change (u : LaurentPolynomial K) * (v : LaurentPolynomial K) = _
  rw [hu, hv, mul_mul_mul_comm, ← map_mul, ← T_add]

theorem nativeLaurentUnitExponent_one :
    nativeLaurentUnitExponent (1 : (LaurentPolynomial K)ˣ) = 0 := by
  apply nativeLaurentUnitExponent_eq 1 (one_ne_zero : (1 : K) ≠ 0)
  simp only [Units.val_one, map_one, T_zero, mul_one]

def nativeLaurentUnitExponentHom : Additive (LaurentPolynomial K)ˣ →+ ℤ where
  toFun u := nativeLaurentUnitExponent u.toMul
  map_zero' := nativeLaurentUnitExponent_one
  map_add' u v := nativeLaurentUnitExponent_mul u.toMul v.toMul

theorem nativeLaurentUnit_constant_of_positive_power_constant
    (f : LaurentPolynomial K) (hf : IsUnit f) (m : ℕ) (hm : 0 < m)
    (hp : ∃ b : K, b ≠ 0 ∧ f ^ m = C b) :
    ∃ a : K, a ≠ 0 ∧ f = C a := by
  obtain ⟨a, ha, n, hn⟩ := nativeLaurentUnit_exists_monomial f hf
  obtain ⟨b, hb, hpow⟩ := hp
  have he : (C (a ^ m) * T ((m : ℤ) * n) : LaurentPolynomial K) = C b * T 0 := by
    calc
      _ = f ^ m := by rw [hn, mul_pow, ← map_pow, T_pow]
      _ = C b * T 0 := by rw [hpow, T_zero, mul_one]
  have hz : (m : ℤ) * n = 0 :=
    nativeLaurentMonomial_exponent_eq (pow_ne_zero m ha) hb he
  have hn0 : n = 0 := (mul_eq_zero.mp hz).resolve_left (by exact_mod_cast Nat.ne_of_gt hm)
  exact ⟨a, ha, by simpa only [hn0, T_zero, mul_one] using hn⟩

end Ladic
