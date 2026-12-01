/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.WittPolynomialError
import Suzuki.WittStationaryAlgebra
import Suzuki.WittBaseChange

/-! The nonconstant stationary chart as a polynomial Witt phase. At an
exact center its linear polar term is a polynomial AS-Witt coboundary.
The nonlinear error remains an explicit Witt vector.
-/

namespace Suzuki

open Polynomial

theorem map_centerPolynomial_eval {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (n : ℕ) (s a : A) :
    f ((centerPolynomial n s).eval a) = (centerPolynomial n (f s)).eval (f a) := by
  simp [centerPolynomial_eval, V, frobeniusSum]

variable {K : Type*} [Field K] [CharP K 2]

noncomputable def wittChartInput (n : ℕ) (s a : K) : K[X] :=
  C s * (C a + C s⁻¹ * X) ^ e n

noncomputable def wittChartLinearInput (n : ℕ) (s a : K) : K[X] :=
  C (s * a ^ e n) + C (a ^ (e n - 1)) * X

noncomputable def wittChartInputError (n : ℕ) (s a : K) : K[X] :=
  wittChartInput n s a - wittChartLinearInput n s a

noncomputable def wittChartError (n : ℕ) (s a : K) : W₂ K[X] :=
  QError n (wittChartLinearInput n s a) (wittChartInputError n s a)

noncomputable def wittChartPhase (n : ℕ) (s a : K) : W₂ K[X] :=
  Q n (wittChartInput n s a) + W₂.pair 0 (C (s ^ (h n + 1)) * (C a + C s⁻¹ * X))

omit [CharP K 2] in
theorem wittChartPhase_eval (n : ℕ) (s a d : K) :
    W₂.map (evalRingHom d) (wittChartPhase n s a) = localPhase n s (a + s⁻¹ * d) := by
  simp [wittChartPhase, wittChartInput, map_Q, localPhase]

omit [CharP K 2] in
theorem wittChartInput_eq (n : ℕ) (s a : K) :
    wittChartInput n s a = wittChartLinearInput n s a + wittChartInputError n s a := by
  rw [wittChartInputError]
  ring

omit [CharP K 2] in
theorem wittChart_fourier (n : ℕ) (s a : K) (hs : s ≠ 0) :
    C (s ^ (h n + 1)) * (C a + C s⁻¹ * X) =
      C (s ^ (h n + 1) * a) + C (s ^ h n) * X := by
  have he : s ^ (h n + 1) * s⁻¹ = s ^ h n := by
    rw [pow_succ, mul_assoc, mul_inv_cancel₀ hs, mul_one]
  simp only [mul_add, ← mul_assoc, ← C_mul, he]

theorem wittChartPhase_error_identity (n : ℕ) (s a : K) (hs : s ≠ 0) :
    wittChartPhase n s a = W₂.map C (localPhase n s a) + Q n (C (a ^ (e n - 1)) * X) +
      W₂.pair 0 (C (s * a ^ e n) * (C (a ^ (e n - 1)) * X) +
        C (s * a ^ e n) * frobeniusSum n ((C (a ^ (e n - 1)) * X) ^ 2) +
        (C (a ^ (e n - 1)) * X) * frobeniusSum n (C (s * a ^ e n) ^ 2) + C (s ^ h n) * X) +
      wittChartError n s a := by
  rw [wittChartPhase, wittChartInput_eq, Q_add_error, wittChart_fourier n s a hs]
  change Q n (wittChartLinearInput n s a) + wittChartError n s a +
    W₂.pair 0 (C (s ^ (h n + 1) * a) + C (s ^ h n) * X) = _
  rw [wittChartLinearInput, Q_polarization, localPhase, map_add, map_Q, W₂.map_pair, map_zero]
  rw [show W₂.pair 0 (C (s ^ (h n + 1) * a) + C (s ^ h n) * X) =
      W₂.pair 0 (C (s ^ (h n + 1) * a)) + W₂.pair 0 (C (s ^ h n) * X) from
        map_add W₂.second _ _]
  rw [show W₂.pair 0 (C (s * a ^ e n) * (C (a ^ (e n - 1)) * X) +
        C (s * a ^ e n) * frobeniusSum n ((C (a ^ (e n - 1)) * X) ^ 2) +
        (C (a ^ (e n - 1)) * X) * frobeniusSum n (C (s * a ^ e n) ^ 2) + C (s ^ h n) * X) =
      W₂.pair 0 (C (s * a ^ e n) * (C (a ^ (e n - 1)) * X) +
        C (s * a ^ e n) * frobeniusSum n ((C (a ^ (e n - 1)) * X) ^ 2) +
        (C (a ^ (e n - 1)) * X) * frobeniusSum n (C (s * a ^ e n) ^ 2)) +
          W₂.pair 0 (C (s ^ h n) * X) from map_add W₂.second _ _]
  abel

theorem wittChart_root_polar_class_zero (n : ℕ) (s a : K)
    (ha : (centerPolynomial n s).IsRoot a) :
    W₂.secondClass (k := K[X]) (C (s * a ^ e n) * (C (a ^ (e n - 1)) * X) +
      C (s * a ^ e n) * frobeniusSum n ((C (a ^ (e n - 1)) * X) ^ 2) +
      (C (a ^ (e n - 1)) * X) * frobeniusSum n (C (s * a ^ e n) ^ 2) + C (s ^ h n) * X) = 0 := by
  have hh := secondClass_stationary_center n (C s) (C a) (X : K[X])
  have hc : (centerPolynomial n (C s)).eval (C a) = (0 : K[X]) := by
    rw [← map_centerPolynomial_eval C n s a, ha, map_zero]
  simpa only [hc, zero_mul, map_zero, ← C_pow, ← C_mul] using hh

theorem wittChart_root_class (n : ℕ) (s a : K) (hs : s ≠ 0)
    (ha : (centerPolynomial n s).IsRoot a) :
    W₂.classMap (wittChartPhase n s a) =
      W₂.classMap (W₂.map C (localPhase n s a) + Q n (C (a ^ (e n - 1)) * X) + wittChartError n s a) := by
  rw [wittChartPhase_error_identity n s a hs, map_add, map_add]
  change (W₂.classMap (W₂.map C (localPhase n s a) + Q n (C (a ^ (e n - 1)) * X)) +
    W₂.secondClass _) + W₂.classMap (wittChartError n s a) = _
  rw [wittChart_root_polar_class_zero n s a ha, add_zero, ← map_add]

theorem wittChart_root_coboundary (n : ℕ) (s a : K) (hs : s ≠ 0)
    (ha : (centerPolynomial n s).IsRoot a) :
    ∃ b : W₂ K[X], wittChartPhase n s a =
      W₂.map C (localPhase n s a) + Q n (C (a ^ (e n - 1)) * X) + wittChartError n s a + W₂.artinSchreier b := by
  have hh : W₂.classMap (k := K[X]) (wittChartPhase n s a -
      (W₂.map C (localPhase n s a) + Q n (C (a ^ (e n - 1)) * X) + wittChartError n s a)) = 0 := by
    rw [map_sub, wittChart_root_class n s a hs ha, sub_self]
  obtain ⟨b, hb⟩ := (QuotientAddGroup.eq_zero_iff (N := (W₂.artinSchreier (k := K[X])).range) _).mp hh
  exact ⟨b, by rw [hb]; abel⟩

end Suzuki
