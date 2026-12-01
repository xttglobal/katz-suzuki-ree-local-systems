/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.FirstCenterLifting

/-! The exact residue polynomial of a chart about any integral exact center.
Every root of this residue polynomial lifts in the constructed first extension.
-/

namespace Suzuki

open Polynomial IsLocalRing

theorem map_V {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (n : ℕ) (x : A) :
    f (V n x) = V n (f x) := by
  simp [V, frobeniusSum]

theorem polynomial_map_V {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (n : ℕ) (p : A[X]) : (V n p).map f = V n (p.map f) := by
  simp only [V, frobeniusSum, Polynomial.map_sum, Polynomial.map_pow]

theorem polynomial_eval_V {A : Type*} [CommRing A] (n : ℕ) (p : A[X]) (x : A) :
    (V n p).eval x = V n (p.eval x) := map_V (evalRingHom x) n p

variable (k : Type*) [Field k] [CharP k 2] (n : ℕ)

@[simp] theorem firstResidueProjection_constant (x : k) :
    firstResidueProjection k n (firstConstantIntegralMap k n x) = x := by
  change (firstResidueEquiv k n).symm (firstResidueEquiv k n x) = x
  exact (firstResidueEquiv k n).symm_apply_apply x

theorem firstResidueProjection_eq_iff (a b : firstValuationRing k n) :
    firstResidueProjection k n a = firstResidueProjection k n b ↔
      firstValuation k n ((a : FirstExtension k n) - b) < 1 := by
  rw [← sub_eq_zero, ← map_sub, firstResidueProjection_eq_zero]
  exact (firstValuationRing k n).valuation_lt_one_iff (a - b)

theorem first_hensel_residue (f : (firstValuationRing k n)[X]) (r : k)
    (hr : (f.map (firstResidueProjection k n)).IsRoot r)
    (hd : ∀ d : firstValuationRing k n,
      firstValuation k n ((f.derivative.eval d : firstValuationRing k n) : FirstExtension k n) = 1) :
    ∃ d : firstValuationRing k n, f.IsRoot d ∧ firstResidueProjection k n d = r := by
  obtain ⟨d₀, hd₀⟩ := firstResidueProjection_surjective k n r
  have hv : firstValuation k n ((f.eval d₀ : firstValuationRing k n) : FirstExtension k n) < 1 := by
    apply ((firstValuationRing k n).valuation_lt_one_iff _).mp
    apply (firstResidueProjection_eq_zero k n _).mp
    rw [← eval_map_apply, hd₀]
    exact hr
  obtain ⟨d, hroot, hnear⟩ := first_hensel k n f d₀ hv (hd d₀)
  exact ⟨d, hroot, ((firstResidueProjection_eq_iff k n d d₀).mpr hnear).trans hd₀⟩

theorem first_root_chart_integral (a : firstValuationRing k n)
    (hr : (centerPolynomial n (algebraMap (LaurentSeries k) (FirstExtension k n) (localS k))).IsRoot
      (a : FirstExtension k n)) :
    ∃ f : (firstValuationRing k n)[X],
      f.map (algebraMap (firstValuationRing k n) (FirstExtension k n)) =
        centerChart n (algebraMap (LaurentSeries k) (FirstExtension k n) (localS k)) a := by
  have hb := centerChart_coefficient_integral (firstValuation k n) n
    (algebraMap (LaurentSeries k) (FirstExtension k n) (localS k)) a
    (firstValuation_s_gt_one k n) ((firstValuationRing k n).valuation_le_one a)
    (by rw [hr]; exact zero_le_one)
  apply (lifts_iff_set_range _).mp
  rw [lifts_iff_coeff_lifts]
  intro i
  exact ⟨⟨_, ((firstValuationRing k n).valuation_le_one_iff _).mp (hb i)⟩, rfl⟩

theorem first_root_chart_reduction (a : firstValuationRing k n)
    (hr : (centerPolynomial n (algebraMap (LaurentSeries k) (FirstExtension k n) (localS k))).IsRoot
      (a : FirstExtension k n))
    (f : (firstValuationRing k n)[X])
    (hf : f.map (algebraMap (firstValuationRing k n) (FirstExtension k n)) =
      centerChart n (algebraMap (LaurentSeries k) (FirstExtension k n) (localS k)) a) :
    f.map (firstResidueProjection k n) =
      C ((firstResidueProjection k n a) ^ (h n * (e n - 1))) *
        V n (C ((firstResidueProjection k n a) ^ (e n - 1)) * X) := by
  let ι := algebraMap (firstValuationRing k n) (FirstExtension k n)
  let g := f - C (a ^ (h n * (e n - 1))) * V n (C (a ^ (e n - 1)) * X)
  have hg : g.map (firstResidueProjection k n) = 0 := by
    ext i
    rw [coeff_map, coeff_zero]
    apply (firstResidueProjection_eq_zero k n _).mpr
    apply ((firstValuationRing k n).valuation_lt_one_iff _).mpr
    have hh := centerChart_error_small (firstValuation k n) n
      (algebraMap (LaurentSeries k) (FirstExtension k n) (localS k)) a
      (firstValuation_s_gt_one k n) ((firstValuationRing k n).valuation_le_one a) i
    rw [hr, C_0, sub_zero] at hh
    have heq : g.map ι = centerChart n
        (algebraMap (LaurentSeries k) (FirstExtension k n) (localS k)) a -
        C ((a : FirstExtension k n) ^ (h n * (e n - 1))) *
          V n (C ((a : FirstExtension k n) ^ (e n - 1)) * X) := by
      change (f - C (a ^ (h n * (e n - 1))) * V n (C (a ^ (e n - 1)) * X)).map ι = _
      simp only [Polynomial.map_sub, Polynomial.map_mul, map_C,
        polynomial_map_V, Polynomial.map_X, Polynomial.map_pow, _root_.map_pow]
      rw [show f.map ι = _ from hf]
      rfl
    rw [← heq, coeff_map] at hh
    exact hh
  simpa only [g, Polynomial.map_sub, Polynomial.map_mul, map_C,
    polynomial_map_V, Polynomial.map_X,
    Polynomial.map_pow, _root_.map_pow, sub_eq_zero] using hg

theorem first_root_chart_derivative_unit (a : firstValuationRing k n)
    (ha : firstValuation k n (a : FirstExtension k n) = 1)
    (f : (firstValuationRing k n)[X])
    (hf : f.map (algebraMap (firstValuationRing k n) (FirstExtension k n)) =
      centerChart n (algebraMap (LaurentSeries k) (FirstExtension k n) (localS k)) a)
    (d : firstValuationRing k n) :
    firstValuation k n ((f.derivative.eval d : firstValuationRing k n) : FirstExtension k n) = 1 := by
  let ι := algebraMap (firstValuationRing k n) (FirstExtension k n)
  have he : ι (f.derivative.eval d) = (centerChart n
      (algebraMap (LaurentSeries k) (FirstExtension k n) (localS k)) a).derivative.eval (ι d) := by
    rw [← hf, derivative_map, eval_map_apply]
  change firstValuation k n
    (algebraMap (firstValuationRing k n) (FirstExtension k n) (f.derivative.eval d)) = 1
  rw [he]
  exact centerChart_derivative_unit (firstValuation k n) n _ _ _
    (firstValuation_s_gt_one k n) ha ((firstValuationRing k n).valuation_le_one d)

end Suzuki
