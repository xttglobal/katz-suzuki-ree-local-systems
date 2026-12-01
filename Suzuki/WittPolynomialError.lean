/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.PolynomialValuationBounds
import Suzuki.WittPhase

/-! Coefficient bounds for polynomial Witt vectors. The nonlinear Witt
error is retained explicitly, with bounds on both coordinates.
-/

namespace Suzuki

section Algebra

variable {A : Type*} [CommRing A] [CharP A 2]

noncomputable def QError (n : ℕ) (y t : A) : W₂ A :=
  Q n t + W₂.pair 0 (y * t + y * frobeniusSum n (t ^ 2) + t * frobeniusSum n (y ^ 2))

theorem Q_add_error (n : ℕ) (y t : A) : Q n (y + t) = Q n y + QError n y t := by
  rw [Q_polarization, QError, add_assoc]

end Algebra

open Polynomial

variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]

def WittCoefficientBound (v : Valuation K Γ) (w : W₂ K[X]) (g : Γ) : Prop :=
  ∀ i : Fin 2, CoefficientBound v (w.coeff i) g

namespace WittCoefficientBound

variable {v : Valuation K Γ} {x y : W₂ K[X]} {g d : Γ}

theorem mono (hx : WittCoefficientBound v x g) (hg : g ≤ d) : WittCoefficientBound v x d :=
  fun i => (hx i).mono hg

theorem pair {a b : K[X]} (ha : CoefficientBound v a g) (hb : CoefficientBound v b g) :
    WittCoefficientBound v (W₂.pair a b) g := by
  intro i
  fin_cases i
  · exact ha
  · exact hb

theorem add (hx : WittCoefficientBound v x g) (hy : WittCoefficientBound v y g) (hg : g ≤ 1) :
    WittCoefficientBound v (x + y) g := by
  intro i
  fin_cases i
  · change CoefficientBound v ((x + y).coeff 0) g
    rw [W₂.add_coeff_zero]
    exact (hx 0).add (hy 0)
  · change CoefficientBound v ((x + y).coeff 1) g
    rw [W₂.add_coeff_one]
    exact ((hx 1).add (hy 1)).sub (((hx 0).mul (hy 0)).mono (mul_le_of_le_one_right zero_le hg))

end WittCoefficientBound

namespace CoefficientBound

variable {v : Valuation K Γ} {p : K[X]} {g : Γ}

theorem frobeniusSum_sq_small (hp : CoefficientBound v p g) (hg : g ≤ 1) (n : ℕ) :
    CoefficientBound v (frobeniusSum n (p ^ 2)) g := by
  unfold frobeniusSum
  apply sum
  intro i _
  rw [← pow_mul]
  exact (hp.pow _).mono (pow_le_of_le_one zero_le hg (by positivity))

theorem frobeniusSum_sq_large (hp : CoefficientBound v p g) (hg : 1 ≤ g) (n : ℕ) :
    CoefficientBound v (frobeniusSum n (p ^ 2)) (g ^ h n) := by
  unfold frobeniusSum
  apply sum
  intro i hi
  rw [← pow_mul]
  apply (hp.pow _).mono
  apply pow_le_pow_right₀ hg
  have hi' := Finset.mem_range.mp hi
  have he : 2 * 2 ^ i = 2 ^ (i + 1) := by rw [pow_succ']
  rw [he]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end CoefficientBound

variable [CharP K 2]

theorem QError_coefficient_bound (v : Valuation K Γ) (n : ℕ) (y t : K[X]) (g d : Γ)
    (hg : 1 ≤ g) (hd : d ≤ 1) (hy : CoefficientBound v y g) (ht : CoefficientBound v t d) :
    WittCoefficientBound v (QError n y t) (d * g ^ h n) := by
  have hdle : d ≤ d * g ^ h n := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (one_le_pow₀ hg (n := h n)) (zero_le : 0 ≤ d)
  have hgd : g * d ≤ d * g ^ h n := by
    rw [mul_comm g d]
    exact mul_le_mul_of_nonneg_left (le_self_pow₀ hg (h_pos n).ne') zero_le
  have hqt : CoefficientBound v (quadraticSecond n t) (d * g ^ h n) := by
    exact (ht.mul (ht.frobeniusSum_sq_small hd n)).mono ((mul_le_of_le_one_right zero_le hd).trans hdle)
  have hp : CoefficientBound v
      (y * t + y * frobeniusSum n (t ^ 2) + t * frobeniusSum n (y ^ 2)) (d * g ^ h n) :=
    (((hy.mul ht).mono hgd).add ((hy.mul (ht.frobeniusSum_sq_small hd n)).mono hgd)).add
      (ht.mul (hy.frobeniusSum_sq_large hg n))
  rw [QError, Q, W₂.pair_add_charTwo]
  simp only [add_zero, mul_zero]
  exact WittCoefficientBound.pair (ht.mono hdle) (hqt.add hp)

end Suzuki
