/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.ValuedCenterEstimates
import Mathlib.Algebra.Polynomial.Lifts

/-! Coefficientwise valuation bounds for the integral center charts. All
bounds quantify over every coefficient of the polynomial.
-/

namespace Suzuki

open Polynomial

variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]

def CoefficientBound (v : Valuation K Γ) (p : K[X]) (g : Γ) : Prop := ∀ i, v (p.coeff i) ≤ g

namespace CoefficientBound

variable {v : Valuation K Γ} {p r : K[X]} {g d : Γ}

theorem mono (hp : CoefficientBound v p g) (hg : g ≤ d) : CoefficientBound v p d :=
  fun i => (hp i).trans hg

theorem zero (v : Valuation K Γ) (g : Γ) : CoefficientBound v 0 g := by intro i; simp

theorem C (v : Valuation K Γ) (a : K) : CoefficientBound v (Polynomial.C a) (v a) := by
  intro i
  by_cases hi : i = 0 <;> simp [coeff_C, hi]

theorem X (v : Valuation K Γ) : CoefficientBound v (Polynomial.X : K[X]) 1 := by
  intro i
  by_cases hi : 1 = i <;> simp [coeff_X, hi]

theorem one (v : Valuation K Γ) : CoefficientBound v (1 : K[X]) 1 := by
  simpa only [map_one] using C v 1

theorem add (hp : CoefficientBound v p g) (hr : CoefficientBound v r g) :
    CoefficientBound v (p + r) g := by
  intro i
  rw [coeff_add]
  exact v.map_add_le (hp i) (hr i)

theorem sub (hp : CoefficientBound v p g) (hr : CoefficientBound v r g) :
    CoefficientBound v (p - r) g := by
  intro i
  rw [coeff_sub]
  exact v.map_sub_le (hp i) (hr i)

theorem mul (hp : CoefficientBound v p g) (hr : CoefficientBound v r d) :
    CoefficientBound v (p * r) (g * d) := by
  intro i
  rw [coeff_mul]
  apply v.map_sum_le
  intro j _
  rw [map_mul]
  exact mul_le_mul' (hp j.1) (hr j.2)

theorem pow (hp : CoefficientBound v p g) (m : ℕ) : CoefficientBound v (p ^ m) (g ^ m) := by
  induction m with
  | zero => simpa using one v
  | succ m hm => simpa only [pow_succ] using hm.mul hp

theorem sum {ι : Type*} (s : Finset ι) (f : ι → K[X]) (hf : ∀ j ∈ s, CoefficientBound v (f j) g) :
    CoefficientBound v (∑ j ∈ s, f j) g := by
  intro i
  rw [finsetSum_coeff]
  exact v.map_sum_le (fun j hj => hf j hj i)

theorem map_integral (v : Valuation K Γ) (p : v.integer[X]) :
    CoefficientBound v (p.map v.integer.subtype) 1 := by
  intro i
  rw [coeff_map]
  exact (p.coeff i).property

theorem V_large (hp : CoefficientBound v p g) (hg : 1 ≤ g) (n : ℕ) :
    CoefficientBound v (Suzuki.V n p) (g ^ (h n ^ 2)) := by
  unfold Suzuki.V frobeniusSum
  apply sum
  intro i hi
  apply (hp.pow (2 ^ i)).mono
  apply pow_le_pow_right₀ hg
  have hi' := Finset.mem_range.mp hi
  change 2 ^ i ≤ (2 ^ n) ^ 2
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem V_small (hp : CoefficientBound v p g) (hg : g ≤ 1) (n : ℕ) :
    CoefficientBound v (Suzuki.V n p) g := by
  unfold Suzuki.V frobeniusSum
  apply sum
  intro i _
  exact (hp.pow (2 ^ i)).mono (pow_le_of_le_one zero_le hg (by positivity))

theorem exists_integral (hp : CoefficientBound v p 1) : ∃ f : v.integer[X], f.map v.integer.subtype = p := by
  apply (lifts_iff_set_range p).mp
  rw [lifts_iff_coeff_lifts]
  intro i
  exact ⟨⟨p.coeff i, hp i⟩, rfl⟩

end CoefficientBound
end Suzuki
