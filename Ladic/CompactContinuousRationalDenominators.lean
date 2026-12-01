/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.ContinuousRationalCoefficient
import Mathlib.Topology.Order.Compact

/-! Compactness gives a single integral denominator for every continuous
Qp-valued section. This is a coefficient statement. -/
noncomputable section
namespace Ladic
universe v
variable (p : ℕ) [Fact p.Prime]
variable {S : Type v} [TopologicalSpace S] [CompactSpace S]

theorem compactContinuousRational_uniform_denominator (f : C(S, ℚ_[p])) :
    ∃ n : ℕ, ∀ x, ‖(p : ℚ_[p]) ^ n * f x‖ ≤ 1 := by
  have hbounded : BddAbove (Set.range (fun x => ‖f x‖)) := by
    obtain ⟨b, hb⟩ :=
      (isCompact_univ : IsCompact (Set.univ : Set S)).bddAbove_image
        (continuous_norm.comp f.continuous).continuousOn
    refine ⟨b, ?_⟩
    rintro y ⟨x, rfl⟩
    have hx := hb (Set.mem_image_of_mem (fun x => ‖f x‖) (Set.mem_univ x))
    change ‖f x‖ ≤ b at hx
    exact hx
  obtain ⟨b, hb⟩ := hbounded
  let B : ℝ := max b 1
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right b 1)
  obtain ⟨n, hn⟩ := PadicInt.exists_pow_neg_lt p (one_div_pos.mpr hB)
  have hnB : (p : ℝ) ^ (-(n : ℤ)) * B < 1 := (lt_div_iff₀ hB).mp hn
  refine ⟨n, fun x => ?_⟩
  have hx : ‖f x‖ ≤ B := (hb ⟨x, rfl⟩).trans (le_max_left b 1)
  calc
    ‖(p : ℚ_[p]) ^ n * f x‖ = (p : ℝ) ^ (-(n : ℤ)) * ‖f x‖ := by
      rw [norm_mul, Padic.norm_p_pow]
    _ ≤ (p : ℝ) ^ (-(n : ℤ)) * B :=
      mul_le_mul_of_nonneg_left hx (zpow_nonneg (Nat.cast_nonneg p) _)
    _ ≤ 1 := hnB.le

theorem compactContinuousRational_integral_factorization (f : C(S, ℚ_[p])) :
    ∃ (n : ℕ) (g : C(S, ℤ_[p])),
      ∀ x, f x = ((p : ℚ_[p]) ^ n)⁻¹ * (g x : ℚ_[p]) := by
  obtain ⟨n, hn⟩ := compactContinuousRational_uniform_denominator p f
  let g : C(S, ℤ_[p]) := {
    toFun := fun x => ⟨(p : ℚ_[p]) ^ n * f x, hn x⟩
    continuous_toFun := (continuous_const.mul f.continuous).subtype_mk hn }
  refine ⟨n, g, fun x => ?_⟩
  change f x = ((p : ℚ_[p]) ^ n)⁻¹ * ((p : ℚ_[p]) ^ n * f x)
  exact (inv_mul_cancel_left₀
    (pow_ne_zero n (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)) (f x)).symm

end Ladic
