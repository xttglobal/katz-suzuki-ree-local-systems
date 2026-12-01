/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.IdealPowerAutomorphism

/-! Prime-to-characteristic local rigidity. A finite-order automorphism with
invertible order, trivial residue action and trivial cotangent action is the
identity on a Noetherian local ring. The proof uses the ideal filtration and
Krull intersection; no completion or coefficient-field choice. -/

@[expose] public section
namespace Ladic
variable {R : Type*} [CommRing R]

theorem automorphism_difference_mem_all_powers (I : Ideal R) (σ : R ≃+* R)
    (hres : ∀ x : R, σ x - x ∈ I)
    (hfirst : ∀ x ∈ I, σ x - x ∈ I ^ 2)
    (m : ℕ) (hm : IsUnit (m : R)) (horder : σ ^ m = 1)
    (x : R) (n : ℕ) : σ x - x ∈ I ^ n := by
  induction n with
  | zero => simp only [pow_zero, Ideal.one_eq_top, Submodule.mem_top]
  | succ n ih =>
    have hd := automorphism_sub_mem_ideal_pow_succ I σ hres hfirst n ih
    have hs : ∑ j ∈ Finset.range m, ((σ ^ j) (σ x - x) - (σ x - x)) ∈ I ^ (n + 1) := by
      apply Ideal.sum_mem
      intro j hj
      exact automorphism_pow_sub_mem (I ^ (n + 1)) σ
        (fun y hy => automorphism_mem_ideal_pow I σ hres (n + 1) hy) hd j
    rw [Finset.sum_sub_distrib, automorphism_sum_difference, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, horder, RingAut.one_apply, sub_self, zero_sub] at hs
    have hmul : (m : R) * (σ x - x) ∈ I ^ (n + 1) := by
      simpa only [neg_neg] using (I ^ (n + 1)).neg_mem hs
    exact (Ideal.unit_mul_mem_iff_mem _ hm).mp hmul

theorem localAutomorphism_eq_one_of_trivial_firstOrder [IsNoetherianRing R] [IsLocalRing R]
    (σ : R ≃+* R)
    (hres : ∀ x : R, σ x - x ∈ IsLocalRing.maximalIdeal R)
    (hfirst : ∀ x ∈ IsLocalRing.maximalIdeal R,
      σ x - x ∈ IsLocalRing.maximalIdeal R ^ 2)
    (m : ℕ) (hm : IsUnit (m : R)) (horder : σ ^ m = 1) : σ = 1 := by
  apply RingEquiv.ext
  intro x
  change σ x = x
  apply sub_eq_zero.mp
  have hx : σ x - x ∈ ⨅ n : ℕ, IsLocalRing.maximalIdeal R ^ n := by
    exact (Submodule.mem_iInf _).mpr
      (automorphism_difference_mem_all_powers _ σ hres hfirst m hm horder x)
  rw [Ideal.iInf_pow_eq_bot_of_isLocalRing _ (IsLocalRing.maximalIdeal.isMaximal R).ne_top] at hx
  exact hx

end Ladic
