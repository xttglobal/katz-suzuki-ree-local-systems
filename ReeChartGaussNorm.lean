/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GaussChartAdicComplete
import Mathlib.RingTheory.Polynomial.ScaleRoots

/-! Norms attained over the ground field and reduction of a monic equation
after clearing a scalar denominator. -/
noncomputable section
namespace Katz.GaussChartSpecialization
open Polynomial Ladic

theorem unitGauss_norm_value {L : Type} [Field L] (v : Valuation L NNReal)
    (x : unitGaussCompletion v) : ∃ a : L, ‖x‖ = (v a : ℝ) := by
  by_cases hx : x = 0
  · exact ⟨0,by simp [hx]⟩
  obtain ⟨f,hf⟩ := polynomialUnitGaussEmbedding_approximation v x ‖x‖ (norm_pos_iff.mpr hx)
  let y := polynomialUnitGaussEmbedding v f
  have hxy : ‖x‖ ≤ ‖y‖ := by
    have h := unitGaussCompletion_norm_nonarchimedean v (x-y) y
    rw [sub_add_cancel] at h
    exact (le_max_iff.mp h).resolve_left (not_le.mpr hf)
  have hyx := unitGaussCompletion_norm_nonarchimedean v (y-x) x
  rw [sub_add_cancel,norm_sub_rev] at hyx
  have eq : ‖x‖ = ‖y‖ := le_antisymm hxy (hyx.trans (max_le hf.le le_rfl))
  obtain ⟨i,hi⟩ := f.exists_eq_gaussNorm (valuationRealAbsoluteValue v) 1
  refine ⟨f.coeff i,eq.trans ?_⟩
  rw [show ‖y‖ = _ from polynomialUnitGaussEmbedding_norm v f,hi, one_pow,mul_one]
  rfl

theorem unitGauss_norm_scalar {L : Type} [Field L] (v : Valuation L NNReal)
    (a : L) (x : unitGaussCompletion v) :
    ‖polynomialUnitGaussEmbedding v (C a) * x‖ = (v a : ℝ) * ‖x‖ := by
  let f := (polynomialUnitGaussEmbedding v).comp (C : L →+* L[X])
  have hn (b : L) : ‖f b‖ = (v b : ℝ) := by
    change ‖polynomialUnitGaussEmbedding v (C b)‖ = _
    rw [polynomialUnitGaussEmbedding_norm,gaussNorm_C]
    rfl
  change ‖f a * x‖ = _
  by_cases ha : a = 0
  · simp [ha]
  apply le_antisymm
  · exact (norm_mul_le _ _).trans_eq (by rw [hn])
  · have pos : 0 < (v a : ℝ) := by exact_mod_cast v.pos_iff.mpr ha
    have h := norm_mul_le (f a⁻¹) (f a * x)
    rw [← mul_assoc,← map_mul,inv_mul_cancel₀ ha,map_one,one_mul,hn,map_inv₀,NNReal.coe_inv] at h
    exact (le_inv_mul_iff₀ pos).mp h

/-- If a scalar multiple of an integral element is bounded, reducing the
multiple modulo an ideal containing the scalar gives a nilpotent. -/
theorem integral_scaled_reduction_zero {B T D : Type*} [CommRing B] [CommRing T] [CommRing D]
    [IsReduced D] (g : B →+* T) (inj : Function.Injective g) (q : B →+* D)
    {x : T} (hx : g.IsIntegralElem x) {s b : B} (hs : q s = 0) (hb : g b = g s * x) :
    q b = 0 := by
  nontriviality D
  obtain ⟨f,monic,root⟩ := hx
  have hur : (f.scaleRoots s).eval b = 0 := by
    apply inj
    rw [map_zero,← Polynomial.eval₂_at_apply,hb,Polynomial.scaleRoots_eval₂_mul,root,mul_zero]
  have red := congrArg q hur
  rw [← Polynomial.eval_map_apply,map_zero,Polynomial.map_scaleRoots _ _ _ (by simp [monic.leadingCoeff]),
    hs,Polynomial.scaleRoots_zero,(monic.map q).leadingCoeff,one_smul,Polynomial.eval_pow,Polynomial.eval_X] at red
  exact isNilpotent_iff_eq_zero.mp ⟨_,red⟩

end Katz.GaussChartSpecialization
