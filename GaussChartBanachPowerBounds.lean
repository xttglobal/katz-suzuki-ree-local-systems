/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GaussChartBanachEvaluation
import Ladic.UnitGaussCoordinateNorm

/-! Continuous homomorphisms over a nontrivially valued field carry
bounded families to bounded families. Thus power-boundedness gives an
intrinsic condition on Banach-valued points of a closed rational disc. -/
noncomputable section
namespace Katz.GaussChartSpecialization
open Ladic Polynomial Topology
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

theorem uniformBound_of_continuous_over_field {L E F : Type} [Field L]
    [NormedCommRing E] [NormedCommRing F] (v : Valuation L NNReal)
    (u : L →+* E) (hu : ∀ a, ‖u a‖ = (v a : ℝ)) (u' : L →+* F)
    (f : E →+* F) (over : f.comp u = u') (cont : Continuous f)
    (π : L) (nz : π ≠ 0) (small : v π < 1)
    {ι : Type*} (x : ι → E) (C : NNReal) (bounded : ∀ i, ‖x i‖ ≤ C) :
    ∃ B : NNReal, ∀ i, ‖f (x i)‖ ≤ B := by
  obtain ⟨ε,pos,he⟩ := Metric.continuousAt_iff.mp (cont.continuousAt (x := 0)) 1 zero_lt_one
  have tiny : (v π : ℝ) < 1 := by exact_mod_cast small
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (show 0 < ε / (C+1) by positivity) tiny
  let s := π^n
  have ns : s ≠ 0 := pow_ne_zero _ nz
  have close (i) : ‖u s * x i‖ < ε := by
    apply (norm_mul_le _ _).trans_lt
    rw [hu,show v s = (v π)^n from map_pow v π n,NNReal.coe_pow]
    have strict := (lt_div_iff₀ (show 0 < (C:ℝ)+1 by positivity)).mp hn
    exact (mul_le_mul_of_nonneg_left ((bounded i).trans (by simp)) (by positivity)).trans_lt strict
  refine ⟨‖u' s⁻¹‖₊,?_⟩
  intro i
  have near : ‖f (u s * x i)‖ < 1 := by
    simpa only [map_zero,dist_zero_right] using he (show dist (u s * x i) 0 < ε by simpa using close i)
  have cancel : u' s⁻¹ * f (u s * x i) = f (x i) := by
    rw [map_mul,show f (u s) = u' s from RingHom.congr_fun over s,← mul_assoc,← map_mul,inv_mul_cancel₀ ns,map_one,one_mul]
  calc
    ‖f (x i)‖ = ‖u' s⁻¹ * f (u s * x i)‖ := congrArg norm cancel.symm
    _ ≤ ‖u' s⁻¹‖ * ‖f (u s * x i)‖ := norm_mul_le _ _
    _ ≤ _ := mul_le_of_le_one_right (norm_nonneg _) near.le

theorem BanachPowerBounded.map {L E F : Type} [Field L] [NormedCommRing E] [NormedCommRing F]
    (v : Valuation L NNReal) (π : L) (nz : π ≠ 0) (small : v π < 1)
    (u : L →+* E) (hu : ∀ a, ‖u a‖ = (v a : ℝ)) (u' : L →+* F)
    (f : E →+* F) (over : f.comp u = u') (cont : Continuous f) {z : E}
    (h : BanachPowerBounded z) : BanachPowerBounded (f z) := by
  obtain ⟨C,hC⟩ := h
  obtain ⟨B,hB⟩ := uniformBound_of_continuous_over_field v u hu u' f over cont π nz small (fun n => z^n) C hC
  exact ⟨B,fun n => by simpa using hB n⟩

theorem unitGauss_variable_powerBounded {L : Type} [Field L] (v : Valuation L NNReal) :
    BanachPowerBounded (polynomialUnitGaussEmbedding v (X : L[X])) := by
  refine ⟨1,fun n => ?_⟩
  cases n with
  | zero => simp only [pow_zero,unitGaussCoordinateNorm_one,NNReal.coe_one,le_refl]
  | succ n =>
    exact (norm_pow_le' _ (Nat.succ_pos n)).trans (by simp [unitGaussCoordinateNorm_X])

theorem unitGauss_scalar_isometry {L : Type} [Field L] (v : Valuation L NNReal) (a : L) :
    ‖(polynomialUnitGaussEmbedding v).comp C a‖ = (v a : ℝ) := by
  rw [RingHom.comp_apply,polynomialUnitGaussEmbedding_norm,gaussNorm_C]
  rfl

end Katz.GaussChartSpecialization
