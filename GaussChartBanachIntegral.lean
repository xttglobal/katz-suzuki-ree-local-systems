/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GaussChartBanachPowerBounds
import Ladic.UnitGaussIntegralPolynomialDensity
import «Adic spaces».AffinoidRings

/-! Integral elements in Banach-valued discs. The topological definition
of power-boundedness agrees with boundedness of the powers in any
compatible Banach norm over a nontrivially valued ground field. -/
noncomputable section
namespace Katz.GaussChartSpecialization
open Ladic Polynomial Topology ValuationSpectrum
open scoped Pointwise
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1100000

theorem banachPowerBounded_iff_topological {L E : Type} [Field L] [NormedCommRing E]
    (v : Valuation L NNReal) (u : L →+* E) (hu : ∀ a, ‖u a‖ = (v a : ℝ))
    (π : L) (nz : π ≠ 0) (small : v π < 1) (z : E) :
    BanachPowerBounded z ↔ TopologicalRing.IsPowerBounded z := by
  constructor
  · rintro ⟨C,bd⟩ U hU
    obtain ⟨ε,pos,inside⟩ := Metric.mem_nhds_iff.mp hU
    have hp : 0 < ε / ((C:ℝ)+1) := by positivity
    refine ⟨Metric.ball 0 (ε/((C:ℝ)+1)),Metric.ball_mem_nhds _ hp,?_⟩
    rintro _ ⟨_,⟨n,rfl⟩,b,hb,rfl⟩
    apply inside
    simp only [Metric.mem_ball,dist_zero_right] at hb ⊢
    apply (norm_mul_le _ _).trans_lt
    calc
      ‖z^n‖ * ‖b‖ ≤ ((C:ℝ)+1)*‖b‖ := mul_le_mul_of_nonneg_right ((bd n).trans (by simp)) (norm_nonneg _)
      _ < ε := by rw [mul_comm]; exact (lt_div_iff₀ (by positivity)).mp hb
  · intro h
    obtain ⟨V,hV,within⟩ := h (Metric.ball 0 1) (Metric.ball_mem_nhds _ zero_lt_one)
    obtain ⟨ε,pos,inside⟩ := Metric.mem_nhds_iff.mp hV
    obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one pos (show (v π : ℝ) < 1 by exact_mod_cast small)
    let s := π^n
    have ns : s ≠ 0 := pow_ne_zero _ nz
    have smallS : u s ∈ V := by
      apply inside
      rw [Metric.mem_ball,dist_zero_right,hu]
      change (v (π^n):ℝ) < ε
      rwa [map_pow,NNReal.coe_pow]
    refine ⟨‖u s⁻¹‖₊,fun j => ?_⟩
    have near : (z^j)*(u s) ∈ Metric.ball 0 1 := within ⟨_,⟨j,rfl⟩,_,smallS,rfl⟩
    rw [Metric.mem_ball,dist_zero_right] at near
    have cancel : ((z^j)*u s)*u s⁻¹ = z^j := by rw [mul_assoc,← map_mul,mul_inv_cancel₀ ns,map_one,mul_one]
    calc
      ‖z^j‖ = ‖((z^j)*u s)*u s⁻¹‖ := congrArg norm cancel.symm
      _ ≤ ‖(z^j)*u s‖*‖u s⁻¹‖ := norm_mul_le _ _
      _ ≤ _ := mul_le_of_le_one_left (norm_nonneg _) near.le

theorem banachDisc_integral_image {L E : Type} [Field L] [CommRing E] [TopologicalSpace E] [IsTopologicalRing E]
    (v : Valuation L NNReal) (u : L →+* E) (P : Subring E) (plus : IsRingOfIntegralElements P)
    (base : ∀ b : v.valuationSubring, u b.val ∈ P) (g : unitGaussCompletion v →+* E)
    (cont : Continuous g) (coeff : g.comp ((polynomialUnitGaussEmbedding v).comp C) = u)
    (coord : g (polynomialUnitGaussEmbedding v X) ∈ P) (b : integralGauss v) : g b.val ∈ P := by
  let incl := (polynomialUnitGaussEmbedding v).comp (Polynomial.mapRingHom v.valuationSubring.subtype)
  have pol (p : v.valuationSubring[X]) : g (incl p) ∈ P := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [incl.map_add,g.map_add]
      exact P.add_mem hp hq
    | monomial n s =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,map_mul,map_pow]
      apply P.mul_mem
      · change g (polynomialUnitGaussEmbedding v ((C s).map v.valuationSubring.subtype)) ∈ P
        rw [Polynomial.map_C]
        change g (polynomialUnitGaussEmbedding v (C (s:L))) ∈ P
        rw [show g (polynomialUnitGaussEmbedding v (C (s:L))) = u s from RingHom.congr_fun coeff s]
        exact base s
      · apply P.pow_mem
        simpa [incl] using coord
  let V := g ⁻¹' (P : Set E)
  have closed : IsClosed V := (P.toAddSubgroup.isClosed_of_isOpen plus.isOpen).preimage cont
  change b.val ∈ V
  rw [← closed.closure_eq, Metric.mem_closure_iff]
  intro ε pos
  obtain ⟨p,close⟩ := unitGaussIntegralPolynomial_approximation v b.val b.property ε pos
  exact ⟨incl p,pol p,by simpa [dist_eq_norm,incl] using close⟩

end Katz.GaussChartSpecialization
