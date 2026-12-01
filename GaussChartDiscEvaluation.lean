/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GaussChartSpecialization
import Mathlib.Topology.Algebra.UniformRing

/-! Continuous field-valued points of the completed coordinate algebra.
Evaluation of polynomials on a closed disc is nonexpanding in its Gauss
norm, so it extends uniquely to the analytic chart. -/
noncomputable section
namespace Katz.GaussChartSpecialization
open Ladic Polynomial UniformSpace
set_option backward.isDefEq.respectTransparency false
variable {L E : Type} [Field L] [NormedField E] [IsUltrametricDist E]
    (v : Valuation L NNReal) (u : L →+* E) (hu : ∀ a, ‖u a‖ = (v a : ℝ))

include hu in
private theorem eval_bound (z : E) (hz : ‖z‖ ≤ 1) (p : L[X]) :
    ‖p.eval₂ u z‖ ≤ p.gaussNorm (valuationRealAbsoluteValue v) 1 := by
  rw [eval₂_eq_sum, Polynomial.sum_def]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
  · change 0 ≤ polynomialUnitGaussAbsoluteValue v p
    exact (polynomialUnitGaussAbsoluteValue v).nonneg _
  · intro i _
    rw [norm_mul, hu, norm_pow]
    refine (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) hz)).trans ?_
    change (valuationRealAbsoluteValue v) (p.coeff i) ≤ _
    simpa only [one_pow,mul_one] using p.le_gaussNorm (valuationRealAbsoluteValue v) (by norm_num : 0 ≤ (1:ℝ)) i

private def polynomialEvaluation (z : E) : unitGaussPolynomial v →+* E :=
  (eval₂RingHom u z).comp (WithAbs.equiv (polynomialUnitGaussAbsoluteValue v)).toRingHom

include hu in
private theorem polynomialEvaluation_cont (z : E) (hz : ‖z‖ ≤ 1) :
    Continuous (polynomialEvaluation v u z) := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one, one_mul, dist_eq_norm, ← map_sub]
  exact eval_bound v u hu z hz _

variable [CompleteSpace E]

def gaussDiscEvaluation (z : E) (hz : ‖z‖ ≤ 1) : unitGaussCompletion v →+* E :=
  Completion.extensionHom (polynomialEvaluation v u z) (polynomialEvaluation_cont v u hu z hz)

theorem gaussDiscEvaluation_polynomial (z : E) (hz : ‖z‖ ≤ 1) (p : L[X]) :
    gaussDiscEvaluation v u hu z hz (polynomialUnitGaussEmbedding v p) = p.eval₂ u z :=
  Completion.extensionHom_coe _ _ ((WithAbs.equiv (polynomialUnitGaussAbsoluteValue v)).symm p)

theorem gaussDiscEvaluation_cont (z : E) (hz : ‖z‖ ≤ 1) :
    Continuous (gaussDiscEvaluation v u hu z hz) := Completion.continuous_extension

theorem gaussDiscEvaluation_contracts (z : E) (hz : ‖z‖ ≤ 1) (a : unitGaussCompletion v) :
    ‖gaussDiscEvaluation v u hu z hz a‖ ≤ ‖a‖ := by
  induction a using Completion.induction_on with
  | hp => exact isClosed_le (continuous_norm.comp (gaussDiscEvaluation_cont v u hu z hz)) continuous_norm
  | ih a =>
    rw [Completion.norm_coe]
    rw [show gaussDiscEvaluation v u hu z hz (a : unitGaussCompletion v) =
      polynomialEvaluation v u z a from Completion.extensionHom_coe _ _ a]
    exact eval_bound v u hu z hz _

theorem gaussDiscEvaluation_unique (f : unitGaussCompletion v →+* E) (cont : Continuous f)
    (coeff : ∀ a, f (polynomialUnitGaussEmbedding v (C a)) = u a)
    (z : E) (hz : ‖z‖ ≤ 1) (var : f (polynomialUnitGaussEmbedding v X) = z) :
    f = gaussDiscEvaluation v u hu z hz := by
  have pol : f.comp (polynomialUnitGaussEmbedding v) = eval₂RingHom u z :=
    Polynomial.ringHom_ext (fun a => (coeff a).trans (eval₂_C ..).symm)
      (var.trans (eval₂_X ..).symm)
  apply RingHom.ext
  intro a
  induction a using Completion.induction_on with
  | hp => exact isClosed_eq cont (gaussDiscEvaluation_cont v u hu z hz)
  | ih a =>
    let p := WithAbs.equiv (polynomialUnitGaussAbsoluteValue v) a
    change f (polynomialUnitGaussEmbedding v p) = gaussDiscEvaluation v u hu z hz (polynomialUnitGaussEmbedding v p)
    rw [gaussDiscEvaluation_polynomial]
    exact DFunLike.congr_fun pol p

theorem gaussDiscEvaluation_coordinate (c : L) (r : Lˣ) (z : E) (hz : ‖z‖ ≤ 1) :
    gaussDiscEvaluation v u hu z hz (coordinate v c r X) = u c + u (r : L) * z := by
  change gaussDiscEvaluation v u hu z hz (polynomialUnitGaussEmbedding v (aeval _ X)) = _
  rw [aeval_X, gaussDiscEvaluation_polynomial]
  simp

end Katz.GaussChartSpecialization
