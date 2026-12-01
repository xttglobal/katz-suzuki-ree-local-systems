/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GaussChartDiscEvaluation

/-! The one-variable Tate algebra represents the closed unit disc on
complete nonarchimedean Banach algebras. A coordinate whose powers
have a uniform bound may be evaluated even when its norm exceeds one. -/
noncomputable section
namespace Katz.GaussChartSpecialization
open Ladic Polynomial UniformSpace
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
variable {L E : Type} [Field L] [NormedCommRing E] [IsUltrametricDist E]
    (v : Valuation L NNReal) (u : L →+* E) (hu : ∀ a, ‖u a‖ = (v a : ℝ))

/-- Banach-algebra power-boundedness with respect to the given Banach norm. -/
def BanachPowerBounded (z : E) : Prop := ∃ M : NNReal, ∀ n : ℕ, ‖z^n‖ ≤ M

include hu in
theorem banachEval_bound (z : E) (M : NNReal) (hz : ∀ n : ℕ, ‖z^n‖ ≤ M) (p : L[X]) :
    ‖p.eval₂ u z‖ ≤ (M : ℝ) * p.gaussNorm (valuationRealAbsoluteValue v) 1 := by
  have nonneg : 0 ≤ p.gaussNorm (valuationRealAbsoluteValue v) 1 :=
    (polynomialUnitGaussAbsoluteValue v).nonneg _
  rw [eval₂_eq_sum, Polynomial.sum_def]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg M.coe_nonneg nonneg)
  intro i _
  calc
    ‖u (p.coeff i) * z^i‖ ≤ ‖u (p.coeff i)‖ * ‖z^i‖ := norm_mul_le _ _
    _ ≤ p.gaussNorm (valuationRealAbsoluteValue v) 1 * M := by
      apply mul_le_mul _ (hz i) (norm_nonneg _) nonneg
      rw [hu]
      change valuationRealAbsoluteValue v (p.coeff i) ≤ _
      simpa only [one_pow,mul_one] using p.le_gaussNorm (valuationRealAbsoluteValue v) (by norm_num : 0 ≤ (1:ℝ)) i
    _ = _ := mul_comm _ _

private def banachPolynomialMap (z : E) : unitGaussPolynomial v →+* E :=
  (eval₂RingHom u z).comp (WithAbs.equiv (polynomialUnitGaussAbsoluteValue v)).toRingHom

include hu in
private theorem banachPolynomialMap_lipschitz (z : E) (M : NNReal) (hz : ∀ n : ℕ, ‖z^n‖ ≤ M) :
    LipschitzWith M (banachPolynomialMap v u z) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [dist_eq_norm, ← map_sub]
  exact banachEval_bound v u hu z M hz _

variable [CompleteSpace E]

def banachDiscEvaluation (z : E) (hz : BanachPowerBounded z) : unitGaussCompletion v →+* E :=
  Completion.extensionHom (banachPolynomialMap v u z) (banachPolynomialMap_lipschitz v u hu z hz.choose hz.choose_spec).continuous

theorem banachDiscEvaluation_polynomial (z : E) (hz : BanachPowerBounded z) (p : L[X]) :
    banachDiscEvaluation v u hu z hz (polynomialUnitGaussEmbedding v p) = p.eval₂ u z :=
  Completion.extensionHom_coe _ _ ((WithAbs.equiv (polynomialUnitGaussAbsoluteValue v)).symm p)

theorem banachDiscEvaluation_continuous (z : E) (hz : BanachPowerBounded z) :
    Continuous (banachDiscEvaluation v u hu z hz) := Completion.continuous_extension

theorem banachDiscEvaluation_bound (z : E) (hz : BanachPowerBounded z)
    (M : NNReal) (bound : ∀ n : ℕ, ‖z^n‖ ≤ M) (s : unitGaussCompletion v) :
    ‖banachDiscEvaluation v u hu z hz s‖ ≤ (M : ℝ) * ‖s‖ := by
  induction s using Completion.induction_on with
  | hp =>
    exact isClosed_le (continuous_norm.comp (banachDiscEvaluation_continuous v u hu z hz)) (continuous_const.mul continuous_norm)
  | ih p =>
    rw [Completion.norm_coe]
    rw [show banachDiscEvaluation v u hu z hz (p : unitGaussCompletion v) = banachPolynomialMap v u z p from Completion.extensionHom_coe _ _ p]
    exact banachEval_bound v u hu z M bound _

theorem banachDiscEvaluation_unique (f : unitGaussCompletion v →+* E) (cont : Continuous f)
    (coeff : ∀ a, f (polynomialUnitGaussEmbedding v (C a)) = u a)
    (z : E) (hz : BanachPowerBounded z) (var : f (polynomialUnitGaussEmbedding v X) = z) :
    f = banachDiscEvaluation v u hu z hz := by
  have pol : f.comp (polynomialUnitGaussEmbedding v) = eval₂RingHom u z :=
    Polynomial.ringHom_ext (fun a => (coeff a).trans (eval₂_C ..).symm)
      (var.trans (eval₂_X ..).symm)
  apply RingHom.ext
  intro s
  induction s using Completion.induction_on with
  | hp => exact isClosed_eq cont (banachDiscEvaluation_continuous v u hu z hz)
  | ih s =>
    let p := WithAbs.equiv (polynomialUnitGaussAbsoluteValue v) s
    change f (polynomialUnitGaussEmbedding v p) = banachDiscEvaluation v u hu z hz (polynomialUnitGaussEmbedding v p)
    rw [banachDiscEvaluation_polynomial]
    exact DFunLike.congr_fun pol p

theorem banachDiscEvaluation_coordinate (c : L) (r : Lˣ) (z : E) (hz : BanachPowerBounded z) :
    banachDiscEvaluation v u hu z hz (coordinate v c r X) = u c + u (r : L) * z := by
  change banachDiscEvaluation v u hu z hz (polynomialUnitGaussEmbedding v (aeval _ X)) = _
  rw [aeval_X,banachDiscEvaluation_polynomial]
  simp

end Katz.GaussChartSpecialization
