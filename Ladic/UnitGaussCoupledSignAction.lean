/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.ValuationPolynomialUnitGaussCompletion
import Ladic.NormedCharacteristicThreeASGauge
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Topology.MetricSpace.Completion

/-! An isometric coefficient automorphism coupled to X↦−X acts on the
unit Gauss completion by a continuous ring automorphism. The uniformly
convergent AS gauge is natural under that action. -/
noncomputable section
namespace Ladic
open Polynomial UniformSpace
set_option autoImplicit false
variable {K : Type} [Field K] (v : Valuation K NNReal) (sigma : K ≃+* K)
  (hsigma : ∀ x : K, v (sigma x) = v x)

def unitGaussCoupledPolynomialEquiv : K[X] ≃+* K[X] :=
  (Polynomial.mapEquiv sigma).trans Polynomial.algEquivAevalNegX.toRingEquiv

theorem unitGaussCoupledPolynomial_apply (f : K[X]) :
    unitGaussCoupledPolynomialEquiv sigma f = (f.map sigma.toRingHom).comp (-X) := rfl

theorem unitGaussCoupledPolynomial_involutive (hss : Function.Involutive sigma) :
    Function.Involutive (unitGaussCoupledPolynomialEquiv sigma) := by
  have he : (unitGaussCoupledPolynomialEquiv sigma).toRingHom.comp
      (unitGaussCoupledPolynomialEquiv sigma).toRingHom = RingHom.id K[X] := by
    apply Polynomial.ringHom_ext
    · intro c
      change unitGaussCoupledPolynomialEquiv sigma (unitGaussCoupledPolynomialEquiv sigma (C c)) = C c
      simp only [unitGaussCoupledPolynomial_apply, Polynomial.map_C, Polynomial.C_comp]
      exact congrArg Polynomial.C (hss c)
    · change unitGaussCoupledPolynomialEquiv sigma (unitGaussCoupledPolynomialEquiv sigma X) = X
      simp only [unitGaussCoupledPolynomial_apply, Polynomial.map_neg, Polynomial.map_X,
        Polynomial.neg_comp, Polynomial.X_comp, neg_neg]
  intro f
  exact RingHom.congr_fun he f

include hsigma in
theorem unitGaussCoupledPolynomial_coeff_value (f : K[X]) (i : ℕ) :
    v ((unitGaussCoupledPolynomialEquiv sigma f).coeff i) = v (f.coeff i) := by
  change v (((f.map sigma.toRingHom).comp (-X)).coeff i) = _
  have hX : (-X : K[X]) = C (-1) * X := by simp
  rw [hX, Polynomial.comp_C_mul_X_coeff, Polynomial.coeff_map, map_mul, map_pow,
    v.map_neg, map_one, one_pow, mul_one]
  exact hsigma (f.coeff i)

include hsigma in
theorem unitGaussCoupledPolynomial_gaussNorm (f : K[X]) :
    (unitGaussCoupledPolynomialEquiv sigma f).gaussNorm (valuationRealAbsoluteValue v) 1 =
      f.gaussNorm (valuationRealAbsoluteValue v) 1 := by
  have hi (p : K[X]) : p.gaussNorm (valuationRealAbsoluteValue v) 1 =
      ⨆ i : ℕ, (v (p.coeff i) : ℝ) := by
    rw [← Polynomial.gaussNorm_coe_powerSeries (valuationRealAbsoluteValue v) p
      (c := 1) (by norm_num), PowerSeries.gaussNorm_eq]
    simp only [Polynomial.coeff_coe, one_pow, mul_one]
    rfl
  rw [hi, hi]
  apply congrArg (fun f : ℕ → ℝ => ⨆ i, f i)
  funext i
  exact congrArg (fun x : NNReal => (x : ℝ))
    (unitGaussCoupledPolynomial_coeff_value v sigma hsigma f i)

def unitGaussCoupledNormedPolynomialEquiv : unitGaussPolynomial v ≃+* unitGaussPolynomial v :=
  WithAbs.congr (polynomialUnitGaussAbsoluteValue v) (polynomialUnitGaussAbsoluteValue v)
    (unitGaussCoupledPolynomialEquiv sigma)

include hsigma in
theorem unitGaussCoupledNormedPolynomial_isometry :
    Isometry (unitGaussCoupledNormedPolynomialEquiv v sigma) := by
  apply AddMonoidHomClass.isometry_of_norm
  intro f
  change (unitGaussCoupledPolynomialEquiv sigma f.ofAbs).gaussNorm (valuationRealAbsoluteValue v) 1 =
    f.ofAbs.gaussNorm (valuationRealAbsoluteValue v) 1
  exact unitGaussCoupledPolynomial_gaussNorm v sigma hsigma f.ofAbs

include hsigma in
private theorem coupledInverse_isometry :
    Isometry (unitGaussCoupledNormedPolynomialEquiv v sigma).symm := by
  apply AddMonoidHomClass.isometry_of_norm
  intro f
  have h := (AddMonoidHomClass.isometry_iff_norm
    (unitGaussCoupledNormedPolynomialEquiv v sigma)).mp
      (unitGaussCoupledNormedPolynomial_isometry v sigma hsigma)
      ((unitGaussCoupledNormedPolynomialEquiv v sigma).symm f)
  simpa only [RingEquiv.apply_symm_apply] using h.symm

def unitGaussCoupledCompletionEquiv : unitGaussCompletion v ≃+* unitGaussCompletion v :=
  Completion.mapRingEquiv (unitGaussCoupledNormedPolynomialEquiv v sigma)
    (unitGaussCoupledNormedPolynomial_isometry v sigma hsigma).continuous
    (coupledInverse_isometry v sigma hsigma).continuous

theorem unitGaussCoupledCompletion_embedding (f : K[X]) :
    unitGaussCoupledCompletionEquiv v sigma hsigma (polynomialUnitGaussEmbedding v f) =
      polynomialUnitGaussEmbedding v (unitGaussCoupledPolynomialEquiv sigma f) := by
  change Completion.mapRingHom (unitGaussCoupledNormedPolynomialEquiv v sigma).toRingHom
    (unitGaussCoupledNormedPolynomial_isometry v sigma hsigma).continuous
    (WithAbs.toAbs (polynomialUnitGaussAbsoluteValue v) f) = _
  rw [Completion.mapRingHom_coe]
  rfl

theorem unitGaussCoupledCompletion_isometry :
    Isometry (unitGaussCoupledCompletionEquiv v sigma hsigma) :=
  (unitGaussCoupledNormedPolynomial_isometry v sigma hsigma).completion_map

theorem unitGaussCoupledCompletion_involutive (hss : Function.Involutive sigma) :
    Function.Involutive (unitGaussCoupledCompletionEquiv v sigma hsigma) := by
  intro x
  let e := unitGaussCoupledCompletionEquiv v sigma hsigma
  have hc : Continuous e := (unitGaussCoupledCompletion_isometry v sigma hsigma).continuous
  induction x using Completion.induction_on with
  | hp => exact isClosed_eq (hc.comp hc) continuous_id
  | ih f =>
    change e (e (polynomialUnitGaussEmbedding v f.ofAbs)) =
      polynomialUnitGaussEmbedding v f.ofAbs
    rw [unitGaussCoupledCompletion_embedding, unitGaussCoupledCompletion_embedding]
    exact congrArg (polynomialUnitGaussEmbedding v)
      (unitGaussCoupledPolynomial_involutive sigma hss f.ofAbs)

variable [CharP K 3]

theorem unitGaussCoupledCompletion_gauge (H : unitGaussCompletion v) (hH : ‖H‖ < 1) :
    unitGaussCoupledCompletionEquiv v sigma hsigma (smallFrobeniusASGauge H) =
      smallFrobeniusASGauge (unitGaussCoupledCompletionEquiv v sigma hsigma H) := by
  let e := unitGaussCoupledCompletionEquiv v sigma hsigma
  have hs := smallFrobeniusPowers_summable H hH
  have ht := hs.map_tsum e.toAddMonoidHom
    (unitGaussCoupledCompletion_isometry v sigma hsigma).continuous
  change e (∑' i : ℕ, H ^ (3 ^ i)) = ∑' i : ℕ, e (H ^ (3 ^ i)) at ht
  have hsum : e (∑' i : ℕ, H ^ (3 ^ i)) = ∑' i : ℕ, (e H) ^ (3 ^ i) := by
    simpa only [map_pow] using ht
  change e (-∑' i : ℕ, H ^ (3 ^ i)) = -∑' i : ℕ, (e H) ^ (3 ^ i)
  rw [map_neg, hsum]

end Ladic
