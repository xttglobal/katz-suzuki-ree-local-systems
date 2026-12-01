/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeCriticalTransitionScalars
import ReeGaussSignedAction
import ReeGeometryGenerators
import ReeLocalComparison

/-! Equivariance of both analytic correction terms on the critical disc.
Both are unique in their strict unit-norm neighbourhoods. -/

noncomputable section
namespace Ree.LaurentTower

open Ladic Polynomial
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 160000

variable {L : Type} [Field L] [CharP L 3]
variable (v : Valuation L NNReal)
variable (n : ℕ) (σ : L ≃+* L) (s η : Lˣ)
variable (hσ : σ (s : L) = ((η * s : Lˣ) : L)) (hη : η ^ (q n - 1) = 1)
variable (hv : ∀ x : L, v (σ x) = v x)
variable (sign : Bool)

private def gaussSign (sign : Bool) : L := if sign then -1 else 1
local notation "ε" => gaussSign (L := L) sign
local notation "ω" => ((η ^ a n)⁻¹ : Lˣ)
local notation "φ" => polynomialUnitGaussEmbedding v
local notation "γ" => reeGaussSignedAction v σ hv sign
local notation "G" => unitGaussCompletion v

private theorem signedPolynomial_formula (p : L[X]) :
    reeSignedPolynomial σ sign p = (p.map σ.toRingHom).comp (C ε * X) := by
  cases sign
  · change p.map σ.toRingHom = (p.map σ.toRingHom).comp (C 1 * X)
    simp
  · change unitGaussCoupledPolynomialEquiv σ p = (p.map σ.toRingHom).comp (C (-1) * X)
    rw [unitGaussCoupledPolynomial_apply, C_neg, C_1, neg_one_mul]

theorem reeGaussSignedAction_constant (x : L) : γ (φ (C x)) = φ (C (σ x)) := by
  rw [reeGaussSignedAction_embedding, signedPolynomial_formula, Polynomial.map_C, C_comp]
  rfl

theorem reeGaussSignedAction_square : γ (φ (X^2)) = φ (X^2) := by
  rw [reeGaussSignedAction_embedding]
  apply congrArg φ
  rw [signedPolynomial_formula, Polynomial.map_pow, Polynomial.map_X, pow_comp, X_comp, mul_pow, ← C_pow]
  cases sign <;> simp [gaussSign]

def reeInputLineAction : L[X] ≃+* L[X] :=
  (Polynomial.mapEquiv σ).trans (affineLineUnitScaleEquiv L ω)

include hσ hη in
theorem reeProductSemilinearInput :
    (originalGeometryProductRingAction n σ s η hσ hη).toRingHom.comp
        (algebraMap L[X] (OriginalLocalFourierProductAlgebra n (s : L))) =
      (algebraMap L[X] (OriginalLocalFourierProductAlgebra n (s : L))).comp
        (reeInputLineAction n σ η).toRingHom := by
  apply Polynomial.ringHom_ext
  · intro x
    change originalGeometryProductRingAction n σ s η hσ hη
      (algebraMap L[X] (OriginalLocalFourierProductAlgebra n (s : L)) (C x)) =
      algebraMap L[X] (OriginalLocalFourierProductAlgebra n (s : L))
        (((C x).map σ.toRingHom).comp (C (ω : L) * X))
    rw [Polynomial.map_C, C_comp]
    exact originalGeometryProductRingAction_constant n σ s η hσ hη x
  · change originalGeometryProductRingAction n σ s η hσ hη
      (algebraMap L[X] (OriginalLocalFourierProductAlgebra n (s : L)) X) =
      algebraMap L[X] (OriginalLocalFourierProductAlgebra n (s : L))
        ((((X : L[X]).map σ.toRingHom)).comp (C (ω : L) * X))
    rw [Polynomial.map_X, X_comp]
    exact originalGeometryProductRingAction_input n σ s η hσ hη

variable (c c' b b' : L)
variable (hc : c' = (η : L)^a n * σ c)
variable (hb : b' = (η : L)^a n * (gaussSign (L := L) sign * σ b))

include hc hb in
/-- The signed Gauss map intertwines the source input W and the original
semilinear input-line coordinate of the target chart. -/
theorem originalCriticalTransitionCoordinate :
    (reeSignedPolynomial σ sign).toRingHom.comp (Polynomial.compRingHom (C c + C b * X)) =
      (Polynomial.compRingHom (C c' + C b' * X)).comp (reeInputLineAction n σ η).toRingHom := by
  apply Polynomial.ringHom_ext
  · intro x
    change reeSignedPolynomial σ sign ((C x).comp (C c + C b * X)) =
      (((C x).map σ.toRingHom).comp (C (ω : L) * X)).comp (C c' + C b' * X)
    rw [C_comp, signedPolynomial_formula, Polynomial.map_C, C_comp, C_comp, C_comp]
  · change reeSignedPolynomial σ sign (X.comp (C c + C b * X)) =
      ((X.map σ.toRingHom).comp (C (ω : L) * X)).comp (C c' + C b' * X)
    rw [signedPolynomial_formula]
    simp only [X_comp, Polynomial.map_X, Polynomial.map_C, Polynomial.map_add, Polynomial.map_mul,
      add_comp, C_comp, mul_comp, mul_add, ← mul_assoc, ← C_mul]
    have hc' : (ω : L) * c' = σ c := by
      rw [hc, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, ← mul_assoc,
        inv_mul_cancel₀ (pow_ne_zero _ η.ne_zero), one_mul]
    have hb' : (ω : L) * b' = σ b * ε := by
      rw [hb, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, ← mul_assoc,
        inv_mul_cancel₀ (pow_ne_zero _ η.ne_zero), one_mul, mul_comm]
    rw [hc', hb']
    rfl

include hc hb hσ hη in
/-- The exact analytic error after removing the critical value and the
normalized quadratic term is transported without any scalar ambiguity. -/
theorem originalCriticalTransitionError :
    γ (φ (quadraticChartPhase n (s : L) c b - X^2)) =
      φ (quadraticChartPhase n (s : L) c' b' - X^2) := by
  rw [reeGaussSignedAction_embedding]
  apply congrArg φ
  have value := originalCriticalTransitionValue n σ s η hσ hη c c' hc
  have coordinate := RingHom.congr_fun (originalCriticalTransitionCoordinate n σ η sign c c' b b' hc hb)
    (descentPhase n (s : L))
  change reeSignedPolynomial σ sign ((descentPhase n (s : L)).comp (C c + C b * X)) =
    ((reeInputLineAction n σ η) (descentPhase n (s : L))).comp (C c' + C b' * X) at coordinate
  have phase : reeInputLineAction n σ η (descentPhase n (s : L)) = descentPhase n (s : L) := by
    change ((descentPhase n (s : L)).map σ.toRingHom).comp (C (ω : L) * X) = _
    rw [descentPhase_map]
    have h : σ.toRingHom (s : L) = ((η * s : Lˣ) : L) := hσ
    rw [h]
    exact localStalkCubicCovariance n s η hη
  have hC (x : L) : reeSignedPolynomial σ sign (C x) = C (σ x) := by
    rw [signedPolynomial_formula, Polynomial.map_C, C_comp]
    rfl
  have hX : reeSignedPolynomial σ sign ((X : L[X])^2) = X^2 := by
    rw [signedPolynomial_formula, Polynomial.map_pow, Polynomial.map_X, pow_comp, X_comp, mul_pow, ← C_pow]
    cases sign <;> simp [gaussSign]
  rw [quadraticChartPhase, map_sub, map_sub, coordinate, hC, value, phase, hX]
  rfl

include hc hb in
/-- The strict perturbation of the Kummer unit is transported as well. -/
theorem originalCriticalTransitionPerturbation :
    γ (φ (C (b / c) * X)) = φ (C (b' / c') * X) := by
  rw [reeGaussSignedAction_embedding]
  apply congrArg φ
  rw [signedPolynomial_formula, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
    mul_comp, C_comp, X_comp, ← mul_assoc, ← C_mul]
  congr 2
  change σ (b / c) * ε = _
  rw [map_div₀, hc, hb, mul_div_mul_left _ _ (pow_ne_zero _ η.ne_zero), div_eq_mul_inv,
    div_eq_mul_inv]
  ring

private theorem reeGaussSignedNorm (z : G) : ‖γ z‖ = ‖z‖ :=
  (AddMonoidHomClass.isometry_iff_norm γ).mp (reeGaussSignedAction_isometry v σ hv sign) z

include hc hb in
/-- The normalized analytic unit is respected by the signed critical
coordinate change. -/
theorem originalCriticalTransitionUnit (u u' : G)
    (hu : ‖u - 1‖ < 1) (hu' : ‖u' - 1‖ < 1)
    (he : u^2 = 1 + φ (C (b/c) * X))
    (he' : u'^2 = 1 + φ (C (b'/c') * X)) :
    γ u = u' := by
  have hs : ‖γ u - 1‖ < 1 := by
    rw [← map_one γ, ← map_sub, reeGaussSignedNorm]
    exact hu
  apply smallSquareRoot_unique (unitGaussCompletion_norm_nonarchimedean v) hs hu'
  rw [← map_pow, he, map_add, map_one, he',
    originalCriticalTransitionPerturbation v n σ η hv sign c c' b b' hc hb]

theorem smallCubicGauge_unique (g₁ g₂ : G)
    (h₁ : ‖g₁‖ < 1) (h₂ : ‖g₂‖ < 1) (heq : g₁^3 - g₁ = g₂^3 - g₂) :
    g₁ = g₂ := by
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  letI : NormOneClass G := ⟨unitGaussCoordinateNorm_one v⟩
  let d := g₁ - g₂
  have hs : ‖d‖ < 1 := by
    change ‖g₁ - g₂‖ < 1
    rw [sub_eq_add_neg]
    exact (unitGaussCompletion_norm_nonarchimedean v _ _).trans_lt
      (max_lt h₁ (by simpa only [norm_neg] using h₂))
  have hd : d^3 = d := by
    dsimp only [d]
    rw [sub_pow_char]
    linear_combination heq
  by_contra hn
  have hpos : 0 < ‖d‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  have hlt : ‖d‖^3 < ‖d‖ := pow_lt_self_of_lt_one₀ hpos hs (by decide)
  have hle : ‖d‖ ≤ ‖d‖^3 := calc
    _ = ‖d^3‖ := congrArg norm hd.symm
    _ ≤ _ := norm_pow_le d 3
  exact (not_lt_of_ge hle) hlt

include hc hb hσ hη in
/-- The strict Artin–Schreier correction is carried into the strict
correction of the target critical chart. -/
theorem originalCriticalTransitionGauge (g g' : G)
    (hg : ‖g‖ < 1) (hg' : ‖g'‖ < 1)
    (he : g^3-g = φ (quadraticChartPhase n (s : L) c b - X^2))
    (he' : g'^3-g' = φ (quadraticChartPhase n (s : L) c' b' - X^2)) :
    γ g = g' := by
  have hs : ‖γ g‖ < 1 := by rwa [reeGaussSignedNorm]
  apply smallCubicGauge_unique v (γ g) g' hs hg'
  rw [he', ← map_pow, ← map_sub, he,
    originalCriticalTransitionError v n σ s η hσ hη hv sign c c' b b' hc hb]

end Ree.LaurentTower
