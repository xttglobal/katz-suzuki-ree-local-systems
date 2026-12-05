/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.ComponentModel.ReePhase
import Full.ComponentModel.ASModel
import Ree.ReeCurveProper

/-! # Ree charts: the generic map of the origin component model

`Q = InfinityChart.gluedCurve n s hs` maps to the origin component model
`asModel O 3 M F₀`, with `O = v.valuationSubring`, `F₀ = originModelPhaseO`,
`M = InfinityChart.scaleExponent n` (so `3M = 2D + 1`).

On the affine chart `Z ↦ ξ/σ`, `W ↦ Y`; on the infinity chart `w ↦ σ u`,
`V ↦ σ^M · root` (`u = 1/ξ`). The two agree on the overlap through the
Laurent map `T ↦ σ T`. Here `σ = zeroQuadraticChartXScale n s`.
-/

noncomputable section
namespace Ree.ComponentModel
open Polynomial Ladic CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Katz.ComponentModel Ree.InfinityChart
open scoped TensorProduct LaurentPolynomial
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option quotPrecheck false

/-! ## Generic helpers -/

theorem adjoinRoot_ringHom_ext {R S : Type*} [CommRing R] [CommRing S] {f : R[X]}
    {g₁ g₂ : AdjoinRoot f →+* S}
    (hb : g₁.comp (AdjoinRoot.of f) = g₂.comp (AdjoinRoot.of f))
    (hr : g₁ (AdjoinRoot.root f) = g₂ (AdjoinRoot.root f)) : g₁ = g₂ := by
  apply Ideal.Quotient.ringHom_ext
  apply Polynomial.ringHom_ext
  · intro a
    exact RingHom.congr_fun hb a
  · exact hr

theorem coeff_comp_C_mul_X {R : Type*} [CommRing R] (p : R[X]) (a : R) (k : ℕ) :
    (p.comp (C a * X)).coeff k = a ^ k * p.coeff k := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [add_comp, hp, hq, mul_add]
  | monomial j c =>
    rw [monomial_comp, mul_pow, ← C_pow, ← mul_assoc, ← C_mul, coeff_C_mul_X_pow, coeff_monomial]
    by_cases h : k = j
    · subst h; simp; ring
    · simp [h, Ne.symm h]

section Origin
variable {L Γ : Type} [Field L] [CharP L 3] [LinearOrderedCommGroupWithZero Γ]
  (v : Valuation L Γ) (n : ℕ) (s : L)

local notation "O" => v.valuationSubring
local notation "σ" => zeroQuadraticChartXScale n s
local notation "M" => scaleExponent n
set_option hygiene false in
local notation "F₀" => originModelPhaseO v n s hs hvs

theorem originScale_ne_zero (hs : s ≠ 0) : (σ : L) ≠ 0 := by
  unfold zeroQuadraticChartXScale
  exact inv_ne_zero (pow_ne_zero _ hs)

theorem originModelPhase_natDegree_le_three (hs : s ≠ 0) (hvs : 1 < v s) :
    (F₀).natDegree ≤ 3 * M := by
  have h := originModelPhaseO_natDegree_le v n s hs hvs
  have e := scaleExponent_identity n
  omega

/-- The affine coordinate change on `O[Z]`: `Z ↦ ξ / σ`. -/
def originAffineBase : O[X] →+* L[X] :=
  (Polynomial.compRingHom (C (σ)⁻¹ * X)).comp (Polynomial.mapRingHom v.valuationSubring.subtype)

/-- The infinity coordinate change on `O[w]`: `w ↦ σ u`. -/
def originInfinityBase : O[X] →+* L[X] :=
  (Polynomial.compRingHom (C (σ) * X)).comp (Polynomial.mapRingHom v.valuationSubring.subtype)

theorem originAffineBase_phase (hs : s ≠ 0) (hvs : 1 < v s) : originAffineBase v n s (F₀) = quadraticLocalCubicPhase n s := by
  change ((F₀).map v.valuationSubring.subtype).comp (C (σ)⁻¹ * X) = _
  rw [originModelPhaseO_map, ← originModelPhase_spec n s hs, comp_assoc]
  have : (C (σ) * X).comp (C (σ)⁻¹ * X) = (X : L[X]) := by
    rw [mul_comp, C_comp, X_comp, ← mul_assoc, ← C_mul, mul_inv_cancel₀ (originScale_ne_zero n s hs),
      C_1, one_mul]
  rw [this, comp_X]

/-- The affine chart map `O[Z][W]/(W³ − W − F₀) → L[ξ][Y]/(Y³ − Y − f)`. -/
def originAffineMap (hs : s ≠ 0) (hvs : 1 < v s) : asAffineRing O 3 (F₀) →+* QuadraticLocalCurveAlgebra n s :=
  AdjoinRoot.lift ((algebraMap L[X] (QuadraticLocalCurveAlgebra n s)).comp (originAffineBase v n s))
    (primeASGenerator 3 (quadraticLocalCubicPhase n s)) (by
      have h := primeASPolynomial_eval₂ 3
        ((algebraMap L[X] (QuadraticLocalCurveAlgebra n s)).comp (originAffineBase v n s)) (F₀)
        (primeASGenerator 3 (quadraticLocalCubicPhase n s))
      rw [h, RingHom.comp_apply, originAffineBase_phase v n s hs hvs, primeASGenerator_equation,
        sub_self])

/-- The key coefficient identity at infinity:
`(reflect (3M) (f(σZ)))(σ u) = σ^{3M} · u · reverse f`. -/
theorem originReflect_identity (hs : s ≠ 0) :
    (reflect (3 * M) ((quadraticLocalCubicPhase n s).comp (C (σ) * X))).comp (C (σ) * X) =
      C ((σ) ^ (3 * M)) * (X * (quadraticLocalCubicPhase n s).reverse) := by
  set f := quadraticLocalCubicPhase n s
  have hdeg : f.natDegree = 2 * D n := quadraticLocalCubicPhase_natDegree n s hs
  have e := scaleExponent_identity n
  ext j
  rw [coeff_comp_C_mul_X, coeff_reflect, coeff_comp_C_mul_X, coeff_C_mul]
  rcases j with _ | k
  · rw [coeff_X_mul_zero, revAt_le (Nat.zero_le _), Nat.sub_zero,
      coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < 3 * M)]
    ring
  · rw [coeff_X_mul, coeff_reverse, hdeg]
    by_cases hk : k ≤ 2 * D n
    · rw [revAt_le (by omega : k + 1 ≤ 3 * M), revAt_le hk,
        show 3 * M - (k + 1) = 2 * D n - k by omega, ← mul_assoc, ← pow_add,
        show k + 1 + (2 * D n - k) = 3 * M by omega]
    · rw [revAt_eq_self_of_lt (by omega : 3 * M < k + 1), revAt_eq_self_of_lt (by omega),
        coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < k + 1),
        coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < k)]
      ring

theorem originInfinityBase_reflect (hs : s ≠ 0) (hvs : 1 < v s) :
    originInfinityBase v n s (asReflect O 3 M (F₀)) =
      C ((σ) ^ (3 * M)) * (X * (quadraticLocalCubicPhase n s).reverse) := by
  change ((reflect (3 * M) (F₀)).map v.valuationSubring.subtype).comp (C (σ) * X) = _
  rw [← reflect_map, originModelPhaseO_map, ← originModelPhase_spec n s hs]
  exact originReflect_identity n s hs

/-- The infinity chart map `O[w][V]/(V³ − w^{2M}V − F₀♯) → L[u][R]/(R³ − u^{2M}R − u·rev f)`. -/
def originInfinityMap (hs : s ≠ 0) (hvs : 1 < v s) : asInfinityRing O 3 M (F₀) →+* CoordinateAlgebra n s :=
  AdjoinRoot.lift ((algebraMap L[X] (CoordinateAlgebra n s)).comp (originInfinityBase v n s))
    (algebraMap L[X] (CoordinateAlgebra n s) (C ((σ) ^ M)) * AdjoinRoot.root (equation n s)) (by
      set i := (algebraMap L[X] (CoordinateAlgebra n s)).comp (originInfinityBase v n s)
      set R := AdjoinRoot.root (equation n s)
      have hR : R ^ 3 - algebraMap L[X] (CoordinateAlgebra n s) (X ^ (2 * M)) * R =
          algebraMap L[X] (CoordinateAlgebra n s) (X * (quadraticLocalCubicPhase n s).reverse) :=
        cubicRoot_equation (X ^ (2 * scaleExponent n) : L[X])
          (X * (quadraticLocalCubicPhase n s).reverse)
      have hX : i (X ^ ((3 - 1) * M)) =
          algebraMap L[X] (CoordinateAlgebra n s) (C ((σ) ^ (2 * M))) *
            algebraMap L[X] _ (X ^ (2 * M)) := by
        rw [← map_mul]
        show algebraMap L[X] (CoordinateAlgebra n s) (((X ^ ((3 - 1) * M) : O[X]).map
          v.valuationSubring.subtype).comp (C (σ) * X)) = _
        rw [Polynomial.map_pow, Polynomial.map_X, pow_comp, X_comp, mul_pow, ← C_pow,
          show (3 - 1) * M = 2 * M by omega]
      have hF : i (asReflect O 3 M (F₀)) =
          algebraMap L[X] (CoordinateAlgebra n s) (C ((σ) ^ (3 * M))) *
            algebraMap L[X] _ (X * (quadraticLocalCubicPhase n s).reverse) := by
        rw [← map_mul, ← originInfinityBase_reflect v n s hs hvs]
        rfl
      simp only [asInfinityPolynomial, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C]
      rw [hX, hF]
      have hc : ∀ k : ℕ, algebraMap L[X] (CoordinateAlgebra n s) (C ((σ) ^ k)) =
          algebraMap L[X] (CoordinateAlgebra n s) (C (σ)) ^ k := fun k => by
        rw [C_pow, map_pow]
      rw [hc, hc, hc]
      linear_combination (algebraMap L[X] (CoordinateAlgebra n s) (C (σ))) ^ (3 * M) * hR)

end Origin

end Ree.ComponentModel
