/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.ComponentModel.ReeChartMapsCompat
import Full.ComponentModel.ReeChartFactory

/-! # The cusp datum and the cusp chart map on a separated chart

* The chart rings are `canonicalChartRings red model κ hκ : ChartRings O B T D`
  (`ReeChartMapsCompat.lean`) for a canonical chart model (`D` finite free over `k[Z]`, reduced).
* `cuspDatum_exists`: let `A` be an `L[X]`-algebra with `ξ`, `ξ² = s X` (the Kummer
  coordinate of the Ree curve; `X` the coordinate of the chart base). On the chart of
  centre `a`, scale `r` (`X = a + r Z`), let `z, ρ ∈ L` with `z² = s a_k`, `a_k ≠ a`.
  If `v r < v (a_k − a)` and `v (2zρ), v (ρ²) < v (s (a_k − a))`, then on `T` the element
  `ξ − z` is a unit and `τ = ρ/(ξ − z)` satisfies `τ² + α₁ τ + α₀ = 0` with Gauss scalars
  `‖α₁‖, ‖α₀‖ < 1`.
* `cuspData_of_generic`: for a ring map `φA : O[Z][W]/(W³ − W − F) → A` with
  `Z ↦ (ξ − z)/ρ` (the component's generic map on `A`) this gives `CuspData` whose affine
  values are exactly `restrict ∘ φA`; then `reeCuspChart_generic` reads
  `Spec g ≫ chart = Spec (restrict ∘ φA) ≫ asAffineChart` (`cuspChart_exists`).
-/
noncomputable section
namespace Katz.ComponentModel
open Polynomial Ladic CategoryTheory CategoryTheory.Limits AlgebraicGeometry
  Katz.GaussChartSpecialization Ree.ChartImage
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

/-! ## The algebra of the cusp datum -/

/-- `t = e − z` with `t² + 2 z t + λ = 0`, `λ` invertible: then `τ = ρ / t` is a unit with
`τ² + 2zρλ⁻¹ τ + ρ²λ⁻¹ = 0`. -/
theorem cuspAlgebra {G T : Type} [CommRing G] [CommRing T] (aT : G →+* T) (e : T)
    (zc ρc ρi lam li : G) (hρ : ρc * ρi = 1) (hl : lam * li = 1) (he : e ^ 2 = aT (zc ^ 2 - lam)) :
    ∃ τ : Tˣ, (τ : T) ^ 2 + aT (2 * zc * ρc * li) * τ + aT (ρc ^ 2 * li) = 0 ∧
      ((τ⁻¹ : Tˣ) : T) = (e - aT zc) * aT ρi := by
  set Z := aT zc
  set P := aT ρc
  set Pi := aT ρi
  set Lm := aT lam
  set Li := aT li
  have hP : P * Pi = 1 := by simp only [P, Pi]; rw [← RingHom.map_mul, hρ, RingHom.map_one]
  have hL : Lm * Li = 1 := by simp only [Lm, Li]; rw [← RingHom.map_mul, hl, RingHom.map_one]
  have he' : e ^ 2 = Z ^ 2 - Lm := by
    rw [he, RingHom.map_sub, RingHom.map_pow]
  set t := e - Z
  set ti := -(t + 2 * Z) * Li
  have hq : t ^ 2 + 2 * Z * t + Lm = 0 := by
    simp only [t]
    linear_combination he'
  have htti : t * ti = 1 := by
    simp only [ti]
    linear_combination (-Li) * hq + hL
  refine ⟨⟨P * ti, t * Pi, ?_, ?_⟩, ?_, rfl⟩
  · linear_combination (t * ti) * hP + htti
  · linear_combination (t * ti) * hP + htti
  · have e1 : aT (2 * zc * ρc * li) = 2 * Z * P * Li := by
      simp only [RingHom.map_mul, map_ofNat]; rfl
    have e0 : aT (ρc ^ 2 * li) = P ^ 2 * Li := by
      simp only [RingHom.map_mul, RingHom.map_pow]; rfl
    rw [e1, e0]
    change (P * ti) ^ 2 + 2 * Z * P * Li * (P * ti) + P ^ 2 * Li = 0
    linear_combination P ^ 2 * ti ^ 2 * Li * hq - P ^ 2 * Li * (1 + t * ti) * htti
      - 2 * Z * P ^ 2 * Li * ti * htti - P ^ 2 * ti ^ 2 * hL

/-! ## Gauss scalars -/

section Gauss
variable {L : Type} [Field L] (v : Valuation L NNReal)

local notation "Gs" => unitGaussCompletion v
local notation "cst" x => polynomialUnitGaussEmbedding v (C x)

theorem gauss_oneSub_inv_norm (δ : Gs) (hδ : ‖δ‖ < 1) :
    ‖(((Units.oneSub δ hδ)⁻¹ : Gsˣ) : Gs)‖ ≤ 1 := by
  set U := Units.oneSub δ hδ
  have hU : ((U⁻¹ : Gsˣ) : Gs) = 1 + δ * ((U⁻¹ : Gsˣ) : Gs) := by
    have h := U.mul_inv
    change (1 - δ) * ((U⁻¹ : Gsˣ) : Gs) = 1 at h
    linear_combination h
  by_contra hgt
  push_neg at hgt
  have h1 := unitGaussCompletion_norm_nonarchimedean v 1 (δ * ((U⁻¹ : Gsˣ) : Gs))
  rw [← hU, unitGaussCoordinateNorm_one] at h1
  have h2 : ‖δ * ((U⁻¹ : Gsˣ) : Gs)‖ < ‖((U⁻¹ : Gsˣ) : Gs)‖ := by
    calc ‖δ * ((U⁻¹ : Gsˣ) : Gs)‖ ≤ ‖δ‖ * ‖((U⁻¹ : Gsˣ) : Gs)‖ := norm_mul_le _ _
      _ < 1 * ‖((U⁻¹ : Gsˣ) : Gs)‖ := by
          apply mul_lt_mul_of_pos_right hδ (lt_trans zero_lt_one hgt)
      _ = _ := one_mul _
  rcases le_max_iff.mp h1 with h | h
  · exact absurd h (not_le.mpr hgt)
  · exact absurd h (not_le.mpr h2)

theorem gauss_scalar_mul_norm_lt (x : L) (y : Gs) (hx : v x < 1) (hy : ‖y‖ ≤ 1) :
    ‖(cst x) * y‖ < 1 := by
  rw [Katz.GaussChartSpecialization.unitGauss_norm_scalar]
  calc (v x : ℝ) * ‖y‖ ≤ (v x : ℝ) * 1 := mul_le_mul_of_nonneg_left hy (by positivity)
    _ < 1 := by rw [mul_one]; exact_mod_cast hx

theorem cst_mul_cst (x y : L) (u : Gs) : (cst x) * ((cst y) * u) = (cst (x * y)) * u := by
  rw [← mul_assoc, ← map_mul, ← C_mul]

/-- The Gauss scalars of the cusp datum: `λ = s(a_k − a) − s r Z` is a unit of the Gauss
completion with inverse `li`, and `2zρ li`, `ρ² li` have norm `< 1`. -/
theorem gaussCuspScalars (a ak z ρ s r : L) (hΔ : ak - a ≠ 0) (hsep : v r < v (ak - a))
    (h1 : v (2 * z * ρ) < v (s * (ak - a))) (h0 : v (ρ ^ 2) < v (s * (ak - a))) :
    ∃ li : Gs, ((cst (s * (ak - a))) - (cst (s * r)) * polynomialUnitGaussEmbedding v X) * li = 1 ∧
      ‖(cst (2 * z * ρ)) * li‖ < 1 ∧ ‖(cst (ρ ^ 2)) * li‖ < 1 := by
  have hs : s ≠ 0 := by
    rintro rfl
    simp at h1
  have hsΔ : s * (ak - a) ≠ 0 := mul_ne_zero hs hΔ
  have hvΔ : v (ak - a) ≠ 0 := (map_ne_zero v).mpr hΔ
  have hvsΔ : (0 : NNReal) < v (s * (ak - a)) := pos_iff_ne_zero.mpr ((map_ne_zero v).mpr hsΔ)
  set δ : Gs := (cst (r / (ak - a))) * polynomialUnitGaussEmbedding v X with hδdef
  have hδ : ‖δ‖ < 1 := by
    apply gauss_scalar_mul_norm_lt v
    · rw [map_div₀]
      exact (div_lt_one (pos_iff_ne_zero.mpr hvΔ)).mpr hsep
    · rw [unitGaussCoordinateNorm_X]
  set U := Units.oneSub δ hδ
  set ui : Gs := ((U⁻¹ : Gsˣ) : Gs)
  have hui : (1 - δ) * ui = 1 := U.mul_inv
  have huin : ‖ui‖ ≤ 1 := gauss_oneSub_inv_norm v δ hδ
  refine ⟨(cst ((s * (ak - a))⁻¹)) * ui, ?_, ?_, ?_⟩
  · have hlam : (cst (s * (ak - a))) - (cst (s * r)) * polynomialUnitGaussEmbedding v X =
        (cst (s * (ak - a))) * (1 - δ) := by
      have hsr : (cst (s * r)) = (cst (s * (ak - a))) * (cst (r / (ak - a))) := by
        rw [← map_mul, ← C_mul]
        congr 2
        field_simp
      rw [hδdef, hsr]
      ring
    rw [hlam]
    calc (cst (s * (ak - a))) * (1 - δ) * ((cst ((s * (ak - a))⁻¹)) * ui)
        = ((cst (s * (ak - a))) * (cst ((s * (ak - a))⁻¹))) * ((1 - δ) * ui) := by ring
      _ = 1 := by rw [hui, ← map_mul, ← C_mul, mul_inv_cancel₀ hsΔ, C_1, map_one, one_mul]
  · rw [cst_mul_cst]
    apply gauss_scalar_mul_norm_lt v _ _ _ huin
    rw [map_mul, map_inv₀]
    exact (mul_inv_lt_iff₀ hvsΔ).mpr (by simpa using h1)
  · rw [cst_mul_cst]
    apply gauss_scalar_mul_norm_lt v _ _ _ huin
    rw [map_mul, map_inv₀]
    exact (mul_inv_lt_iff₀ hvsΔ).mpr (by simpa using h0)

end Gauss

/-! ## Canonical chart models -/

section Chart
variable {L k : Type} [Field L] [Field k] {v : Valuation L NNReal} {c : k →+* L}
    {unit : ∀ x : k, x ≠ 0 → v (c x) = 1} {a : L} {r : Lˣ}
    {A D : Type} [CommRing A] [Algebra L[X] A] [CommRing D] [Algebra k[X] D]
    [Module.Free k[X] D] [Module.Finite k[X] D] [IsReduced D]
    (red : GaussSectionReduction v c unit) (model : ChartModelEquiv v c a r A D)

local notation "Bc" => boundedConstantPullback v c unit D
local notation "Tc" => finitePullback v a r A
local notation "Gs" => unitGaussCompletion v
local notation "gg" => (canonicalChartModel v c a r A D unit red model).generic
local notation "qq" => (canonicalChartModel v c a r A D unit red model).reduce
local notation "rs" => (canonicalChartModel v c a r A D unit red model).restrict
local notation "O" => v.valuationSubring
local notation "κ₀" => IsLocalRing.ResidueField v.valuationSubring
local notation "ιT" => chartConstant (v := v) (a := a) (r := r) (A := A)
local notation "ιB" => boundedConstant (v := v) (c := c) (unit := unit) (D := D)
local notation "cst" x => polynomialUnitGaussEmbedding v (C x)
local notation "aT" => algebraMap (unitGaussCompletion v) (finitePullback v a r A)

theorem restrict_base (p : L[X]) : rs (algebraMap L[X] A p) = aT (coordinate v a r p) := by
  letI : Algebra L[X] Gs := (coordinate v a r).toAlgebra
  change Algebra.TensorProduct.includeRight (algebraMap L[X] A p) = _
  rw [AlgHom.commutes]
  rfl

theorem coordinate_C' (x : L) : coordinate v a r (C x) = cst x := by
  simp [coordinate]

variable (ξ : A) (s : L) (hξ : ξ ^ 2 = algebraMap L[X] A (C s * X)) (ak z ρ : L)
  (hz : z ^ 2 = s * ak) (hΔ : ak - a ≠ 0) (hsep : v (r : L) < v (ak - a))
  (h1 : v (2 * z * ρ) < v (s * (ak - a))) (h0 : v (ρ ^ 2) < v (s * (ak - a))) (hρ : ρ ≠ 0)

include hξ hz hΔ hsep h1 h0 hρ in
/-- **The cusp datum**: `τ = ρ/(ξ − z)` is a unit of `T` with a monic quadratic equation
with Gauss-small coefficients. -/
theorem cuspDatum_exists :
    ∃ τ : Tcˣ, ∃ α₁ α₀ : Gs, ‖α₁‖ < 1 ∧ ‖α₀‖ < 1 ∧
      (τ : Tc) ^ 2 + aT α₁ * τ + aT α₀ = 0 ∧
      ((τ⁻¹ : Tcˣ) : Tc) = rs (algebraMap L[X] A (C ρ⁻¹) * (ξ - algebraMap L[X] A (C z))) := by
  obtain ⟨li, hl, h1', h0'⟩ := gaussCuspScalars v a ak z ρ s (r : L) hΔ hsep h1 h0
  have hcoord : coordinate v a r (C s * X) =
      (cst z) ^ 2 - ((cst (s * (ak - a))) - (cst (s * (r : L))) * polynomialUnitGaussEmbedding v X) := by
    have hX : coordinate v a r X = (cst a) + (cst (r : L)) * polynomialUnitGaussEmbedding v X := by
      simp [coordinate]
    have hzC : (cst z) ^ 2 = (cst s) * (cst ak) := by rw [← map_pow, ← C_pow, hz, C_mul, map_mul]
    rw [map_mul, coordinate_C', hX, hzC]
    simp only [C_mul, C_sub, map_mul, map_sub]
    ring
  have he : (rs ξ) ^ 2 = aT ((cst z) ^ 2 -
      ((cst (s * (ak - a))) - (cst (s * (r : L))) * polynomialUnitGaussEmbedding v X)) := by
    rw [← RingHom.map_pow, hξ, restrict_base, hcoord]
  have hρρ : (cst ρ) * (cst ρ⁻¹) = 1 := by
    rw [← map_mul, ← C_mul, mul_inv_cancel₀ hρ, C_1, map_one]
  obtain ⟨τ, hq, hτ⟩ := cuspAlgebra aT (rs ξ) (cst z) (cst ρ) (cst ρ⁻¹) _ li hρρ hl he
  refine ⟨τ, (2 * (cst z) * (cst ρ)) * li, (cst ρ) ^ 2 * li, ?_, ?_, hq, ?_⟩
  · have : (2 * (cst z) * (cst ρ)) * li = (cst (2 * z * ρ)) * li := by
      simp only [map_mul, C_mul, map_ofNat, C_ofNat]
    rw [this]; exact h1'
  · have : (cst ρ) ^ 2 * li = (cst (ρ ^ 2)) * li := by rw [C_pow, map_pow]
    rw [this]; exact h0'
  · rw [hτ, RingHom.map_mul, RingHom.map_sub, restrict_base, restrict_base, coordinate_C',
      coordinate_C']
    ring

variable {F : v.valuationSubring[X]} (φA : asAffineRing v.valuationSubring 3 F →+* A)
  (hφc : φA.comp ((algebraMap v.valuationSubring[X] (asAffineRing v.valuationSubring 3 F)).comp C) =
    (algebraMap L[X] A).comp (C.comp v.valuationSubring.subtype))
  (hφZ : φA (algebraMap v.valuationSubring[X] (asAffineRing v.valuationSubring 3 F) X) =
    algebraMap L[X] A (C ρ⁻¹) * (ξ - algebraMap L[X] A (C z)))

include hφc in
theorem restrict_generic_constants :
    ((rs).comp φA).comp ((algebraMap O[X] (asAffineRing O 3 F)).comp C) = ιT := by
  rw [RingHom.comp_assoc, hφc]
  apply RingHom.ext
  intro o
  change rs (algebraMap L[X] A (C (o : L))) = _
  rw [restrict_base, coordinate_C']
  rfl

include hφc hφZ in
theorem restrict_generic_base (τ : Tcˣ)
    (hτ : ((τ⁻¹ : Tcˣ) : Tc) = rs (algebraMap L[X] A (C ρ⁻¹) * (ξ - algebraMap L[X] A (C z)))) :
    ((rs).comp φA).comp (algebraMap O[X] (asAffineRing O 3 F)) =
      Polynomial.eval₂RingHom ιT ((τ⁻¹ : Tcˣ) : Tc) := by
  apply Polynomial.ringHom_ext
  · intro o
    rw [coe_eval₂RingHom, eval₂_C]
    exact RingHom.congr_fun (restrict_generic_constants red model φA hφc) o
  · simp only [RingHom.comp_apply, coe_eval₂RingHom, eval₂_X]
    rw [hφZ, hτ]

include hφc hφZ in
theorem restrict_generic_relation (τ : Tcˣ)
    (hτ : ((τ⁻¹ : Tcˣ) : Tc) = rs (algebraMap L[X] A (C ρ⁻¹) * (ξ - algebraMap L[X] A (C z)))) :
    (rs (φA (primeASGenerator 3 F))) ^ 3 - rs (φA (primeASGenerator 3 F)) =
      F.eval₂ ιT ((τ⁻¹ : Tcˣ) : Tc) := by
  have h := congrArg (fun x => rs (φA x)) (primeASGenerator_equation 3 F)
  simp only [RingHom.map_sub, RingHom.map_pow] at h
  rw [h]
  have := RingHom.congr_fun (restrict_generic_base red model ξ z ρ φA hφc hφZ τ hτ) F
  simpa using this

include hξ hz hΔ hsep h1 h0 hρ hφc hφZ in
/-- **The cusp chart data of a separated chart**, for a component whose affine coordinate on
`A` is `Z = (ξ − z)/ρ` (given by `φA`); its affine values are `restrict ∘ φA`. -/
theorem cuspData_of_generic (κ : κ₀ →+* D) (hκ : (qq).comp ιB = κ.comp (IsLocalRing.residue O)) :
    ∃ d : CuspData (canonicalChartRings red model κ hκ) F,
      asAffineLift ((canonicalChartRings red model κ hκ).g.comp (canonicalChartRings red model κ hκ).ι)
        ((d.τ⁻¹ : Tcˣ) : Tc) d.W d.relation = (rs).comp φA := by
  obtain ⟨τ, α₁, α₀, h₁, h₀, hq, hτ⟩ := cuspDatum_exists (red := red) (model := model) ξ s hξ ak z ρ
    hz hΔ hsep h1 h0 hρ
  have hc := canonicalChartRings_constants red model κ hκ
  have hrel := restrict_generic_relation red model ξ z ρ φA hφc hφZ τ hτ
  rw [← hc] at hrel
  refine ⟨CuspData.mk τ (rs (φA (primeASGenerator 3 F)))
    (reeBoundedScalar (c := c) (unit := unit) (D := D) ⟨α₁, h₁.le⟩)
    (reeBoundedScalar (c := c) (unit := unit) (D := D) ⟨α₀, h₀.le⟩)
    ?_ (reduce_boundedScalar_small red model _ h₁)
    (reduce_boundedScalar_small red model _ h₀) hrel, ?_⟩
  · change (τ : Tc) ^ 2 + gg (reeBoundedScalar _) * τ + gg (reeBoundedScalar _) = 0
    rw [generic_boundedScalar red model, generic_boundedScalar red model]
    exact hq
  · apply asAdjoinRoot_ringHom_ext
    · change (asAffineLift _ _ _ hrel).comp (algebraMap O[X] _) =
        ((rs).comp φA).comp (algebraMap O[X] (asAffineRing O 3 F))
      rw [asAffineLift_base, restrict_generic_base red model ξ z ρ φA hφc hφZ τ hτ, hc]
    · change asAffineLift _ _ _ hrel (primeASGenerator 3 F) = rs (φA (primeASGenerator 3 F))
      rw [asAffineLift_generator]

end Chart

end Katz.ComponentModel

namespace Katz.ComponentModel
open Polynomial Ladic CategoryTheory CategoryTheory.Limits AlgebraicGeometry
  Katz.GaussChartSpecialization Ree.ChartImage

section Pair
variable {L k : Type} [Field L] [Field k] {v : Valuation L NNReal} {c : k →+* L}
    {unit : ∀ x : k, x ≠ 0 → v (c x) = 1} {a : L} {r : Lˣ}
    {A D : Type} [CommRing A] [Algebra L[X] A] [CommRing D] [Algebra k[X] D]
    [Module.Free k[X] D] [Module.Finite k[X] D] [IsReduced D]
    (red : GaussSectionReduction v c unit) (model : ChartModelEquiv v c a r A D)

/-- **The chart map of a separated pair `j ≠ k`.** For a component whose generic map on the
chart algebra `A` is `φA` with `Z ↦ (ξ − z)/ρ`, on a chart with `v r < v (a_k − a)` and
`v(2zρ), v(ρ²) < v(s(a_k − a))`, there is `Spec B ⟶ 𝒞` that is the generic map on `Spec T`
and whose reduction is the cusp of the closed fibre. -/
theorem cuspChart_exists (ξ : A) (s : L) (hξ : ξ ^ 2 = algebraMap L[X] A (C s * X)) (ak z ρ : L)
    (hz : z ^ 2 = s * ak) (hΔ : ak - a ≠ 0) (hsep : v (r : L) < v (ak - a))
    (h1 : v (2 * z * ρ) < v (s * (ak - a))) (h0 : v (ρ ^ 2) < v (s * (ak - a))) (hρ : ρ ≠ 0)
    {m : ℕ} {F : v.valuationSubring[X]} (hF : F.natDegree ≤ 3 * m) (hF' : F.natDegree < 3 * m)
    (φA : asAffineRing v.valuationSubring 3 F →+* A)
    (hφc : φA.comp ((algebraMap v.valuationSubring[X] (asAffineRing v.valuationSubring 3 F)).comp C) =
      (algebraMap L[X] A).comp (C.comp v.valuationSubring.subtype))
    (hφZ : φA (algebraMap v.valuationSubring[X] (asAffineRing v.valuationSubring 3 F) X) =
      algebraMap L[X] A (C ρ⁻¹) * (ξ - algebraMap L[X] A (C z)))
    (κ : IsLocalRing.ResidueField v.valuationSubring →+* D)
    (hκ : (canonicalChartModel v c a r A D unit red model).reduce.comp
      (boundedConstant (c := c) (unit := unit) (D := D)) =
        κ.comp (IsLocalRing.residue v.valuationSubring)) :
    ∃ chart : Spec (CommRingCat.of (boundedConstantPullback v c unit D)) ⟶
        asModel v.valuationSubring 3 m F hF,
      Spec.map (CommRingCat.ofHom (canonicalChartModel v c a r A D unit red model).generic) ≫ chart =
        Spec.map (CommRingCat.ofHom
          ((canonicalChartModel v c a r A D unit red model).restrict.comp φA)) ≫
          asAffineChart v.valuationSubring 3 m F hF ∧
      Spec.map (CommRingCat.ofHom (canonicalChartModel v c a r A D unit red model).reduce) ≫ chart =
        (Spec.map (CommRingCat.ofHom κ) ≫ asCuspFibre m F hF hF') ≫
          closedFibreInclusion (asStructure v.valuationSubring 3 m F hF) := by
  obtain ⟨d, hd⟩ := cuspData_of_generic red model ξ s hξ ak z ρ hz hΔ hsep h1 h0 hρ φA hφc hφZ κ hκ
  refine ⟨reeCuspChart hF d, ?_, reeCuspChart_reduce hF hF' d⟩
  rw [← hd]
  exact reeCuspChart_generic hF d

end Pair

end Katz.ComponentModel

#print axioms Katz.ComponentModel.cuspChart_exists
