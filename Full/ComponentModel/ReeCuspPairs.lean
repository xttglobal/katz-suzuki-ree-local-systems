/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.ComponentModel.ReeChartCusp
import Full.ComponentModel.ReeCriticalGeneric

/-! # Ree chart maps for the separated pairs `j ≠ k`

The chart algebra is `A = OriginalLocalFourierProductAlgebra n s` with Kummer coordinate
`ξ = reeKummerXi` (`ξ² = s X`). A component is given on `Q = QuadraticLocalCurveAlgebra n s`
(`L[ξ][Y]/(Y³ − Y − f)`) by `φQ : O[Z][W]/(W³ − W − F) → Q` with `Z ↦ P(ξ)` for
`P = ρ⁻¹ (ξ − z)` (critical sheet `d`: `sheetAffineMap d`; origin: `originAffineMap`,
`z = 0`, `ρ = σ`), and transported to `A` by `e⁻¹`, `e = originalLocalFourierProductCurveEquiv`.

* `reeTransfer_constants`, `reeTransfer_Z`: the hypotheses `hφc`, `hφZ` of
  `cuspChart_exists` for `φA = e⁻¹ ∘ φQ`.
* `reeCuspPair_exists`: the chart map `Spec B ⟶ 𝒞` of a separated pair, with
  `generic` (`Spec g ≫ chart = Spec (restrict ∘ e⁻¹ ∘ φQ) ≫ asAffineChart`) and `reduce` (the
  cusp of the closed fibre).
* `sheetCuspPair_exists` (a sheet `d` with `z² = s a_k` on a chart of centre `a ≠ a_k`; the
  critical sheets are `criticalCuspPair_exists`) and
  `originCuspPair_exists` (origin component on a critical chart), with the valuation
  hypotheses reduced to the chart separation and the sizes of `ρ`.
-/
noncomputable section
namespace Katz.ComponentModel
open Polynomial Ladic CategoryTheory CategoryTheory.Limits AlgebraicGeometry
  Katz.GaussChartSpecialization Ree.ChartImage Ree Ree.ComponentModel
open scoped TensorProduct
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

/-! ## The curve equivalence on coordinates -/

section Curve
variable {K : Type} [Field K] [CharP K 3] (n : ℕ) (s : K) (hs : s ≠ 0)

local instance reeQuotientAlgebra :
    Algebra (LocalQuotientCurveAlgebra n s) (QuadraticLocalCurveAlgebra n s) :=
  quadraticCurveQuotientAlgebra n s

/-- The Kummer coordinate `ξ` of the chart algebra. -/
def reeKummerXi : OriginalLocalFourierProductAlgebra n s :=
  (Algebra.TensorProduct.includeRight : OriginalLocalFourierQuadraticAlgebra s →ₐ[K[X]]
    OriginalLocalFourierProductAlgebra n s) (quadraticKummerGenerator (C s * X))

theorem reeKummerXi_sq :
    reeKummerXi n s ^ 2 = algebraMap K[X] (OriginalLocalFourierProductAlgebra n s) (C s * X) := by
  rw [reeKummerXi, ← map_pow, quadraticKummerGenerator_equation, AlgHom.commutes]

/-- `e⁻¹` as a ring map `Q → A`. -/
def reeCurveInverse : QuadraticLocalCurveAlgebra n s →+* OriginalLocalFourierProductAlgebra n s :=
  (originalLocalFourierProductCurveEquiv n s hs).symm.toRingEquiv.toRingHom

theorem reeCurveInverse_X :
    reeCurveInverse n s hs (algebraMap K[X] (QuadraticLocalCurveAlgebra n s) X) = reeKummerXi n s := by
  change (originalLocalFourierProductCurveEquiv n s hs).symm _ = _
  rw [AlgEquiv.symm_apply_eq]
  exact (originalLocalFourierProductCurveEquiv_root n s hs).symm

theorem reeCurveInverse_C (x : K) :
    reeCurveInverse n s hs (algebraMap K[X] (QuadraticLocalCurveAlgebra n s) (C x)) =
      algebraMap K[X] (OriginalLocalFourierProductAlgebra n s) (C x) := by
  change (originalLocalFourierProductCurveEquiv n s hs).symm _ = _
  have h := (originalLocalFourierProductCurveEquiv n s hs).symm.commutes
    (algebraMap K[X] (LocalQuotientCurveAlgebra n s) (C x))
  refine Eq.trans ?_ (h.trans ?_)
  · congr 1
    have e : algebraMap K[X] (LocalQuotientCurveAlgebra n s) (C x) =
        algebraMap K (LocalQuotientCurveAlgebra n s) x := by
      rw [IsScalarTower.algebraMap_apply K K[X] (LocalQuotientCurveAlgebra n s), Polynomial.algebraMap_eq]
    rw [e]
    change _ = quadraticCurveQuotientHom n s (algebraMap K _ x)
    rw [AlgHom.commutes, IsScalarTower.algebraMap_apply K K[X] (QuadraticLocalCurveAlgebra n s),
      Polynomial.algebraMap_eq]
  · rfl

end Curve

/-! ## Transfer of a component's generic map to the chart algebra -/

section Transfer
variable {L : Type} [Field L] [CharP L 3] {v : Valuation L NNReal} (n : ℕ) (s : L) (hs : s ≠ 0)
  {F : v.valuationSubring[X]} (z ρ : L)
  (φQ : asAffineRing v.valuationSubring 3 F →+* QuadraticLocalCurveAlgebra n s)
  (hbase : φQ.comp (algebraMap v.valuationSubring[X] (asAffineRing v.valuationSubring 3 F)) =
    (algebraMap L[X] (QuadraticLocalCurveAlgebra n s)).comp
      ((Polynomial.compRingHom (C ρ⁻¹ * (X - C z))).comp
        (Polynomial.mapRingHom v.valuationSubring.subtype)))

include hbase in
theorem reeTransfer_constants :
    ((reeCurveInverse n s hs).comp φQ).comp
        ((algebraMap v.valuationSubring[X] (asAffineRing v.valuationSubring 3 F)).comp C) =
      (algebraMap L[X] (OriginalLocalFourierProductAlgebra n s)).comp
        (C.comp v.valuationSubring.subtype) := by
  apply RingHom.ext
  intro o
  have e := RingHom.congr_fun hbase (C o)
  simp only [RingHom.comp_apply] at e ⊢
  rw [e]
  simp only [coe_mapRingHom, Polynomial.map_C, coe_compRingHom, C_comp]
  exact reeCurveInverse_C n s hs _

include hbase in
theorem reeTransfer_Z :
    ((reeCurveInverse n s hs).comp φQ)
        (algebraMap v.valuationSubring[X] (asAffineRing v.valuationSubring 3 F) X) =
      algebraMap L[X] (OriginalLocalFourierProductAlgebra n s) (C ρ⁻¹) *
        (reeKummerXi n s - algebraMap L[X] (OriginalLocalFourierProductAlgebra n s) (C z)) := by
  have e := RingHom.congr_fun hbase X
  simp only [RingHom.comp_apply] at e ⊢
  rw [e]
  simp only [coe_mapRingHom, Polynomial.map_X, coe_compRingHom, X_comp, map_mul, map_sub]
  rw [reeCurveInverse_C, reeCurveInverse_C, reeCurveInverse_X]

end Transfer

/-! ## The separated pair -/

section Pair
variable {L k : Type} [Field L] [CharP L 3] [Field k] {v : Valuation L NNReal} {c : k →+* L}
    {unit : ∀ x : k, x ≠ 0 → v (c x) = 1} {a : L} {r : Lˣ} {n : ℕ} {s : L}
    {D : Type} [CommRing D] [Algebra k[X] D]
    [Module.Free k[X] D] [Module.Finite k[X] D] [IsReduced D]
    (red : GaussSectionReduction v c unit)
    (model : ChartModelEquiv v c a r (OriginalLocalFourierProductAlgebra n s) D)

/-- **The chart map of a separated pair** for a component given on `Q` by `φQ`
(`Z ↦ ρ⁻¹ (ξ − z)`), with branch point `a_k` (`z² = s a_k`). -/
theorem reeCuspPair_exists (hs : s ≠ 0) (ak z ρ : L) (hz : z ^ 2 = s * ak) (hΔ : ak - a ≠ 0)
    (hsep : v (r : L) < v (ak - a)) (h1 : v (2 * z * ρ) < v (s * (ak - a)))
    (h0 : v (ρ ^ 2) < v (s * (ak - a))) (hρ : ρ ≠ 0)
    {m : ℕ} {F : v.valuationSubring[X]} (hF : F.natDegree ≤ 3 * m) (hF' : F.natDegree < 3 * m)
    (φQ : asAffineRing v.valuationSubring 3 F →+* QuadraticLocalCurveAlgebra n s)
    (hbase : φQ.comp (algebraMap v.valuationSubring[X] (asAffineRing v.valuationSubring 3 F)) =
      (algebraMap L[X] (QuadraticLocalCurveAlgebra n s)).comp
        ((Polynomial.compRingHom (C ρ⁻¹ * (X - C z))).comp
          (Polynomial.mapRingHom v.valuationSubring.subtype)))
    (κ : IsLocalRing.ResidueField v.valuationSubring →+* D)
    (hκ : (canonicalChartModel v c a r (OriginalLocalFourierProductAlgebra n s) D unit red model).reduce.comp
      (boundedConstant (c := c) (unit := unit) (D := D)) =
        κ.comp (IsLocalRing.residue v.valuationSubring)) :
    ∃ chart : Spec (CommRingCat.of (boundedConstantPullback v c unit D)) ⟶
        asModel v.valuationSubring 3 m F hF,
      Spec.map (CommRingCat.ofHom
          (canonicalChartModel v c a r (OriginalLocalFourierProductAlgebra n s) D unit red model).generic) ≫
          chart =
        Spec.map (CommRingCat.ofHom
          ((canonicalChartModel v c a r (OriginalLocalFourierProductAlgebra n s) D unit red model).restrict.comp
            ((reeCurveInverse n s hs).comp φQ))) ≫
          asAffineChart v.valuationSubring 3 m F hF ∧
      Spec.map (CommRingCat.ofHom
          (canonicalChartModel v c a r (OriginalLocalFourierProductAlgebra n s) D unit red model).reduce) ≫
          chart =
        (Spec.map (CommRingCat.ofHom κ) ≫ asCuspFibre m F hF hF') ≫
          closedFibreInclusion (asStructure v.valuationSubring 3 m F hF) :=
  cuspChart_exists red model (reeKummerXi n s) s (reeKummerXi_sq n s) ak z ρ hz hΔ hsep h1 h0 hρ
    hF hF' _ (reeTransfer_constants n s hs z ρ φQ hbase) (reeTransfer_Z n s hs z ρ φQ hbase) κ hκ

end Pair

/-! ## Valuation hypotheses of the Ree pairs -/

section Valuations
variable {L : Type} [Field L] {v : Valuation L NNReal}

theorem valuation_two_le_one : v (2 : L) ≤ 1 := by
  rw [← one_add_one_eq_two]
  exact le_trans (v.map_add _ _) (by rw [map_one, max_self])

/-- Critical sheet `ρ = −z b / c` (`z² = s c`, `v c = 1`, `v b ≤ 1`) on a chart whose centre
is at distance `Δ` from `c` with `v b < v Δ`: the two coefficient inequalities. -/
theorem sheetPair_valuations (s c b z Δ : L) (hs : 1 < v s) (hc : v c = 1) (hz : z ^ 2 = s * c)
    (hb : v b ≤ 1) (hbΔ : v b < v Δ) :
    v (2 * z * criticalSheetRadius c b z) < v (s * Δ) ∧
      v (criticalSheetRadius c b z ^ 2) < v (s * Δ) := by
  have hzz : v z ^ 2 = v s := by rw [← map_pow, hz, map_mul, hc, mul_one]
  have hs0 : (0 : NNReal) < v s := lt_trans zero_lt_one hs
  have hρ : v (criticalSheetRadius c b z) = v z * v b := by
    rw [criticalSheetRadius, Valuation.map_neg, map_div₀, map_mul, hc, div_one]
  constructor
  · rw [map_mul, map_mul, hρ, map_mul]
    calc v 2 * v z * (v z * v b) = v 2 * (v z ^ 2 * v b) := by ring
      _ ≤ 1 * (v z ^ 2 * v b) := mul_le_mul_of_nonneg_right valuation_two_le_one (by positivity)
      _ = v s * v b := by rw [one_mul, hzz]
      _ < v s * v Δ := mul_lt_mul_of_pos_left hbΔ hs0
  · rw [map_pow, hρ, mul_pow, hzz, map_mul]
    have hb' : v b ^ 2 ≤ v b := by
      calc v b ^ 2 = v b * v b := by ring
        _ ≤ v b * 1 := mul_le_mul_of_nonneg_left hb (by positivity)
        _ = v b := mul_one _
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hb' (by positivity))
      (mul_lt_mul_of_pos_left hbΔ hs0)

/-- The origin component (`z = 0`, `v ρ ≤ 1`) on a chart at distance `Δ`, `v Δ = 1`, from
the origin, `v s > 1`: the two coefficient inequalities. -/
theorem originPair_valuations (s ρ Δ : L) (hs : 1 < v s) (hρ : v ρ ≤ 1) (hΔ : v Δ = 1) :
    v (2 * 0 * ρ) < v (s * Δ) ∧ v (ρ ^ 2) < v (s * Δ) := by
  have e : v (s * Δ) = v s := by rw [map_mul, hΔ, mul_one]
  rw [e]
  have hs0 : (0 : NNReal) < v s := lt_trans zero_lt_one hs
  refine ⟨by rw [mul_zero, zero_mul, map_zero]; exact hs0, ?_⟩
  rw [map_pow]
  calc v ρ ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ zero_le hρ 2
    _ = 1 := one_pow 2
    _ < v s := hs

end Valuations

/-! ## The Ree components -/

section Components
variable {L k : Type} [Field L] [CharP L 3] [Field k] {v : Valuation L NNReal} {c : k →+* L}
    {unit : ∀ x : k, x ≠ 0 → v (c x) = 1} {a : L} {r : Lˣ} {n : ℕ} {s : L}
    {D : Type} [CommRing D] [Algebra k[X] D]
    [Module.Free k[X] D] [Module.Finite k[X] D] [IsReduced D]
    (red : GaussSectionReduction v c unit)
    (model : ChartModelEquiv v c a r (OriginalLocalFourierProductAlgebra n s) D)
    (κ : IsLocalRing.ResidueField v.valuationSubring →+* D)
    (hκ : (canonicalChartModel v c a r (OriginalLocalFourierProductAlgebra n s) D unit red model).reduce.comp
      (boundedConstant (c := c) (unit := unit) (D := D)) =
        κ.comp (IsLocalRing.residue v.valuationSubring))

local notation "Aq" => OriginalLocalFourierProductAlgebra n s
local notation "mdl" => canonicalChartModel v c a r (OriginalLocalFourierProductAlgebra n s) D unit red model
local notation "O" => v.valuationSubring
local notation "M" => Ree.InfinityChart.scaleExponent n

theorem phase_degree_lt {F : O[X]} (hF : F.natDegree ≤ 2 * Ree.D n) : F.natDegree < 3 * M := by
  have e := Ree.InfinityChart.scaleExponent_identity n
  omega

include hκ in
/-- **Sheet pair**: a translated sheet `d` (`ξ = z + ρ Z`, `z² = s a_k`, `deg F < 3M`) on a
chart of centre `a ≠ a_k` and scale `r`, under the separation and size hypotheses. -/
theorem sheetCuspPair_exists (hs : s ≠ 0) (d : SheetData v n s) (ak : L) (hz : d.z ^ 2 = s * ak)
    (hΔ : ak - a ≠ 0) (hsep : v (r : L) < v (ak - a)) (h1 : v (2 * d.z * d.ρ) < v (s * (ak - a)))
    (h0 : v (d.ρ ^ 2) < v (s * (ak - a))) (hF' : d.F.natDegree < 3 * M) :
    ∃ chart : Spec (CommRingCat.of (boundedConstantPullback v c unit D)) ⟶ asModel O 3 M d.F d.hdeg,
      Spec.map (CommRingCat.ofHom (mdl).generic) ≫ chart =
        Spec.map (CommRingCat.ofHom
          ((mdl).restrict.comp ((reeCurveInverse n s hs).comp (sheetAffineMap d)))) ≫
          asAffineChart O 3 M d.F d.hdeg ∧
      Spec.map (CommRingCat.ofHom (mdl).reduce) ≫ chart =
        (Spec.map (CommRingCat.ofHom κ) ≫ asCuspFibre M d.F d.hdeg hF') ≫
          closedFibreInclusion (asStructure O 3 M d.F d.hdeg) :=
  reeCuspPair_exists red model hs ak d.z d.ρ hz hΔ hsep h1 h0 d.hρ d.hdeg hF' (sheetAffineMap d)
    (sheetAffineMap_base d) κ hκ

include hκ in
/-- **Critical sheet pair**: the critical sheet of centre `c₀` and scale `b`
(`criticalSheetData`) on a chart of centre `a ≠ c₀` and scale `r` with
`v r < v (c₀ − a)` and `v b < v (c₀ − a)`. -/
theorem criticalCuspPair_exists [Infinite L] (hn : 1 ≤ n) (c₀ b z y : L) (hs : 1 < v s) (hc : v c₀ = 1)
    (hb : v b ^ 2 = 1 / v s ^ (3 * Ree.h n + 2))
    (hcrit : (Ree.descentPhase n s).derivative.eval c₀ = 0)
    (hquad : s ^ (3 * Ree.h n + 2) * c₀ ^ (Ree.m n - 2) * b ^ 2 = -1) (hε : v (b / c₀) ≤ 1)
    (hz : z ^ 2 = s * c₀) (hy : y ^ 3 - y = (Ree.descentPhase n s).eval c₀)
    (hΔ : c₀ - a ≠ 0) (hsep : v (r : L) < v (c₀ - a)) (hbΔ : v b < v (c₀ - a)) :
    ∃ (hs0 : s ≠ 0) (hF' : (criticalSheetData hn c₀ b z y hs hc hb hcrit hquad hε hz hy).F.natDegree < 3 * M),
    ∃ chart : Spec (CommRingCat.of (boundedConstantPullback v c unit D)) ⟶
        asModel O 3 M (criticalSheetData hn c₀ b z y hs hc hb hcrit hquad hε hz hy).F
          (criticalSheetData hn c₀ b z y hs hc hb hcrit hquad hε hz hy).hdeg,
      Spec.map (CommRingCat.ofHom (mdl).generic) ≫ chart =
        Spec.map (CommRingCat.ofHom
          ((mdl).restrict.comp ((reeCurveInverse n s hs0).comp
            (sheetAffineMap (criticalSheetData hn c₀ b z y hs hc hb hcrit hquad hε hz hy))))) ≫
          asAffineChart O 3 M _ (criticalSheetData hn c₀ b z y hs hc hb hcrit hquad hε hz hy).hdeg ∧
      Spec.map (CommRingCat.ofHom (mdl).reduce) ≫ chart =
        (Spec.map (CommRingCat.ofHom κ) ≫ asCuspFibre M _
            (criticalSheetData hn c₀ b z y hs hc hb hcrit hquad hε hz hy).hdeg hF') ≫
          closedFibreInclusion (asStructure O 3 M _
            (criticalSheetData hn c₀ b z y hs hc hb hcrit hquad hε hz hy).hdeg) := by
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs
  have hb1 : v b ≤ 1 := by
    have h2 : v b ^ 2 ≤ 1 := by
      rw [hb]
      apply div_le_one_of_le₀ _ (by positivity)
      exact one_le_pow₀ hs.le
    by_contra hgt
    push Not at hgt
    have : 1 < v b ^ 2 := one_lt_pow₀ hgt two_ne_zero
    exact absurd h2 (not_le.mpr this)
  obtain ⟨h1, h0⟩ := sheetPair_valuations s c₀ b z (c₀ - a) hs hc hz hb1 hbΔ
  have hF' := phase_degree_lt (n := n)
    (criticalModelPhaseO_natDegree_le v hn s c₀ b hs hc hb hcrit hquad hε)
  exact ⟨hs0, hF', sheetCuspPair_exists red model κ hκ hs0 _ c₀ hz hΔ hsep h1 h0 hF'⟩

include hκ in
/-- **Origin pair**: the origin component (`Z = ξ/σ`, `σ = zeroQuadraticChartXScale`) on a
chart of centre `a`, `v a = 1`, scale `r`, `v r < 1`. -/
theorem originCuspPair_exists (hs : s ≠ 0) (hvs : 1 < v s) (ha : v a = 1) (hsep : v (r : L) < 1) :
    ∃ chart : Spec (CommRingCat.of (boundedConstantPullback v c unit D)) ⟶
        asModel O 3 M (originModelPhaseO v n s hs hvs) (originModelPhase_natDegree_le_three v n s hs hvs),
      Spec.map (CommRingCat.ofHom (mdl).generic) ≫ chart =
        Spec.map (CommRingCat.ofHom
          ((mdl).restrict.comp ((reeCurveInverse n s hs).comp (originAffineMap v n s hs hvs)))) ≫
          asAffineChart O 3 M _ (originModelPhase_natDegree_le_three v n s hs hvs) ∧
      Spec.map (CommRingCat.ofHom (mdl).reduce) ≫ chart =
        (Spec.map (CommRingCat.ofHom κ) ≫ asCuspFibre M _
            (originModelPhase_natDegree_le_three v n s hs hvs)
            (phase_degree_lt (originModelPhaseO_natDegree_le v n s hs hvs))) ≫
          closedFibreInclusion (asStructure O 3 M _ (originModelPhase_natDegree_le_three v n s hs hvs)) := by
  set σ := zeroQuadraticChartXScale n s
  have hσ0 : σ ≠ 0 := originScale_ne_zero n s hs
  have hσ : v σ ≤ 1 := by
    change v (s ^ ((Ree.a n - 1) / 2))⁻¹ ≤ 1
    rw [map_inv₀, map_pow]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hvs.le)
  have hΔv : v (0 - a) = 1 := by rw [zero_sub, Valuation.map_neg, ha]
  have hΔ : (0 : L) - a ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hΔv
    exact zero_ne_one hΔv
  obtain ⟨h1, h0⟩ := originPair_valuations s σ (0 - a) hvs hσ hΔv
  have hbase : (originAffineMap v n s hs hvs).comp
      (algebraMap O[X] (asAffineRing O 3 (originModelPhaseO v n s hs hvs))) =
      (algebraMap L[X] (QuadraticLocalCurveAlgebra n s)).comp
        ((Polynomial.compRingHom (C σ⁻¹ * (X - C 0))).comp
          (Polynomial.mapRingHom v.valuationSubring.subtype)) := by
    rw [originAffineMap_base, C_0, sub_zero]
    rfl
  exact reeCuspPair_exists red model hs 0 0 σ (by ring) hΔ (by rw [hΔv]; exact hsep) h1 h0 hσ0
    _ _ (originAffineMap v n s hs hvs) hbase κ hκ

end Components

end Katz.ComponentModel

#print axioms Katz.ComponentModel.reeCuspPair_exists
#print axioms Katz.ComponentModel.sheetCuspPair_exists
#print axioms Katz.ComponentModel.criticalCuspPair_exists
#print axioms Katz.ComponentModel.originCuspPair_exists
