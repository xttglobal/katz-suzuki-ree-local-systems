/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.ComponentModel.ReeSheetSplitInputs
import Full.ComponentModel.ReeSheetSplitGauss
import Full.ComponentModel.ReeCuspPairsGeneric

/-! # The split chart of a critical sheet from its inputs

From `I : SheetSplitInputs red model d β` (and residue constants `κ`, `hκ`):

* `inputsChart I : Spec B ⟶ asModel O 3 M d.F d.hdeg`, the split chart (`sheetSplitChart` with
  `ξ`, `Y ⊗ 1`, `φA = e⁻¹ ∘ sheetAffineMap d`, `Zp = −X w`, `τm = ε w`, `θ' = y + gauge`);
* `inputsChart_generic`: `Spec g ≫ chart = Spec restrict ≫ originalGeometryFibreOpen ≫ sheetGeneric`;
* `inputsChart_reduce_self`: on `splitProj β` the reduction is the affine chart through
  `(inputsData I).posData.residue` (`posData` an `AffineData` of `canonicalChartRings`), with
  `splitProj β ∘ q ∘ chartRing`: `Z ↦ X`, `W ↦ gen` (`inputs_reduce_Z`, `inputs_reduce_W`);
* `inputsChart_reduce_other`: on `splitProj (!β)` it is the cusp.
-/
noncomputable section
namespace Katz.ComponentModel
open Polynomial Ladic CategoryTheory AlgebraicGeometry Katz.GaussChartSpecialization
  Ree Ree.LaurentTower Ree.ComponentModel Ree.ChartImage
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000

section Residue
variable (n : ℕ) (k : Type) [Field k] (p : (FiniteConstants n)ˣ × FiniteConstants n)

/-- The projection of `D_{some p} = B × B` onto factor `β`. -/
def splitProj : Bool → (ReeChartResidue n k (some p) →+* PrimeASAlgebra 3 (X ^ 2 : k[X]))
  | false => RingHom.fst _ _
  | true => RingHom.snd _ _

theorem splitUnit_idem (β : Bool) : IsIdempotentElem (splitUnit n k p β) := by
  cases β
  · exact (Prod.ext (mul_one 1) (mul_zero 0) : ((1, 0) : CriticalResidue k) * (1, 0) = (1, 0))
  · exact (Prod.ext (mul_zero 0) (mul_one 1) : ((0, 1) : CriticalResidue k) * (0, 1) = (0, 1))

theorem splitProj_unit (β : Bool) : splitProj n k p β (splitUnit n k p β) = 1 := by
  cases β <;> rfl

theorem splitProj_neg_unit (β : Bool) : splitProj n k p (!β) (1 - splitUnit n k p β) = 1 := by
  cases β
  · change (1 : CriticalResidue k).2 - (0 : PrimeASAlgebra 3 (X ^ 2 : k[X])) = 1
    rw [sub_zero]; rfl
  · change (1 : CriticalResidue k).1 - (0 : PrimeASAlgebra 3 (X ^ 2 : k[X])) = 1
    rw [sub_zero]; rfl

theorem splitProj_gen (β : Bool) :
    splitProj n k p β (splitGen n k p β) = primeASGenerator 3 (X ^ 2 : k[X]) := by
  cases β <;> rfl

theorem splitProj_algebraMap [CharP k 3] (β : Bool) (x : k[X]) :
    splitProj n k p β (algebraMap k[X] (ReeChartResidue n k (some p)) x) =
      algebraMap k[X] (PrimeASAlgebra 3 (X ^ 2 : k[X])) x := by
  cases β <;> rfl

end Residue

section Curve
variable {K : Type} [Field K] [CharP K 3] (n : ℕ) (s : K) (hs : s ≠ 0)

theorem reeCurveInverse_Y :
    reeCurveInverse n s hs (primeASGenerator 3 (quadraticLocalCubicPhase n s)) =
      localQuotientCurveY n s ⊗ₜ[K[X]] (1 : OriginalLocalFourierQuadraticAlgebra s) := by
  letI := quadraticCurveQuotientAlgebra n s
  change (originalLocalFourierProductCurveEquiv n s hs).symm _ = _
  rw [AlgEquiv.symm_apply_eq]
  have h := (originalLocalFourierProductCurveEquiv n s hs).commutes (localQuotientCurveY n s)
  refine (h.trans ?_).symm
  change quadraticCurveQuotientHom n s (localQuotientCurveY n s) = _
  unfold quadraticCurveQuotientHom localQuotientCurveY
  exact AdjoinRoot.liftAlgHom_root _ _ _ _

end Curve

variable {L k : Type} [Field L] [CharP L 3] [Infinite L] [Field k] [CharP k 3]
  {v : Valuation L NNReal} {c : k →+* L} {unit : ∀ x : k, x ≠ 0 → v (c x) = 1} {a : L} {r : Lˣ}
  {n : ℕ} {s : L} {p : (FiniteConstants n)ˣ × FiniteConstants n}
  (red : GaussSectionReduction v c unit)
  (model : ChartModelEquiv v c a r (OriginalLocalFourierProductAlgebra n s) (ReeChartResidue n k (some p)))
  (κ : IsLocalRing.ResidueField v.valuationSubring →+* ReeChartResidue n k (some p))
  (hκ : (canonicalChartModel v c a r (OriginalLocalFourierProductAlgebra n s)
      (ReeChartResidue n k (some p)) unit red model).reduce.comp
      (boundedConstant (c := c) (unit := unit) (D := ReeChartResidue n k (some p))) =
      κ.comp (IsLocalRing.residue v.valuationSubring))
  (hs : s ≠ 0) {d : SheetData v n s} {β : Bool} (I : SheetSplitInputs red model d β)

set_option hygiene false in
local notation "Gs" => unitGaussCompletion v
set_option hygiene false in
local notation "φ" => polynomialUnitGaussEmbedding v
set_option hygiene false in
local notation "σ" => algebraMap (unitGaussCompletion v) (PrimeASAlgebra 3 (polynomialUnitGaussEmbedding v (X ^ 2)))
set_option hygiene false in
local notation "gH" => primeASGenerator 3 (polynomialUnitGaussEmbedding v (X ^ 2))
set_option hygiene false in
local notation "O" => v.valuationSubring
set_option hygiene false in
local notation "M" => Ree.InfinityChart.scaleExponent n
set_option hygiene false in
local notation "mdl" => canonicalChartModel v c a r (OriginalLocalFourierProductAlgebra n s)
  (ReeChartResidue n k (some p)) unit red model
set_option hygiene false in
local notation "RR" => canonicalChartRings red model κ hκ

/-- `φA = e⁻¹ ∘ sheetAffineMap d`. -/
abbrev inputsPhi : asAffineRing O 3 d.F →+* OriginalLocalFourierProductAlgebra n s :=
  (reeCurveInverse n s hs).comp (sheetAffineMap d)

theorem inputsPhi_C :
    (inputsPhi hs).comp ((algebraMap O[X] (asAffineRing O 3 d.F)).comp C) =
      (algebraMap L[X] (OriginalLocalFourierProductAlgebra n s)).comp (C.comp v.valuationSubring.subtype) :=
  reeTransfer_constants n s hs d.z d.ρ (sheetAffineMap d) (sheetAffineMap_base d)

theorem inputsPhi_Z :
    inputsPhi hs (algebraMap O[X] (asAffineRing O 3 d.F) X) =
      algebraMap L[X] (OriginalLocalFourierProductAlgebra n s) (C d.ρ⁻¹) *
        (reeKummerXi n s - algebraMap L[X] (OriginalLocalFourierProductAlgebra n s) (C d.z)) :=
  reeTransfer_Z n s hs d.z d.ρ (sheetAffineMap d) (sheetAffineMap_base d)

theorem inputsPhi_W :
    inputsPhi hs (primeASGenerator 3 d.F) =
      localQuotientCurveY n s ⊗ₜ[L[X]] (1 : OriginalLocalFourierQuadraticAlgebra s) -
        algebraMap L[X] (OriginalLocalFourierProductAlgebra n s) (C d.y) := by
  have h : sheetAffineMap d (primeASGenerator 3 d.F) =
      primeASGenerator 3 (quadraticLocalCubicPhase n s) -
        algebraMap L[X] (QuadraticLocalCurveAlgebra n s) (C d.y) := by
    unfold sheetAffineMap
    exact AdjoinRoot.lift_root _
  rw [RingHom.comp_apply, h, RingHom.map_sub, reeCurveInverse_Y, reeCurveInverse_C]

include I in
theorem inputs_x₁ :
    (φ (C d.ρ⁻¹)) * (φ (C d.z) * (I.u : Gs) - φ (C d.z)) = sheetZp v I.u I.hu := by
  rw [I.hρ]
  exact sheet_own_coordinate v I.u I.hu I.ε I.hε0 I.hu2 d.z I.hz

include I in
theorem inputs_x₂ :
    (φ (C d.ρ⁻¹)) * (-(φ (C d.z) * (I.u : Gs)) - φ (C d.z)) * sheetTau v I.u I.hu I.ε = 1 := by
  rw [I.hρ]
  exact sheet_opposite_coordinate v I.u I.hu I.ε I.hε0 d.z I.hz

theorem inputs_θ : ‖(φ (C d.y) + I.gauge) - φ (C d.y)‖ < 1 := by
  rw [add_sub_cancel_left]; exact I.hgauge

/-- **The split chart of the sheet from its inputs.** -/
def inputsChart : Spec (CommRingCat.of (boundedConstantPullback v c unit (ReeChartResidue n k (some p)))) ⟶
    asModel O 3 M d.F d.hdeg :=
  sheetSplitChart red model κ hκ I.P σ I.hP (splitUnit n k p β) (splitGen n k p β) (splitGen n k p (!β)) (splitUnit_idem n k p β) gH I.hPe I.hPp I.hPn (reeKummerXi n s) (localQuotientCurveY n s ⊗ₜ[L[X]] (1 : OriginalLocalFourierQuadraticAlgebra s)) (φ (C d.z) * (I.u : Gs)) (-(φ (C d.z) * (I.u : Gs))) (φ (C d.y) + I.gauge) I.hξ I.hY d.hdeg I.hF' I.hF0 d.ρ d.z d.y (inputsPhi hs) (inputsPhi_C hs) (inputsPhi_Z hs) (inputsPhi_W hs) (sheetZp v I.u I.hu) (sheetTau v I.u I.hu I.ε) (sheetZp_norm v I.u I.hu) (sheetTau_norm v I.u I.hu I.ε I.hε) (inputs_x₁ red model I) (inputs_x₂ red model I) (inputs_θ red model I)

/-- The split data behind `inputsChart`. -/
abbrev inputsData : SplitData RR d.F := sheetSplitData red model κ hκ I.P σ I.hP (splitUnit n k p β) (splitGen n k p β) (splitGen n k p (!β)) (splitUnit_idem n k p β) gH I.hPe I.hPp I.hPn (reeKummerXi n s) (localQuotientCurveY n s ⊗ₜ[L[X]] (1 : OriginalLocalFourierQuadraticAlgebra s)) (φ (C d.z) * (I.u : Gs)) (-(φ (C d.z) * (I.u : Gs))) (φ (C d.y) + I.gauge) I.hξ I.hY I.hF0 d.ρ d.z d.y (inputsPhi hs) (inputsPhi_C hs) (inputsPhi_Z hs) (inputsPhi_W hs) (sheetZp v I.u I.hu) (sheetTau v I.u I.hu I.ε) (sheetZp_norm v I.u I.hu) (sheetTau_norm v I.u I.hu I.ε I.hε) (inputs_x₁ red model I) (inputs_x₂ red model I) (inputs_θ red model I)

theorem inputsChart_generic :
    Spec.map (CommRingCat.ofHom (mdl).generic) ≫ inputsChart red model κ hκ hs I =
      Spec.map (CommRingCat.ofHom (mdl).restrict) ≫ originalGeometryFibreOpen n s hs ≫
        sheetGeneric hs d :=
  reeSheetChartGeneric n s hs d (mdl).generic (mdl).restrict _
    (sheetSplitChart_generic red model κ hκ I.P σ I.hP (splitUnit n k p β) (splitGen n k p β) (splitGen n k p (!β)) (splitUnit_idem n k p β) gH I.hPe I.hPp I.hPn (reeKummerXi n s) (localQuotientCurveY n s ⊗ₜ[L[X]] (1 : OriginalLocalFourierQuadraticAlgebra s)) (φ (C d.z) * (I.u : Gs)) (-(φ (C d.z) * (I.u : Gs))) (φ (C d.y) + I.gauge) I.hξ I.hY d.hdeg I.hF' I.hF0 d.ρ d.z d.y (inputsPhi hs) (inputsPhi_C hs) (inputsPhi_Z hs) (inputsPhi_W hs) (sheetZp v I.u I.hu) (sheetTau v I.u I.hu I.ε) (sheetZp_norm v I.u I.hu) (sheetTau_norm v I.u I.hu I.ε I.hε) (inputs_x₁ red model I) (inputs_x₂ red model I) (inputs_θ red model I))

theorem inputsChart_reduce_self :
    Spec.map (CommRingCat.ofHom (splitProj n k p β)) ≫ Spec.map (CommRingCat.ofHom (mdl).reduce) ≫
        inputsChart red model κ hκ hs I =
      Spec.map (CommRingCat.ofHom (splitProj n k p β)) ≫
        (Spec.map (CommRingCat.ofHom (inputsData red model κ hκ hs I).posData.residue) ≫
          asAffineFibreChart M d.F d.hdeg) ≫ closedFibreInclusion (asStructure O 3 M d.F d.hdeg) :=
  sheetSplitChart_reduce_pos red model κ hκ I.P σ I.hP (splitUnit n k p β) (splitGen n k p β) (splitGen n k p (!β)) (splitUnit_idem n k p β) gH I.hPe I.hPp I.hPn (reeKummerXi n s) (localQuotientCurveY n s ⊗ₜ[L[X]] (1 : OriginalLocalFourierQuadraticAlgebra s)) (φ (C d.z) * (I.u : Gs)) (-(φ (C d.z) * (I.u : Gs))) (φ (C d.y) + I.gauge) I.hξ I.hY d.hdeg I.hF' I.hF0 d.ρ d.z d.y (inputsPhi hs) (inputsPhi_C hs) (inputsPhi_Z hs) (inputsPhi_W hs) (sheetZp v I.u I.hu) (sheetTau v I.u I.hu I.ε) (sheetZp_norm v I.u I.hu) (sheetTau_norm v I.u I.hu I.ε I.hε) (inputs_x₁ red model I) (inputs_x₂ red model I) (inputs_θ red model I) (splitProj n k p β)
    (by rw [splitProj_unit]; exact isUnit_one)

theorem inputsChart_reduce_other :
    Spec.map (CommRingCat.ofHom (splitProj n k p (!β))) ≫
        Spec.map (CommRingCat.ofHom (mdl).reduce) ≫ inputsChart red model κ hκ hs I =
      Spec.map (CommRingCat.ofHom (splitProj n k p (!β))) ≫
        (Spec.map (CommRingCat.ofHom κ) ≫ asCuspFibre M d.F d.hdeg I.hF') ≫
          closedFibreInclusion (asStructure O 3 M d.F d.hdeg) :=
  sheetSplitChart_reduce_neg red model κ hκ I.P σ I.hP (splitUnit n k p β) (splitGen n k p β) (splitGen n k p (!β)) (splitUnit_idem n k p β) gH I.hPe I.hPp I.hPn (reeKummerXi n s) (localQuotientCurveY n s ⊗ₜ[L[X]] (1 : OriginalLocalFourierQuadraticAlgebra s)) (φ (C d.z) * (I.u : Gs)) (-(φ (C d.z) * (I.u : Gs))) (φ (C d.y) + I.gauge) I.hξ I.hY d.hdeg I.hF' I.hF0 d.ρ d.z d.y (inputsPhi hs) (inputsPhi_C hs) (inputsPhi_Z hs) (inputsPhi_W hs) (sheetZp v I.u I.hu) (sheetTau v I.u I.hu I.ε) (sheetZp_norm v I.u I.hu) (sheetTau_norm v I.u I.hu I.ε I.hε) (inputs_x₁ red model I) (inputs_x₂ red model I) (inputs_θ red model I) (splitProj n k p (!β))
    (by rw [splitProj_neg_unit]; exact isUnit_one)

theorem inputs_reduce_Z :
    splitProj n k p β ((RR).q ((inputsData red model κ hκ hs I).posData.chartRing
      (algebraMap O[X] (asAffineRing O 3 d.F) X))) = algebraMap k[X] (PrimeASAlgebra 3 (X ^ 2 : k[X])) X := by
  rw [sheetSplit_reduce_Z, RingHom.map_mul, splitProj_unit, one_mul, splitProj_algebraMap]
  congr 1
  apply reduce_eq_of_close red
  rw [integralGaussConstants_X]
  exact sheetZp_close v I.u I.hu

theorem inputs_reduce_W :
    splitProj n k p β ((RR).q ((inputsData red model κ hκ hs I).posData.chartRing
      (primeASGenerator 3 d.F))) = primeASGenerator 3 (X ^ 2 : k[X]) := by
  rw [sheetSplit_reduce_W, RingHom.map_add, RingHom.map_mul, splitProj_unit, one_mul,
    splitProj_gen]
  have h0 : red.reduce (gaussBounded ((φ (C d.y) + I.gauge) - φ (C d.y)) (inputs_θ red model I).le) = 0 := by
    apply reduce_eq_of_close red
    rw [map_zero, ZeroMemClass.coe_zero, sub_zero]
    exact inputs_θ red model I
  rw [h0, map_zero, map_zero, add_zero]

end Katz.ComponentModel

#print axioms Katz.ComponentModel.inputsChart_generic
#print axioms Katz.ComponentModel.inputsChart_reduce_self
#print axioms Katz.ComponentModel.inputsChart_reduce_other
#print axioms Katz.ComponentModel.inputs_reduce_Z
#print axioms Katz.ComponentModel.inputs_reduce_W
