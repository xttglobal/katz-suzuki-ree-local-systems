/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeChosenChartModels
import ReeResiduePresentation
import Full.ComponentModel.ReeOriginGlue
import Full.ComponentModel.ReeChartFactory


/-! # The origin component on the origin chart: the chart ring map

Setting of `ReeChosenChartModels` (general `v, constants, tower, ht`, a Gauss reduction `red`).
On the origin chart `i₀ = none` the chosen model identifies (`originalReeChosenOriginRestriction`)
the pulled-back curve with `(PrimeAS(φX) ⊗ Kummer(φX))`, `ξ ↦ σ·t`, `Y ↦ W₀ + gauge`
(`originalOriginProductPackage`, `‖gauge‖ < 1`). Hence the generic map of the origin
component `φA = e⁻¹ ∘ originAffineMap : asAffineRing O 3 F₀ → A` (`Z ↦ ξ/σ`, `W ↦ Y`) is, after
restriction, the image under `g` of

* `Z ↦ 1 ⊗ (1 ⊗ t)`, `W ↦ 1 ⊗ (W₀ ⊗ 1) + gauge ⊗ 1`, constants `boundedConstant`,

which defines `originChartRing : asAffineRing O 3 F₀ →+* B` in `ReeOriginChart.lean`, with
`originChart_generic` there (`g ∘ originChartRing = restrict ∘ φA`, read on spectra).
-/
noncomputable section
namespace Ree.ComponentModel.OriginChart
open Polynomial Ladic CategoryTheory AlgebraicGeometry Katz.GaussChartSpecialization
  Katz.ComponentModel Ree.LaurentTower Ree.InfinityChart Ree
open scoped TensorProduct
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000

/-! ## The generic map of the origin component on the chart algebra -/

section Generic
variable {L : Type} [Field L] [CharP L 3] (v : Valuation L NNReal) (n : ℕ) (s : L)
  (hs : s ≠ 0) (hvs : 1 < v s)

local notation "A" => OriginalLocalFourierProductAlgebra n s
local notation "LQ" => LocalQuotientCurveAlgebra n s
local notation "QL" => QuadraticLocalCurveAlgebra n s
local notation "σ" => zeroQuadraticChartXScale n s
set_option hygiene false in
local notation "F₀" => originModelPhaseO v n s hs hvs
local notation "O" => v.valuationSubring

/-- `φA = e⁻¹ ∘ originAffineMap : O[Z][W]/(W³ − W − F₀) → A`. -/
def phiA : asAffineRing O 3 F₀ →+* A :=
  letI := quadraticCurveQuotientAlgebra n s
  (originalLocalFourierProductCurveEquiv n s hs).symm.toAlgHom.toRingHom.comp
    (originAffineMap v n s hs hvs)

theorem quotient_algebraMap (y : LQ) :
    letI := quadraticCurveQuotientAlgebra n s
    algebraMap LQ QL y = quadraticCurveQuotientHom n s y := rfl

theorem esymm_quotient (y : LQ) :
    letI := quadraticCurveQuotientAlgebra n s
    (originalLocalFourierProductCurveEquiv n s hs).symm (quadraticCurveQuotientHom n s y) =
      algebraMap LQ A y := by
  letI := quadraticCurveQuotientAlgebra n s
  rw [← quotient_algebraMap]
  exact (originalLocalFourierProductCurveEquiv n s hs).symm.commutes y

theorem algebraMap_A_C (c : L) :
    algebraMap LQ A (algebraMap L LQ c) = algebraMap L[X] A (C c) := rfl

theorem quotient_C (c : L) :
    quadraticCurveQuotientHom n s (algebraMap L LQ c) = algebraMap L[X] QL (C c) := by
  rw [AlgHom.commutes]
  rfl

theorem originAffineMap_base (p : O[X]) :
    originAffineMap v n s hs hvs (algebraMap O[X] _ p) =
      algebraMap L[X] QL (originAffineBase v n s p) :=
  AdjoinRoot.lift_of _

theorem phiA_C (o : O) :
    phiA v n s hs hvs (algebraMap O[X] _ (C o)) = algebraMap L[X] A (C (o : L)) := by
  letI := quadraticCurveQuotientAlgebra n s
  have h1 : originAffineMap v n s hs hvs (algebraMap O[X] _ (C o)) =
      algebraMap L[X] QL (C (o : L)) := by
    rw [originAffineMap_base, originAffineBase, RingHom.comp_apply, Polynomial.coe_mapRingHom,
      Polynomial.map_C, coe_compRingHom_apply, C_comp]
    rfl
  change (originalLocalFourierProductCurveEquiv n s hs).symm
    (originAffineMap v n s hs hvs (algebraMap O[X] _ (C o))) = _
  rw [h1, ← quotient_C, esymm_quotient]
  rfl

theorem phiA_X :
    phiA v n s hs hvs (algebraMap O[X] _ X) =
      algebraMap L[X] A (C σ⁻¹) *
        (Algebra.TensorProduct.includeRight : OriginalLocalFourierQuadraticAlgebra s →ₐ[L[X]] A)
          (quadraticKummerGenerator (C s * X)) := by
  letI := quadraticCurveQuotientAlgebra n s
  have h1 : originAffineMap v n s hs hvs (algebraMap O[X] _ X) =
      quadraticCurveQuotientHom n s (algebraMap L LQ σ⁻¹) * quadraticLocalCurveX n s := by
    rw [originAffineMap_base, originAffineBase, RingHom.comp_apply, Polynomial.coe_mapRingHom,
      Polynomial.map_X, coe_compRingHom_apply, X_comp, map_mul, quotient_C]
    rfl
  change (originalLocalFourierProductCurveEquiv n s hs).symm
    (originAffineMap v n s hs hvs (algebraMap O[X] _ X)) = _
  rw [h1, map_mul, esymm_quotient, algebraMap_A_C, ← originalLocalFourierProductCurveEquiv_root n s hs,
    AlgEquiv.symm_apply_apply]

theorem phiA_W :
    phiA v n s hs hvs (primeASGenerator 3 F₀) = algebraMap LQ A (localQuotientCurveY n s) := by
  letI := quadraticCurveQuotientAlgebra n s
  have h1 : originAffineMap v n s hs hvs (primeASGenerator 3 F₀) =
      quadraticCurveQuotientHom n s (localQuotientCurveY n s) := by
    rw [quadraticCurveQuotientHom_Y]
    exact AdjoinRoot.lift_root _
  change (originalLocalFourierProductCurveEquiv n s hs).symm
    (originAffineMap v n s hs hvs (primeASGenerator 3 F₀)) = _
  rw [h1, esymm_quotient]

end Generic

/-! ## The normalized origin: values of the pure restriction -/

section Pure
variable {L : Type} [Field L] [CharP L 3] (v : Valuation L NNReal) (n : ℕ) (sv : Lˣ)
  (hs : 1 < v (sv : L))

local notation "s" => (sv : L)
local notation "G" => unitGaussCompletion v
local notation "φ" => polynomialUnitGaussEmbedding v
local notation "A" => OriginalLocalFourierProductAlgebra n s
local notation "LQ" => LocalQuotientCurveAlgebra n s
local notation "BA" => PrimeASAlgebra 3 (φ X)
local notation "Kq" => QuadraticKummerAlgebra (φ X)
local notation "D" => reeOriginPureAlgebra v
local notation "σ" => zeroQuadraticChartXScale n s
local notation "O" => v.valuationSubring
local notation "F₀" => originModelPhaseO v n s sv.ne_zero hs

/-- The cubic gauge of the origin package, `‖gauge‖ < 1`. -/
def originGauge : G := by
  letI : Algebra L[X] G := (originProductDiscMap v n s).toAlgebra
  exact (originalOriginProductPackage v n s sv.ne_zero hs).gauge

theorem originGauge_small : ‖originGauge v n sv hs‖ < 1 := by
  letI : Algebra L[X] G := (originProductDiscMap v n s).toAlgebra
  exact (originalOriginProductPackage v n s sv.ne_zero hs).gauge_strict

theorem pure_base (p : L[X]) :
    originalOriginPureRestrict v n sv hs (algebraMap L[X] A p) =
      algebraMap G D (originProductDiscMap v n s p) := by
  letI : Algebra L[X] G := (originProductDiscMap v n s).toAlgebra
  let i : A →ₐ[L[X]] G ⊗[L[X]] A := Algebra.TensorProduct.includeRight
  let E := (originalOriginProductPackage v n s sv.ne_zero hs).equiv
  change E (i (algebraMap L[X] A p)) = _
  rw [i.commutes, IsScalarTower.algebraMap_apply L[X] G (G ⊗[L[X]] A), E.commutes]
  rfl

theorem pure_kummer :
    originalOriginPureRestrict v n sv hs
        ((Algebra.TensorProduct.includeRight : OriginalLocalFourierQuadraticAlgebra s →ₐ[L[X]] A)
          (quadraticKummerGenerator (C s * X))) =
      (1 : BA) ⊗ₜ[G] (algebraMap G Kq (φ (C σ)) * quadraticKummerGenerator (φ X)) := by
  letI : Algebra L[X] G := (originProductDiscMap v n s).toAlgebra
  exact (originalOriginProductPackage v n s sv.ne_zero hs).quadratic_image

theorem pure_Y :
    originalOriginPureRestrict v n sv hs (algebraMap LQ A (localQuotientCurveY n s)) =
      (primeASGenerator 3 (φ X) + algebraMap G BA (originGauge v n sv hs)) ⊗ₜ[G] (1 : Kq) := by
  letI : Algebra L[X] G := (originProductDiscMap v n s).toAlgebra
  exact (originalOriginProductPackage v n s sv.ne_zero hs).cubic_image

theorem pure_Z :
    originalOriginPureRestrict v n sv hs (phiA v n s sv.ne_zero hs (algebraMap (O)[X] (asAffineRing O 3 (F₀)) X)) =
      (1 : BA) ⊗ₜ[G] quadraticKummerGenerator (φ X) := by
  rw [phiA_X, map_mul, pure_base, pure_kummer, Algebra.TensorProduct.algebraMap_apply',
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← mul_assoc, ← map_mul]
  have h1 : originProductDiscMap v n s (C σ⁻¹) * φ (C σ) = 1 := by
    change φ ((C σ⁻¹).comp (C ((s ^ a n)⁻¹) * X)) * φ (C σ) = 1
    rw [C_comp, ← map_mul, ← C_mul, inv_mul_cancel₀ (originScale_ne_zero n s sv.ne_zero), C_1,
      map_one]
  rw [h1, map_one, one_mul]

theorem pure_W :
    originalOriginPureRestrict v n sv hs (phiA v n s sv.ne_zero hs (primeASGenerator 3 (F₀))) =
      (primeASGenerator 3 (φ X) + algebraMap G BA (originGauge v n sv hs)) ⊗ₜ[G] (1 : Kq) := by
  rw [phiA_W, pure_Y]

end Pure

end Ree.ComponentModel.OriginChart
