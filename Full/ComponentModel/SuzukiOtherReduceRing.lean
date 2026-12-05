/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.ComponentModel.SuzukiCharts
import Full.ComponentModel.ChartModelFacts
import Full.ComponentModel.SuzukiResidueField

/-! # Reduction of the other-disc charts, ring level

For `j ≠ k` and `ρ = reduce_j ∘ otherChi : R∞(𝒞_k) → D_j`:

* `otherReduce_coordinate`: `ρ(s) = 0` (`s ↦ g` with `‖g‖ < 1`);
* `otherReduce_const`: on constants `o ∈ O`, `ρ(o) = ē(o)`, the residue of `o` under the
  residue identification `suzukiResidueEquiv` (`gaussCoefficient_reduce`). -/
noncomputable section
namespace Suzuki.ComponentModel
open Suzuki Polynomial Ladic Katz.GaussChartSpecialization Katz.ComponentModel
  CategoryTheory AlgebraicGeometry
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000

variable (n : ℕ) (hn : 1 ≤ n) [Fintype (SuzukiField n)ˣ]
  {Ω : Type} [Field Ω] [CharP Ω 2] [Algebra (OuterChartField n) Ω]
  (w : Valuation Ω NNReal)
  (extendsValue : ∀ x, w (algebraMap (OuterChartField n) Ω x) =
    originalSuzukiSecondRealValuation n x)
  (dense : Dense {x : WithAbs (valuationRealAbsoluteValue w) |
    IsAlgebraic (OuterChartField n) x.ofAbs})

local notation "𝒪" => w.valuationSubring
local notation "eR" => suzukiResidueEquiv n w extendsValue dense
local notation "redR" => outerGeometricGaussReduction n w extendsValue hn (selectedOuterChartEquiv n hn) dense

/-- The Gauss reduction of a constant is its residue. -/
theorem gaussCoefficient_reduce (o : 𝒪) :
    GaussSectionReduction.reduce (redR) (integralGaussCoefficient w o) = C (residueMap eR o) := by
  set κ := residueMap eR o with hκ
  have hcc : integralGaussCoefficient w (componentConstants n hn w extendsValue κ) =
      integralGaussConstants w (outerGeometricConstants n)
        (outerGeometricSmoothCharts n w extendsValue hn (selectedOuterChartEquiv n hn) dense).constantsUnit
          (C κ) := by
    apply Subtype.ext
    simp [integralGaussCoefficient, integralGaussConstants, componentConstants]
    rfl
  have hres : residueMap eR (o - componentConstants n hn w extendsValue κ) = 0 := by
    rw [map_sub, ← RingHom.comp_apply (residueMap eR),
      suzukiResidueEquiv_constants n hn w extendsValue dense, RingHom.id_apply, sub_self]
  have hmem : o - componentConstants n hn w extendsValue κ ∈ IsLocalRing.maximalIdeal 𝒪 := by
    rw [← IsLocalRing.residue_eq_zero_iff]
    apply RingEquiv.injective (eR)
    rw [map_zero]
    exact hres
  have hlt : w ((o - componentConstants n hn w extendsValue κ : 𝒪) : Ω) < 1 := by
    rw [(Valuation.isEquiv_valuation_valuationSubring w).lt_one_iff_lt_one]
    exact (ValuationSubring.valuation_lt_one_iff 𝒪 _).mp hmem
  have hsmall : GaussSectionReduction.reduce (redR) (integralGaussCoefficient w (o - componentConstants n hn w extendsValue κ)) = 0 := by
    apply gaussReduce_of_norm_lt_one
    change ‖polynomialUnitGaussEmbedding w (C ((o - componentConstants n hn w extendsValue κ : 𝒪) : Ω))‖ < 1
    rw [gaussEmbedding_norm_C]
    exact_mod_cast hlt
  have hfix := RingHom.congr_fun (GaussSectionReduction.fixesSection (redR)) (C κ)
  rw [RingHom.comp_apply, RingHom.id_apply] at hfix
  rw [map_sub, map_sub, hcc, hfix, sub_eq_zero] at hsmall
  exact hsmall

variable {j k : (SuzukiField n)ˣ} (hne : j ≠ k)

local notation "Binf" => asInfinityRing 𝒪 2 (compM₀ n hn w extendsValue k) (compF₀ n hn w extendsValue k)
local notation "Rinf" => coverBRing 2 (asInfinityCoordinate 𝒪 2 (compM₀ n hn w extendsValue k)
  (compF₀ n hn w extendsValue k)) (compM₁ n hn w extendsValue k) (compG' n hn w extendsValue k)
local notation "mz" => Suzuki.ChartImage.suzukiChartModels n hn w extendsValue dense

/-- `otherChi` on elements whose image in `T_j` is a bounded Gauss element. -/
theorem otherChi_of_gauss (x : Rinf) (i : integralGauss w)
    (hx : infinityToChart n hn w extendsValue dense hne x =
      algebraMap (unitGaussCompletion w)
        (finitePullback w (outerGeometricCentre n hn j) (outerGeometricScale n) (OuterGeometricAlgebra n Ω))
        (i : unitGaussCompletion w)) :
    otherChi n hn w extendsValue dense hne x =
      algebraMap (integralGauss w) (chartB n hn w extendsValue dense j) i := by
  apply canonical_generic_injective (A := OuterGeometricAlgebra n Ω)
    (originalSuzukiConstantQuadraticPhase n j) redR
    (outerGeometricChartEquiv n w (extendsValue := extendsValue) hn j (selectedOuterChartEquiv n hn j))
  have h := RingHom.congr_fun (otherChi_spec n hn w extendsValue dense hne) x
  rw [RingHom.comp_apply] at h
  rw [h, hx, canonical_generic_algebraMap]

theorem otherReduce_coordinate :
    (mz j).reduce (otherChi n hn w extendsValue dense hne
      (algebraMap Binf Rinf (asInfinityCoordinate 𝒪 2 (compM₀ n hn w extendsValue k)
        (compF₀ n hn w extendsValue k)))) = 0 := by
  have hx : infinityToChart n hn w extendsValue dense hne
      (algebraMap Binf Rinf (asInfinityCoordinate 𝒪 2 (compM₀ n hn w extendsValue k)
        (compF₀ n hn w extendsValue k))) =
      algebraMap (unitGaussCompletion w) _
        ((otherInverseIntegral n hn w extendsValue hne : integralGauss w) : unitGaussCompletion w) := by
    have h := RingHom.congr_fun (infinityToChart_base n hn w extendsValue dense hne) X
    rw [RingHom.comp_apply] at h
    change infinityToChart n hn w extendsValue dense hne
      (algebraMap Binf Rinf (algebraMap 𝒪[X] Binf X)) = _
    rw [← IsScalarTower.algebraMap_apply, h]
    simp [otherGamma]
  rw [otherChi_of_gauss n hn w extendsValue dense hne _ _ hx, canonical_reduce_algebraMap,
    gaussReduce_of_norm_lt_one _ _ (otherInverse_spec n hn w extendsValue hne).2, map_zero]

theorem otherReduce_const (o : 𝒪) :
    (mz j).reduce (otherChi n hn w extendsValue dense hne
      (algebraMap Binf Rinf (algebraMap 𝒪[X] Binf (C o)))) =
      algebraMap GeometricConstants[X] (OuterSpecialAlgebra n j) (C (residueMap eR o)) := by
  have hx : infinityToChart n hn w extendsValue dense hne
      (algebraMap Binf Rinf (algebraMap 𝒪[X] Binf (C o))) =
      algebraMap (unitGaussCompletion w) _
        ((integralGaussCoefficient w o : integralGauss w) : unitGaussCompletion w) := by
    have h := RingHom.congr_fun (infinityToChart_base n hn w extendsValue dense hne) (C o)
    rw [RingHom.comp_apply] at h
    rw [← IsScalarTower.algebraMap_apply, h]
    simp [otherGamma]
  rw [otherChi_of_gauss n hn w extendsValue dense hne _ _ hx, canonical_reduce_algebraMap,
    gaussCoefficient_reduce]

end Suzuki.ComponentModel

#print axioms Suzuki.ComponentModel.otherReduce_coordinate
#print axioms Suzuki.ComponentModel.otherReduce_const
