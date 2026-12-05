/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.ComponentModel.ReeOriginChartModel
import Full.ComponentModel.ReeOriginChartReduce
import Full.ComponentModel.ReeCuspPairsGeneric
import Full.ComponentModel.ReeCuspPairsChosen

/-! # The origin component on the origin chart: the chart map

Chart model `canonicalChartModel v constants c r A (ReeChartResidue n k none) unit red model`
with `A = OriginalLocalFourierProductAlgebra n s`, for any `model` whose restriction is the
origin constant model of the pure restriction (`hmodel`, which `originalReeChosenOriginRestriction`
gives for the chosen model). `originChart : Spec B ⟶ asModel O 3 M F₀` is
`Spec (affineChartRing …) ≫ asAffineChart` (`Z ↦ 1 ⊗ (1 ⊗ t)`, `W ↦ 1 ⊗ (W₀ ⊗ 1) + gauge ⊗ 1`), and

* `originChart_generic`: `Spec g ≫ originChart = Spec restrict ≫ j₁ ≫ originGeneric`;
* `originChart_reduce`: for a residue identification `e : κ(O) ≃ k` compatible with
  `constants`, `Spec q ≫ originChart = Spec (originResidueGaussianEquiv⁻¹ ∘ asAffineBaseChangeTo e)
  ≫ asAffineChart`.
-/
noncomputable section
namespace Ree.ComponentModel.OriginChart
open Polynomial Ladic CategoryTheory AlgebraicGeometry Katz.GaussChartSpecialization
  Katz.ComponentModel Katz.ComponentModel.OriginAffine Ree.LaurentTower Ree.InfinityChart Ree
open scoped TensorProduct
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency true
set_option Elab.async false
set_option quotPrecheck false
set_option hygiene false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000

local instance originChartMapFactThree : Fact (Nat.Prime 3) := ⟨by decide⟩

/-! ### The chart -/

section Chart
variable {L k : Type} [Field L] [CharP L 3] [Field k] [CharP k 3]
variable (v : Valuation L NNReal) (n : ℕ) (sv : Lˣ) (hvs : 1 < v (sv : L))
variable (constants : k →+* L) (unit : ∀ x : k, x ≠ 0 → v (constants x) = 1)
  (red : GaussSectionReduction v constants unit) (c : L) (r : Lˣ)

local notation "s" => (sv : L)
local notation "G" => unitGaussCompletion v
local notation "φ" => polynomialUnitGaussEmbedding v
local notation "O" => v.valuationSubring
local notation "M" => scaleExponent n
local notation "Dk" => ReeChartResidue n k none
local notation "AC" => PrimeASAlgebra 3 (X : k[X])
local notation "AQ" => QuadraticKummerAlgebra (X : k[X])
local notation "Aorig" => OriginalLocalFourierProductAlgebra n s
local notation "Bc" => boundedConstantPullback v constants unit Dk
local notation "F₀" => originModelPhaseO v n s sv.ne_zero hvs
local notation "hF₀" => originModel_hF v n s sv.ne_zero hvs
local notation "φA" => phiA v n s sv.ne_zero hvs

variable (model : ChartModelEquiv v constants c r Aorig Dk)
  (hmodel : ∀ x : Aorig, model ((canonicalChartModel v constants c r Aorig Dk unit red model).restrict x) =
    (reeOriginConstantModel v constants).symm (originalOriginPureRestrict v n sv hvs x))

local notation "mdl" => canonicalChartModel v constants c r Aorig Dk unit red model

/- The origin constant model on the residue generators, as inputs (`originConstZ`, `originConstW`). -/
variable
  (hcZ : reeOriginConstantModel v constants
      (cR (v := v) (c := constants) (D := OriginResidue k)
        ((1 : AC) ⊗ₜ[k[X]] quadraticKummerGenerator (X : k[X]))) =
    (1 : PrimeASAlgebra 3 (φ X)) ⊗ₜ[G] quadraticKummerGenerator (φ X))
  (hcW : reeOriginConstantModel v constants
      (cR (v := v) (c := constants) (D := OriginResidue k)
        (primeASGenerator 3 (X : k[X]) ⊗ₜ[k[X]] (1 : AQ))) =
    primeASGenerator 3 (φ X) ⊗ₜ[G] (1 : QuadraticKummerAlgebra (φ X)))

/-- `Z₀ = 1 ⊗ t` in the origin residue ring. -/
def residueZ : Dk := ((1 : AC) ⊗ₜ[k[X]] quadraticKummerGenerator (X : k[X]) : OriginResidue k)

/-- `W₀ = W₀ ⊗ 1` in the origin residue ring. -/
def residueW : Dk := (primeASGenerator 3 (X : k[X]) ⊗ₜ[k[X]] (1 : AQ) : OriginResidue k)

/-- The origin gauge as a bounded Gauss scalar. -/
def gaugeB : integralGauss v := ⟨originGauge v n sv hvs, (originGauge_small v n sv hvs).le⟩

theorem restrict_C (o : O) :
    (mdl).restrict (φA (algebraMap O[X] (asAffineRing O 3 F₀) (C o))) =
      chartConstant (v := v) (a := c) (r := r) (A := Aorig) o := by
  rw [phiA_C]
  letI : Algebra L[X] G := (coordinate v c r).toAlgebra
  change (Algebra.TensorProduct.includeRight : Aorig →ₐ[L[X]] G ⊗[L[X]] Aorig)
    (algebraMap L[X] Aorig (C (o : L))) = _
  rw [AlgHom.commutes, IsScalarTower.algebraMap_apply L[X] G (G ⊗[L[X]] Aorig)]
  refine congrArg (algebraMap G (G ⊗[L[X]] Aorig)) ?_
  change φ (aeval (C c + C ((r : Lˣ) : L) * X) (C (o : L))) = φ (C (o : L))
  rw [aeval_C]
  rfl

include hmodel hcZ in
theorem model_Z :
    model ((mdl).restrict (φA (algebraMap O[X] (asAffineRing O 3 F₀) X))) =
      cR (v := v) (c := constants) (residueZ n) := by
  rw [hmodel]
  refine ((reeOriginConstantModel v constants).symm_apply_eq).mpr ?_
  rw [pure_Z]
  exact hcZ.symm

include hmodel hcW in
theorem model_W :
    model ((mdl).restrict (φA (primeASGenerator 3 F₀))) =
      cR (v := v) (c := constants) (residueW n) +
        algebraMap G (constantPullback v constants Dk) (gaugeB v n sv hvs : G) := by
  have e1 : (reeOriginConstantModel v constants).symm
      (primeASGenerator 3 (φ X) ⊗ₜ[G] (1 : QuadraticKummerAlgebra (φ X))) =
        cR (v := v) (c := constants) (residueW n) := by
    refine ((reeOriginConstantModel v constants).symm_apply_eq).mpr ?_
    exact hcW.symm
  have e2 : (reeOriginConstantModel v constants).symm
      (algebraMap G (PrimeASAlgebra 3 (φ X)) (originGauge v n sv hvs) ⊗ₜ[G]
        (1 : QuadraticKummerAlgebra (φ X))) =
        algebraMap G (constantPullback v constants Dk) (gaugeB v n sv hvs : G) := by
    rw [← Algebra.TensorProduct.algebraMap_apply]
    exact AlgEquiv.commutes _ _
  rw [hmodel, pure_W, TensorProduct.add_tmul, map_add, e1, e2]
  rfl

/-- **The chart ring of the origin component on the origin chart.** -/
def originChartRing : asAffineRing O 3 F₀ →+* Bc :=
  affineChartRing red model φA (residueZ n) (residueW n) (gaugeB v n sv hvs)
    (restrict_C v n sv hvs constants unit red c r model)
    (model_Z v n sv hvs constants unit red c r model hmodel hcZ)
    (model_W v n sv hvs constants unit red c r model hmodel hcW)

/-- **The chart map of the origin component on the origin chart.** -/
def originChart : Spec (CommRingCat.of Bc) ⟶ asModel O 3 M F₀ hF₀ :=
  Spec.map (CommRingCat.ofHom (originChartRing v n sv hvs constants unit red c r model hmodel hcZ hcW)) ≫
    asAffineChart O 3 M F₀ hF₀

/-- **`chart_generic`** for the origin component on the origin chart. -/
theorem originChart_generic :
    Spec.map (CommRingCat.ofHom (mdl).generic) ≫ originChart v n sv hvs constants unit red c r model hmodel hcZ hcW =
      Spec.map (CommRingCat.ofHom (mdl).restrict) ≫ originalGeometryFibreOpen n s sv.ne_zero ≫
        originGeneric v n s sv.ne_zero hvs := by
  refine reeOriginChartGeneric n s sv.ne_zero hvs _ _ _ ?_
  rw [originChart, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, originChartRing,
    affineChartRing_generic]
  rfl

/-- The reduction of the origin chart ring, through `e` and `originResidueGaussianEquiv`. -/
def originReduction (e : IsLocalRing.ResidueField v.valuationSubring ≃+* k) :
    asAffineRing O 3 F₀ →+* Dk :=
  (originResidueGaussianEquiv k).symm.toAlgHom.toRingHom.comp
    (asAffineBaseChangeTo e 3 F₀ (X ^ 2) (originPhase_square v n sv hvs e))

theorem originReduction_C (e : IsLocalRing.ResidueField v.valuationSubring ≃+* k)
    (he : ∀ x : k, ∃ hx : constants x ∈ v.valuationSubring,
      IsLocalRing.residue v.valuationSubring ⟨constants x, hx⟩ = e.symm x) (o : O) :
    originReduction v n sv hvs e (algebraMap O[X] (asAffineRing O 3 F₀) (C o)) =
      algebraMap k[X] Dk (red.reduce (integralGaussCoefficient v o)) := by
  rw [reduce_coefficient v constants unit red e he]
  change (originResidueGaussianEquiv k).symm (asAffineBaseChangeTo e 3 F₀ (X ^ 2)
    (originPhase_square v n sv hvs e) (AdjoinRoot.of _ (C o))) = _
  rw [asAffineBaseChangeTo, rootMap_of, coe_mapRingHom, Polynomial.map_C]
  change (originResidueGaussianEquiv k).symm
    (algebraMap k (QuadraticASCurveAlgebra k) (residueMap e o)) = _
  rw [AlgEquiv.commutes]
  rfl

theorem originReduction_Z (e : IsLocalRing.ResidueField v.valuationSubring ≃+* k) :
    originReduction v n sv hvs e (algebraMap O[X] (asAffineRing O 3 F₀) X) = residueZ n := by
  change (originResidueGaussianEquiv k).symm (asAffineBaseChangeTo e 3 F₀ (X ^ 2)
    (originPhase_square v n sv hvs e) (AdjoinRoot.of _ X)) = _
  rw [asAffineBaseChangeTo, rootMap_of, coe_mapRingHom, Polynomial.map_X, AlgEquiv.symm_apply_eq]
  exact (originResidueGaussianEquiv_X k).symm

theorem originReduction_W (e : IsLocalRing.ResidueField v.valuationSubring ≃+* k) :
    originReduction v n sv hvs e (primeASGenerator 3 F₀) = residueW n := by
  change (originResidueGaussianEquiv k).symm (asAffineBaseChangeTo e 3 F₀ (X ^ 2)
    (originPhase_square v n sv hvs e) (AdjoinRoot.root _)) = _
  rw [asAffineBaseChangeTo, rootMap_root, AlgEquiv.symm_apply_eq]
  exact (originResidueGaussianEquiv_Y k).symm

/-- **The reduction** of the origin chart. -/
theorem originChart_reduce (e : IsLocalRing.ResidueField v.valuationSubring ≃+* k)
    (he : ∀ x : k, ∃ hx : constants x ∈ v.valuationSubring,
      IsLocalRing.residue v.valuationSubring ⟨constants x, hx⟩ = e.symm x) :
    Spec.map (CommRingCat.ofHom (mdl).reduce) ≫ originChart v n sv hvs constants unit red c r model hmodel hcZ hcW =
      Spec.map (CommRingCat.ofHom ((originResidueGaussianEquiv k).symm.toAlgHom.toRingHom.comp
        (asAffineBaseChangeTo e 3 F₀ (X ^ 2) (originPhase_square v n sv hvs e)))) ≫
        asAffineChart O 3 M F₀ hF₀ := by
  rw [originChart, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, originChartRing,
    affineChartRing_reduce red model φA (residueZ n) (residueW n) (gaugeB v n sv hvs)
      (originGauge_small v n sv hvs) _ _ _ (originReduction v n sv hvs e)
      (originReduction_C v n sv hvs constants unit red e he)
      (originReduction_Z v n sv hvs e) (originReduction_W v n sv hvs e)]
  rfl

end Chart

end Ree.ComponentModel.OriginChart

#print axioms Ree.ComponentModel.OriginChart.originChart_generic
#print axioms Ree.ComponentModel.OriginChart.originChart_reduce
