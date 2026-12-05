/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.ComponentModel.ReeSheetSplitInputs
import Full.ComponentModel.ReeSheetSplitSheet
import Full.ComponentModel.ReeSheetDataChoice
import ReeChosenChartModels
import ReeCriticalConstantModel

/-! # The split-chart inputs of the chosen critical charts

Setting of `ReeChosenChartModels` (general `v, constants, tower, ht`, Gauss reduction `red`).
For a critical label `p` and a sheet `β`, with `CM = reeCriticalConstantModel v constants`:

* `chosenP₀ = CM ∘ chosen (some p)`, `chosenP β` (swap for `β = true`);
* `hP`, `hξ`, `hY` from `originalReeChosenCriticalRestriction`;
* `chosenP₀_generic`: `chosenP₀ (generic (bR d)) = CM (1 ⊗ d)`;
* `ChosenResidueValues`: the values of `chosenP₀` on the residues `(1,0)`, `(0,1)`, `(gen,0)`,
  `(0,gen)`, stated without tensor products; `hPe`, `hPp`, `hPn` from it;
* the numeric fields for `d = reeSheetDataOf … p β`;
* `sheetSplitInputs_chosen … red p hval β`.

`ChosenResidueValues` is an argument here; `chosenResidueValues` (`ReeSheetSplitSignedValues.lean`)
proves it from the factor values `splitFactor_one`, `splitFactor_zero`, `splitFactor_pair` and the
generator value. Those tensor-product statements have an expensive kernel check (instance
unfolding), which this file does not pay.
-/
noncomputable section
namespace Katz.ComponentModel
open Polynomial Ladic Ree Ree.LaurentTower Ree.ComponentModel Katz.GaussChartSpecialization
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 400000
set_option maxRecDepth 2000
set_option synthInstance.maxHeartbeats 200000

variable {n : ℕ} (hn : 1 ≤ n)
variable {L k : Type} [Field L] [CharP L 3] [IsAlgClosed L] [Field k] [CharP k 3]
  [Algebra (firstField n) L]
variable (v : Valuation L NNReal) [(firstCoordinateValuation n).HasExtension v]
variable (constants : k →+* L) (tower : Extension n →+* L)
variable (ht : ∀ x : firstField n, tower (x : Extension n) = algebraMap (firstField n) L x)
variable {unit : ∀ x : k, x ≠ 0 → v (constants x) = 1} (red : GaussSectionReduction v constants unit)
variable (p : (FiniteConstants n)ˣ × FiniteConstants n)

set_option hygiene false in
local notation "s" => tower (originalClusterS n)
set_option hygiene false in
local notation "Aq" => OriginalLocalFourierProductAlgebra n (tower (originalClusterS n))
set_option hygiene false in
local notation "cs" => geometryCentres hn tower
set_option hygiene false in
local notation "rs" => geometryScales hn v constants tower ht
set_option hygiene false in
local notation "chosen" => originalReeChosenModels hn v constants tower ht
set_option hygiene false in
local notation "pkg" => originalExactCriticalGaussian hn v constants tower ht p
set_option hygiene false in
local notation "G" => unitGaussCompletion v
set_option hygiene false in
local notation "φ" => polynomialUnitGaussEmbedding v
set_option hygiene false in
local notation "A2" => PrimeASAlgebra 3 (X ^ 2 : k[X])
set_option hygiene false in
local notation "Bh" => PrimeASAlgebra 3 (polynomialUnitGaussEmbedding v (X ^ 2))
set_option hygiene false in
local notation "σ" => algebraMap (unitGaussCompletion v)
  (PrimeASAlgebra 3 (polynomialUnitGaussEmbedding v (X ^ 2)))
set_option hygiene false in
local notation "gH" => primeASGenerator 3 (polynomialUnitGaussEmbedding v (X ^ 2))
set_option hygiene false in
local notation "Tc" => finitePullback v (cs (some p)) (rs (some p)) Aq
set_option hygiene false in
local notation "mdl" => canonicalChartModel v constants (cs (some p)) (rs (some p)) Aq
  (ReeChartResidue n k (some p)) unit red (chosen (some p))
set_option hygiene false in
local notation "bR" => boundedResidue (v := v) (c := constants) (unit := unit)
  (D := ReeChartResidue n k (some p))

/-! ## The numeric fields -/

include v ht in
theorem chosen_centre_ne_zero : cs (some p) ≠ 0 := by
  intro h
  have h1 := reeGeometry_centre_value hn v tower ht p
  rw [h, map_zero] at h1
  exact zero_ne_one h1

theorem reeSheetKummer_ne_zero (β : Bool) : reeSheetKummer hn v constants tower ht p β ≠ 0 := by
  intro h
  have h2 := reeSheetKummer_sq hn v constants tower ht p β
  rw [h, zero_pow two_ne_zero] at h2
  have hs : s ≠ 0 := by
    intro h0
    have := geometryChart_pole_value v tower ht
    rw [h0, map_zero] at this
    exact not_lt_of_ge zero_le_one this
  exact mul_ne_zero hs (chosen_centre_ne_zero hn v tower ht p) h2.symm

theorem chosen_eps_ne_zero : ((rs (some p) : Lˣ) : L) / cs (some p) ≠ 0 :=
  div_ne_zero (Units.ne_zero _) (chosen_centre_ne_zero hn v tower ht p)

theorem reeSheetDataOf_rho [Infinite L] (β : Bool) :
    (reeSheetDataOf hn v constants tower ht p β).ρ =
      -((reeSheetDataOf hn v constants tower ht p β).z * (((rs (some p) : Lˣ) : L) / cs (some p))) := by
  change -(reeSheetKummer hn v constants tower ht p β * _ / _) = _
  rw [mul_div_assoc]
  rfl

theorem reeSheetDataOf_coeff_zero [Infinite L] (β : Bool) :
    (reeSheetDataOf hn v constants tower ht p β).F.coeff 0 = 0 :=
  criticalSheetData_coeff_zero hn _ _ _ _ _ _ _ _ _ _ _ _

theorem reeSheetDataOf_degree_lt [Infinite L] (β : Bool) :
    (reeSheetDataOf hn v constants tower ht p β).F.natDegree <
      3 * Ree.InfinityChart.scaleExponent n := by
  have h1 := criticalModelPhaseO_natDegree_le v hn s (embeddedCriticalCentre hn tower p)
    (geometryCriticalScales hn v constants tower ht p : L) (geometryChart_pole_value v tower ht)
    (reeGeometry_centre_value hn v tower ht p) (reeGeometry_scale_sq hn v constants tower ht p)
    (reeCriticalCentre_crit hn tower p) (geometryCriticalScale_normalized hn v constants tower ht p)
    (reeGeometry_scale_div_centre_le_one hn v constants tower ht p)
  have e := Ree.InfinityChart.scaleExponent_identity n
  exact lt_of_le_of_lt h1 (by omega)

/-! ## The splitting -/

/-- The chosen critical model with its residue written as `CriticalResidue k`. -/
def chosenCrit : Tc ≃ₐ[G] constantPullback v constants (CriticalResidue k) :=
  chosen (some p)

/-- `CM ∘ chosen (some p)`. -/
def chosenP₀ : Tc ≃+* Bh × Bh :=
  ((chosenCrit hn v constants tower ht p).trans (reeCriticalConstantModel v constants)).toRingEquiv

/-- The splitting with the own factor of sheet `β` first. -/
def chosenP : Bool → (Tc ≃+* Bh × Bh)
  | false => chosenP₀ hn v constants tower ht p
  | true => (chosenP₀ hn v constants tower ht p).trans RingEquiv.prodComm

theorem chosenP_true (x : Tc) :
    chosenP hn v constants tower ht p true x =
      ((chosenP₀ hn v constants tower ht p x).2, (chosenP₀ hn v constants tower ht p x).1) := rfl

theorem chosenP_false (x : Tc) :
    chosenP hn v constants tower ht p false x = chosenP₀ hn v constants tower ht p x := rfl

theorem chosenP₀_apply (x : Tc) :
    chosenP₀ hn v constants tower ht p x =
      reeCriticalConstantModel v constants (chosenCrit hn v constants tower ht p x) := by
  unfold chosenP₀
  rw [AlgEquiv.coe_ringEquiv, AlgEquiv.trans_apply]

theorem chosenP₀_scalar (x : G) :
    chosenP₀ hn v constants tower ht p (algebraMap G Tc x) = (σ x, σ x) := by
  rw [chosenP₀_apply, AlgEquiv.commutes, AlgEquiv.commutes]
  rfl

theorem chosenP_scalar (β : Bool) (x : G) :
    chosenP hn v constants tower ht p β (algebraMap G Tc x) = (σ x, σ x) := by
  cases β
  · exact chosenP₀_scalar hn v constants tower ht p x
  · rw [chosenP_true, chosenP₀_scalar]

theorem chosenCrit_restrict (x : Aq) :
    chosenCrit hn v constants tower ht p ((mdl).restrict x) =
      (reeCriticalConstantModel v constants).symm (reeCriticalGaussianRestrict v n s (pkg) x) :=
  RingHom.congr_fun (originalReeChosenCriticalRestriction hn v constants tower ht p) x

theorem chosenP₀_restrict (x : Aq) :
    chosenP₀ hn v constants tower ht p ((mdl).restrict x) =
      reeCriticalGaussianRestrict v n s (pkg) x := by
  rw [chosenP₀_apply, chosenCrit_restrict, AlgEquiv.apply_symm_apply]

theorem chosenP₀_xi :
    chosenP₀ hn v constants tower ht p ((mdl).restrict (reeKummerXi n s)) =
      (σ (φ (C (reeSheetKummer hn v constants tower ht p false)) *
          (reeCriticalGaussianUnit v n s (pkg) : G)),
        σ (-(φ (C (reeSheetKummer hn v constants tower ht p false)) *
          (reeCriticalGaussianUnit v n s (pkg) : G)))) :=
  (chosenP₀_restrict hn v constants tower ht red p (reeKummerXi n s)).trans
    (reeCriticalGaussianRestrict_quadratic v n s (pkg))

theorem chosenP_xi (β : Bool) :
    chosenP hn v constants tower ht p β ((mdl).restrict (reeKummerXi n s)) =
      (σ (φ (C (reeSheetKummer hn v constants tower ht p β)) *
          (reeCriticalGaussianUnit v n s (pkg) : G)),
        σ (-(φ (C (reeSheetKummer hn v constants tower ht p β)) *
          (reeCriticalGaussianUnit v n s (pkg) : G)))) := by
  have h := chosenP₀_xi hn v constants tower ht red p
  cases β
  · exact h
  · rw [chosenP_true, h]
    have hk : reeSheetKummer hn v constants tower ht p true =
        -reeSheetKummer hn v constants tower ht p false := rfl
    rw [hk]
    simp only [map_neg, neg_mul, neg_neg]

theorem chosenP₀_Y :
    chosenP₀ hn v constants tower ht p ((mdl).restrict
        (localQuotientCurveY n s ⊗ₜ[L[X]] (1 : OriginalLocalFourierQuadraticAlgebra s))) =
      (gH + σ (φ (C (tower (originalEmbeddedCriticalOrdinate hn tower p))) +
          reeCriticalGaussianGauge v n s (pkg)),
        gH + σ (φ (C (tower (originalEmbeddedCriticalOrdinate hn tower p))) +
          reeCriticalGaussianGauge v n s (pkg))) :=
  (chosenP₀_restrict hn v constants tower ht red p _).trans
    (reeCriticalGaussianRestrict_cubic v n s (pkg))

theorem chosenP_Y (β : Bool) :
    chosenP hn v constants tower ht p β ((mdl).restrict
        (localQuotientCurveY n s ⊗ₜ[L[X]] (1 : OriginalLocalFourierQuadraticAlgebra s))) =
      (gH + σ (φ (C (tower (originalEmbeddedCriticalOrdinate hn tower p))) +
          reeCriticalGaussianGauge v n s (pkg)),
        gH + σ (φ (C (tower (originalEmbeddedCriticalOrdinate hn tower p))) +
          reeCriticalGaussianGauge v n s (pkg))) := by
  have h := chosenP₀_Y hn v constants tower ht red p
  cases β
  · exact h
  · rw [chosenP_true, h]

theorem chosenCrit_generic (d : CriticalResidue k) :
    letI : Algebra k[X] G := ((φ).comp (Polynomial.mapRingHom constants)).toAlgebra
    (mdl).generic (bR d) = (chosenCrit hn v constants tower ht p).symm ((1 : G) ⊗ₜ[k[X]] d) := by
  letI : Algebra k[X] (integralGauss v) := (integralGaussConstants v constants unit).toAlgebra
  letI : Algebra k[X] G := ((φ).comp (Polynomial.mapRingHom constants)).toAlgebra
  let inclusion : integralGauss v →ₐ[k[X]] G :=
    { toRingHom := (integralGauss v).subtype, commutes' := fun _ => rfl }
  change (chosenCrit hn v constants tower ht p).symm (Algebra.TensorProduct.map inclusion
    (AlgHom.id k[X] (CriticalResidue k)) ((1 : integralGauss v) ⊗ₜ[k[X]] d)) = _
  rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one]

theorem chosenP₀_generic (d : CriticalResidue k) :
    letI : Algebra k[X] G := ((φ).comp (Polynomial.mapRingHom constants)).toAlgebra
    chosenP₀ hn v constants tower ht p ((mdl).generic (bR d)) =
      reeCriticalConstantModel v constants ((1 : G) ⊗ₜ[k[X]] d) := by
  letI : Algebra k[X] G := ((φ).comp (Polynomial.mapRingHom constants)).toAlgebra
  rw [chosenP₀_apply, chosenCrit_generic hn v constants tower ht red p, AlgEquiv.apply_symm_apply]

/-! ## The four residue values (a hypothesis here, see the module docstring) -/

/-- The splitting on the four residues `(1, 0)`, `(0, 1)`, `(gen, 0)`, `(0, gen)`. Stated without
the tensor product, so that its kernel check is cheap; proved from the constant-model values in
`ReeSheetSplitSignedValues.lean`. -/
def ChosenResidueValues : Prop :=
  chosenP₀ hn v constants tower ht p ((mdl).generic (bR ((1, 0) : CriticalResidue k))) = (1, 0) ∧
  chosenP₀ hn v constants tower ht p ((mdl).generic (bR ((0, 1) : CriticalResidue k))) = (0, 1) ∧
  chosenP₀ hn v constants tower ht p
      ((mdl).generic (bR ((primeASGenerator 3 (X ^ 2 : k[X]), 0) : CriticalResidue k))) = (gH, 0) ∧
  chosenP₀ hn v constants tower ht p
      ((mdl).generic (bR ((0, primeASGenerator 3 (X ^ 2 : k[X])) : CriticalResidue k))) = (0, gH)

section Residue

variable {hn v constants tower ht red p}
variable (hval : ChosenResidueValues hn v constants tower ht red p)

include hval in
theorem chosenP_unit (β : Bool) :
    chosenP hn v constants tower ht p β ((mdl).generic (bR (splitUnit n k p β))) = (1, 0) := by
  cases β
  · exact hval.1
  · rw [chosenP_true]
    exact congrArg Prod.swap hval.2.1

include hval in
theorem chosenP_gen_self (β : Bool) :
    chosenP hn v constants tower ht p β ((mdl).generic (bR (splitGen n k p β))) = (gH, 0) := by
  cases β
  · exact hval.2.2.1
  · rw [chosenP_true]
    exact congrArg Prod.swap hval.2.2.2

include hval in
theorem chosenP_gen_other (β : Bool) :
    chosenP hn v constants tower ht p β ((mdl).generic (bR (splitGen n k p (!β)))) = (0, gH) := by
  cases β
  · exact hval.2.2.2
  · rw [chosenP_true]
    exact congrArg Prod.swap hval.2.2.1

end Residue

/-! ## The package unit and gauge -/

theorem chosen_unit_strict :
    ‖(reeCriticalGaussianUnit v n s (pkg) : G) - 1‖ < 1 := by
  letI : Algebra L[X] G := (coordinate v (cs (some p)) (rs (some p))).toAlgebra
  exact (pkg).unit_strict

theorem chosen_unit_sq :
    (reeCriticalGaussianUnit v n s (pkg) : G) ^ 2 =
      1 + φ (C (((rs (some p) : Lˣ) : L) / cs (some p))) * φ X := by
  letI : Algebra L[X] G := (coordinate v (cs (some p)) (rs (some p))).toAlgebra
  rw [← map_mul]
  exact (pkg).unit_equation

theorem chosen_gauge_strict : ‖reeCriticalGaussianGauge v n s (pkg)‖ < 1 := by
  letI : Algebra L[X] G := (coordinate v (cs (some p)) (rs (some p))).toAlgebra
  exact (pkg).gauge_strict

/-- **The split-chart inputs of the chosen critical chart `some p`, sheet `β`**, from the four
residue values. -/
def sheetSplitInputs_chosen [Infinite L] (hval : ChosenResidueValues hn v constants tower ht red p)
    (β : Bool) :
    SheetSplitInputs red (chosen (some p)) (reeSheetDataOf hn v constants tower ht p β) β where
  P := chosenP hn v constants tower ht p β
  hP := chosenP_scalar hn v constants tower ht p β
  hPe := chosenP_unit hval β
  hPp := chosenP_gen_self hval β
  hPn := chosenP_gen_other hval β
  ε := ((rs (some p) : Lˣ) : L) / cs (some p)
  hε := reeGeometry_scale_div_centre_lt_one hn v constants tower ht p
  hε0 := chosen_eps_ne_zero hn v constants tower ht p
  u := reeCriticalGaussianUnit v n s (pkg)
  hu := chosen_unit_strict hn v constants tower ht p
  hu2 := chosen_unit_sq hn v constants tower ht p
  gauge := reeCriticalGaussianGauge v n s (pkg)
  hgauge := chosen_gauge_strict hn v constants tower ht p
  hz := reeSheetKummer_ne_zero hn v constants tower ht p β
  hρ := reeSheetDataOf_rho hn v constants tower ht p β
  hξ := chosenP_xi hn v constants tower ht red p β
  hY := chosenP_Y hn v constants tower ht red p β
  hF0 := reeSheetDataOf_coeff_zero hn v constants tower ht p β
  hF' := reeSheetDataOf_degree_lt hn v constants tower ht p β

end Katz.ComponentModel

#print axioms Katz.ComponentModel.chosenP_xi
#print axioms Katz.ComponentModel.chosenP_unit
#print axioms Katz.ComponentModel.sheetSplitInputs_chosen
