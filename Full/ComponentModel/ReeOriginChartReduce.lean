/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.ComponentModel.ReeOriginChartRing
import Full.ComponentModel.ResidueIdentify

/-! # The origin chart ring: ingredients of its reduction

For a residue identification `e : κ(O) ≃ k` compatible with `constants`
(`constants x ≡ e⁻¹ x`): the Gauss section reduction sends an integral constant `o` to
`C (e (residue o))` (`reduce_coefficient`); `F̄₀ = Z²` read through `e` (`originPhase_square`);
and the affine reduction `originAffineReduction = asAffineBaseChangeTo e` (`Z ↦ Z`, `W ↦ W`).
The reduction of the origin chart, `asAffineBaseChangeTo e` followed by
`originResidueGaussianEquiv⁻¹`, is `originChart_reduce` (`ReeOriginChart.lean`).
-/
noncomputable section
namespace Ree.ComponentModel.OriginChart
open Polynomial Ladic CategoryTheory AlgebraicGeometry Katz.GaussChartSpecialization
  Katz.ComponentModel Ree.LaurentTower Ree.InfinityChart Ree
open scoped TensorProduct
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option quotPrecheck false
set_option hygiene false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000

local instance originReduceFactThree : Fact (Nat.Prime 3) := ⟨by decide⟩

/-! ## Reduction of integral constants -/

section Coef
variable {L k : Type} [Field L] [Field k] (v : Valuation L NNReal) (constants : k →+* L)
  (unit : ∀ x : k, x ≠ 0 → v (constants x) = 1) (red : GaussSectionReduction v constants unit)
  (e : IsLocalRing.ResidueField v.valuationSubring ≃+* k)
  (he : ∀ x : k, ∃ hx : constants x ∈ v.valuationSubring,
    IsLocalRing.residue v.valuationSubring ⟨constants x, hx⟩ = e.symm x)

include he in
theorem reduce_coefficient (o : v.valuationSubring) :
    red.reduce (integralGaussCoefficient v o) = C (residueMap e o) := by
  set c := residueMap e o
  obtain ⟨hx, hres⟩ := he c
  have hsmall : v ((o : L) - constants c) < 1 := by
    have hm : o - ⟨constants c, hx⟩ ∈ IsLocalRing.maximalIdeal v.valuationSubring := by
      apply (IsLocalRing.residue_eq_zero_iff _).mp
      rw [RingHom.map_sub, hres, sub_eq_zero]
      change IsLocalRing.residue v.valuationSubring o =
        e.symm (e (IsLocalRing.residue v.valuationSubring o))
      rw [RingEquiv.symm_apply_apply]
    exact (mem_maximalIdeal_iff v _).mp hm
  have hk : integralGaussCoefficient v o - integralGaussConstants v constants unit (C c) ∈
      RingHom.ker red.reduce := by
    rw [red.kernel]
    change ‖polynomialUnitGaussEmbedding v (C (o : L)) -
      polynomialUnitGaussEmbedding v ((C c).map constants)‖ < 1
    rw [Polynomial.map_C, ← RingHom.map_sub, ← C_sub]
    apply polynomialUnitGaussEmbedding_strict
    intro i
    rw [coeff_C]
    split_ifs
    · exact hsmall
    · rw [Valuation.map_zero]; exact zero_lt_one
  rw [RingHom.mem_ker, RingHom.map_sub, sub_eq_zero] at hk
  rw [hk]
  exact RingHom.congr_fun red.fixesSection (C c)

end Coef

section Phase
variable {L k : Type} [Field L] [CharP L 3] [Field k] [CharP k 3]
variable (v : Valuation L NNReal) (n : ℕ) (sv : Lˣ) (hvs : 1 < v (sv : L))
  (e : IsLocalRing.ResidueField v.valuationSubring ≃+* k)

local notation "s" => (sv : L)
local notation "O" => v.valuationSubring
local notation "F₀" => originModelPhaseO v n s sv.ne_zero hvs

/-- `F̄₀ = Z²` read through `e`. -/
theorem originPhase_square : Polynomial.map (residueMap e) F₀ = X ^ 2 :=
  residueMap_square e F₀ (originModelPhaseO_reduce v n s sv.ne_zero hvs)

/-- The affine reduction `O[Z][W]/(W³ − W − F₀) → k[Z][W]/(W³ − W − Z²)`. -/
abbrev originAffineReduction : asAffineRing O 3 F₀ →+* asAffineRing k 3 (X ^ 2 : k[X]) :=
  asAffineBaseChangeTo e 3 F₀ (X ^ 2) (originPhase_square v n sv hvs e)

end Phase

end Ree.ComponentModel.OriginChart

#print axioms Ree.ComponentModel.OriginChart.reduce_coefficient
#print axioms Ree.ComponentModel.OriginChart.originPhase_square
