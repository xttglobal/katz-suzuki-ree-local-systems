/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.RationalEquationGalois

@[expose] public section

/-! The discrete valuation ring of the rational equation field at the
chosen Laurent embedding. Its uniformizer is the rational expression
w6/w8. Identification with a marked smooth projective curve is separate. -/

namespace Ree.RationalEquationField

noncomputable def valuation (n : ℕ) :
    Valuation (embeddedField n) (LaurentTower.valuationRing n).ValueGroup :=
  (LaurentTower.valuation n).comap (embeddedField n).val.toRingHom

noncomputable def uniformizer (n : ℕ) : embeddedField n :=
  (CoordinateChange.auxiliary₈ n (coordinates n) /
    CoordinateChange.auxiliary₆ n (coordinates n))⁻¹

theorem uniformizer_coe (n : ℕ) :
    (uniformizer n : LaurentTower.Extension n) = LaurentTower.uniformizer n := rfl

theorem uniformizer_value_lt_one (n : ℕ) : valuation n (uniformizer n) < 1 :=
  LaurentTower.uniformizer_value_lt_one n

theorem valuation_valueGroup_eq_top (n : ℕ) :
    MonoidWithZeroHom.valueGroup (.ofClass (valuation n)) = ⊤ := by
  apply top_unique
  rw [← LaurentTower.valueGenerator_zpowers_eq_top n]
  apply Subgroup.zpowers_le.mpr
  apply MonoidWithZeroHom.mem_valueGroup
  exact ⟨uniformizer n, rfl⟩

instance valuation_discrete (n : ℕ) : (valuation n).IsRankOneDiscrete where
  exists_generator_lt_one' := ⟨LaurentTower.valueGenerator n,
    (LaurentTower.valueGenerator_zpowers_eq_top n).trans (valuation_valueGroup_eq_top n).symm,
    LaurentTower.uniformizer_value_lt_one n⟩

theorem uniformizer_isUniformizer (n : ℕ) : (valuation n).IsUniformizer (uniformizer n) := by
  have hh := LinearOrderedCommGroup.Subgroup.genLTOne_unique_of_zpowers_eq
    (show LaurentTower.valueGenerator n < 1 from LaurentTower.uniformizer_value_lt_one n)
    (Valuation.IsRankOneDiscrete.generator_lt_one (valuation n))
    ((LaurentTower.valueGenerator_zpowers_eq_top n).trans
      ((Valuation.IsRankOneDiscrete.generator_zpowers_eq_valueGroup (valuation n)).trans
        (valuation_valueGroup_eq_top n)).symm)
  exact congrArg Units.val hh

noncomputable def valuationRing (n : ℕ) : ValuationSubring (embeddedField n) :=
  (valuation n).valuationSubring

instance valuationRing_discrete (n : ℕ) : IsDiscreteValuationRing (valuationRing n) :=
  inferInstanceAs (IsDiscreteValuationRing (valuation n).valuationSubring)

theorem valuationRing_comap (n : ℕ) :
    valuationRing n = (LaurentTower.valuationRing n).comap (embeddedField n).val.toRingHom := by
  ext x
  exact (LaurentTower.valuationRing n).valuation_le_one_iff (x : LaurentTower.Extension n)

noncomputable def integralUniformizer (n : ℕ) : valuationRing n :=
  ⟨uniformizer n, (uniformizer_value_lt_one n).le⟩

theorem maximalIdeal_generated (n : ℕ) :
    IsLocalRing.maximalIdeal (valuationRing n) = Ideal.span {integralUniformizer n} :=
  (uniformizer_isUniformizer n).is_generator

/-- Every automorphism of the rational quotient extension fixes this valuation ring. -/
theorem automorphism_mem_valuationRing (n : ℕ)
    (σ : embeddedField n ≃ₐ[Base n] embeddedField n) (x : embeddedField n) :
    σ x ∈ valuationRing n ↔ x ∈ valuationRing n := by
  change LaurentTower.valuation n (σ x : LaurentTower.Extension n) ≤ 1 ↔
    LaurentTower.valuation n (x : LaurentTower.Extension n) ≤ 1
  rw [automorphism_preserves_valuation]

end Ree.RationalEquationField
