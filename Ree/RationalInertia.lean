/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.RationalResidue
public import Ladic.InertiaCriterion

@[expose] public section

/-! The decomposition and inertia subgroups at the constructed rational
valuation are the whole rational quotient Galois group. -/

namespace Ree.RationalEquationField

open scoped Pointwise

noncomputable def integralAutomorphism (n : ℕ)
    (σ : embeddedField n ≃ₐ[Base n] embeddedField n) :
    valuationRing n ≃+* valuationRing n where
  toFun x := ⟨σ x, (automorphism_mem_valuationRing n σ x).mpr x.property⟩
  invFun x := ⟨σ.symm x, (automorphism_mem_valuationRing n σ.symm x).mpr x.property⟩
  left_inv x := Subtype.ext (σ.symm_apply_apply x)
  right_inv x := Subtype.ext (σ.apply_symm_apply x)
  map_mul' x y := Subtype.ext (map_mul σ (x : embeddedField n) (y : embeddedField n))
  map_add' x y := Subtype.ext (map_add σ (x : embeddedField n) (y : embeddedField n))

theorem automorphism_residue (n : ℕ)
    (σ : embeddedField n ≃ₐ[Base n] embeddedField n) (x : valuationRing n) :
    IsLocalRing.residue (valuationRing n) (integralAutomorphism n σ x) =
      IsLocalRing.residue (valuationRing n) x := by
  obtain ⟨a, ha⟩ := valuation_residue_exists n x x.property
  have hσa : σ (geometricConstants n a) = geometricConstants n a := σ.commutes _
  have hσ : valuation n (σ x - geometricConstants n a) < 1 := by
    rw [← hσa, ← map_sub]
    change LaurentTower.valuation n (σ (x - geometricConstants n a) : LaurentTower.Extension n) < 1
    rw [automorphism_preserves_valuation]
    exact ha
  have hdiff : valuation n (σ x - x) < 1 := by
    simpa only [sub_sub_sub_cancel_right] using (valuation n).map_sub_lt hσ ha
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]
  apply ((valuationRing n).valuation_lt_one_iff _).mpr
  exact (Valuation.isEquiv_iff_val_lt_one.mp
    (Valuation.isEquiv_valuation_valuationSubring (valuation n))).mp hdiff

theorem automorphism_residueEquiv_eq_refl (n : ℕ)
    (σ : embeddedField n ≃ₐ[Base n] embeddedField n) :
    IsLocalRing.ResidueField.mapEquiv (integralAutomorphism n σ) =
      RingEquiv.refl (IsLocalRing.ResidueField (valuationRing n)) := by
  apply RingEquiv.ext
  intro z
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective z
  exact automorphism_residue n σ x

theorem decompositionSubgroup_eq_top (n : ℕ) :
    (valuationRing n).decompositionSubgroup (Base n) = ⊤ := by
  apply top_unique
  intro σ _
  change σ • valuationRing n = valuationRing n
  ext x
  rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
  exact automorphism_mem_valuationRing n σ⁻¹ x

theorem inertiaSubgroup_eq_top (n : ℕ) :
    (valuationRing n).inertiaSubgroup (Base n) = ⊤ := by
  apply Ladic.inertiaSubgroup_eq_top_of_residue_fixed (Base n) (valuationRing n)
  intro σ x
  exact automorphism_residue n σ.val x

/-- The rational base parameter has exactly the previously established
local ramification power, expressed without a new valuation normalization. -/
theorem parameter_uniformizer_power (n : ℕ) :
    valuation n (algebraMap (Base n) (embeddedField n) RatFunc.X) =
      valuation n (uniformizer n) ^ (q n ^ 3 * (q n - 1)) := by
  change LaurentTower.valuation n (algebraMap (Base n) (LaurentTower.Extension n) RatFunc.X) = _
  rw [IsScalarTower.algebraMap_apply (Base n) (LaurentTower.Base n) (LaurentTower.Extension n)]
  have hp : algebraMap (Base n) (LaurentTower.Base n) RatFunc.X = LaurentTower.parameter n := by
    have hq := quotient_to_laurent n
    change algebraMap (Base n) (LaurentTower.Base n) ((RatFunc.X : Base n)⁻¹) = _ at hq
    rw [map_inv₀] at hq
    have hi := congrArg Inv.inv hq
    rw [inv_inv, LaurentTower.quotient_inverse] at hi
    exact hi
  rw [hp]
  exact LaurentTower.parameter_uniformizer_power n

end Ree.RationalEquationField
