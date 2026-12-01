/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.LaurentPowerBasis
public import Ladic.ValuationPowerResidue
public import Ladic.LaurentResidueApproximation

@[expose] public section

/-! The residue field of the constructed Ree Laurent field is its
geometric coefficient field. The full power basis supplies a base-field
representative, whose Laurent constant coefficient gives the residue. -/

namespace Ree.LaurentTower

noncomputable def geometricConstants (n : ℕ) : Constants n →+* Extension n :=
  (algebraMap (Base n) (Extension n)).comp HahnSeries.C

theorem geometricConstants_integral (n : ℕ) (a : Constants n) :
    valuation n (geometricConstants n a) ≤ 1 :=
  (Valuation.HasExtension.val_map_le_one_iff (baseValuation n) (valuation n) _).mpr
    (Ladic.laurent_constant_le_one a)

theorem valuation_residue_exists (n : ℕ) (x : Extension n) (hx : valuation n x ≤ 1) :
    ∃ a : Constants n, valuation n (x - geometricConstants n a) < 1 := by
  obtain ⟨b, hb, hxb⟩ := Ladic.valuation_powerBasis_approx_base (valuation n) (fullPole n)
    (q n ^ 3 * (q n - 1)) (fullPole_value_gt_one n) (base_value_fullPole n)
    (full_degree n).symm x hx
  have hb' : baseValuation n b ≤ 1 :=
    (Valuation.HasExtension.val_map_le_one_iff (baseValuation n) (valuation n) b).mp hb
  obtain ⟨a, ha⟩ := Ladic.laurent_residue_approx b hb'
  refine ⟨a, ?_⟩
  have hba : valuation n (algebraMap (Base n) (Extension n) b - geometricConstants n a) < 1 := by
    change valuation n (algebraMap (Base n) (Extension n) b -
      algebraMap (Base n) (Extension n) (HahnSeries.C a)) < 1
    rw [← map_sub]
    exact (Valuation.HasExtension.val_map_lt_one_iff (baseValuation n) (valuation n) _).mpr ha
  simpa only [sub_add_sub_cancel] using (valuation n).map_add_lt hxb hba

noncomputable def constantIntegralMap (n : ℕ) : Constants n →+* valuationRing n :=
  (geometricConstants n).codRestrict (valuationRing n).toSubring (fun a =>
    ((valuationRing n).valuation_le_one_iff _).mp (geometricConstants_integral n a))

noncomputable def residueMap (n : ℕ) : Constants n →+* IsLocalRing.ResidueField (valuationRing n) :=
  (IsLocalRing.residue (valuationRing n)).comp (constantIntegralMap n)

theorem residueMap_surjective (n : ℕ) : Function.Surjective (residueMap n) := by
  intro z
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective z
  obtain ⟨a, ha⟩ := valuation_residue_exists n x ((valuationRing n).valuation_le_one x)
  refine ⟨a, ?_⟩
  change IsLocalRing.residue (valuationRing n) (constantIntegralMap n a) =
    IsLocalRing.residue (valuationRing n) x
  symm
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]
  exact ((valuationRing n).valuation_lt_one_iff _).mpr ha

/-- An isomorphism to the quotient residue field, induced by constants. -/
noncomputable def residueEquiv (n : ℕ) : Constants n ≃+* IsLocalRing.ResidueField (valuationRing n) :=
  RingEquiv.ofBijective (residueMap n) ⟨(residueMap n).injective, residueMap_surjective n⟩

end Ree.LaurentTower
