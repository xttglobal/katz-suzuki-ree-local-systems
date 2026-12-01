/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.RationalValuationRing
public import Ree.LaurentResidue

@[expose] public section

/-! The rational valuation ring has the geometric constants as its
residue field. The proof transfers the Laurent approximation. -/

namespace Ree.RationalEquationField

noncomputable def geometricConstants (n : ℕ) :
    LaurentTower.Constants n →+* embeddedField n :=
  (algebraMap (Base n) (embeddedField n)).comp
    (algebraMap (LaurentTower.Constants n) (Base n))

theorem geometricConstants_coe (n : ℕ) (a : LaurentTower.Constants n) :
    (geometricConstants n a : LaurentTower.Extension n) = LaurentTower.geometricConstants n a := by
  change algebraMap (Base n) (LaurentTower.Extension n)
    (algebraMap (LaurentTower.Constants n) (Base n) a) = _
  rw [IsScalarTower.algebraMap_apply (Base n) (LaurentTower.Base n) (LaurentTower.Extension n)]
  apply congrArg (algebraMap (LaurentTower.Base n) (LaurentTower.Extension n))
  rw [IsScalarTower.algebraMap_apply (LaurentTower.Constants n)
    (Polynomial (LaurentTower.Constants n)) (Base n),
    ← IsScalarTower.algebraMap_apply (Polynomial (LaurentTower.Constants n))
      (Base n) (LaurentTower.Base n)]
  simp

theorem geometricConstants_integral (n : ℕ) (a : LaurentTower.Constants n) :
    valuation n (geometricConstants n a) ≤ 1 := by
  change LaurentTower.valuation n (geometricConstants n a : LaurentTower.Extension n) ≤ 1
  rw [geometricConstants_coe]
  exact LaurentTower.geometricConstants_integral n a

theorem valuation_residue_exists (n : ℕ) (x : embeddedField n) (hx : valuation n x ≤ 1) :
    ∃ a : LaurentTower.Constants n, valuation n (x - geometricConstants n a) < 1 := by
  obtain ⟨a, ha⟩ := LaurentTower.valuation_residue_exists n x hx
  refine ⟨a, ?_⟩
  change LaurentTower.valuation n
    ((x : LaurentTower.Extension n) - (geometricConstants n a : LaurentTower.Extension n)) < 1
  rwa [geometricConstants_coe]

noncomputable def constantIntegralMap (n : ℕ) : LaurentTower.Constants n →+* valuationRing n :=
  (geometricConstants n).codRestrict (valuationRing n).toSubring
    (fun a => geometricConstants_integral n a)

noncomputable def residueMap (n : ℕ) :
    LaurentTower.Constants n →+* IsLocalRing.ResidueField (valuationRing n) :=
  (IsLocalRing.residue (valuationRing n)).comp (constantIntegralMap n)

theorem residueMap_surjective (n : ℕ) : Function.Surjective (residueMap n) := by
  intro z
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective z
  obtain ⟨a, ha⟩ := valuation_residue_exists n x x.property
  refine ⟨a, ?_⟩
  change IsLocalRing.residue (valuationRing n) (constantIntegralMap n a) =
    IsLocalRing.residue (valuationRing n) x
  symm
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]
  apply ((valuationRing n).valuation_lt_one_iff _).mpr
  exact (Valuation.isEquiv_iff_val_lt_one.mp
    (Valuation.isEquiv_valuation_valuationSubring (valuation n))).mp ha

noncomputable def residueEquiv (n : ℕ) :
    LaurentTower.Constants n ≃+* IsLocalRing.ResidueField (valuationRing n) :=
  RingEquiv.ofBijective (residueMap n) ⟨(residueMap n).injective, residueMap_surjective n⟩

end Ree.RationalEquationField
