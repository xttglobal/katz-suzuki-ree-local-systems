/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.OriginalOrbitBranchCompletedLaurentField

/-! The completed original branch coordinate identifies the valued
fields. Its integral elements are exactly the images of power series. -/
noncomputable section
namespace Ree.RationalEquationField
open scoped LaurentSeries RatFunc WithZero
set_option autoImplicit false

theorem originalOrbitBranchCompletedLaurentAlgEquiv_powerSeries {n : ℕ} (hn : 1 ≤ n)
    (p : PowerSeries (LaurentTower.Constants n)) :
    originalOrbitBranchCompletedLaurentAlgEquiv hn
      (algebraMap (PowerSeries (LaurentTower.Constants n))
        (LaurentSeries (LaurentTower.Constants n)) p) =
      (originalOrbitBranchPowerSeriesRingEquiv hn p).val :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap
    (K := LaurentSeries (LaurentTower.Constants n)) (L := LaurentTower.Base n)
    (originalOrbitBranchPowerSeriesRingEquiv hn) p

theorem originalOrbitBranchCompletedLaurentAlgEquiv_integral_iff {n : ℕ} (hn : 1 ≤ n)
    (x : LaurentSeries (LaurentTower.Constants n)) :
    LaurentTower.baseValuation n (originalOrbitBranchCompletedLaurentAlgEquiv hn x) ≤ 1 ↔
      (Valued.v : Valuation (LaurentSeries (LaurentTower.Constants n)) ℤᵐ⁰) x ≤ 1 := by
  constructor
  · intro hx
    let y : (LaurentTower.baseValuation n).valuationSubring :=
      ⟨originalOrbitBranchCompletedLaurentAlgEquiv hn x, hx⟩
    let p := (originalOrbitBranchPowerSeriesRingEquiv hn).symm y
    have hp : originalOrbitBranchCompletedLaurentAlgEquiv hn
        (algebraMap (PowerSeries (LaurentTower.Constants n))
          (LaurentSeries (LaurentTower.Constants n)) p) =
        originalOrbitBranchCompletedLaurentAlgEquiv hn x := by
      rw [originalOrbitBranchCompletedLaurentAlgEquiv_powerSeries]
      exact congrArg Subtype.val ((originalOrbitBranchPowerSeriesRingEquiv hn).apply_symm_apply y)
    have he := (originalOrbitBranchCompletedLaurentAlgEquiv hn).injective hp
    rw [← he]
    exact (LaurentSeries.val_le_one_iff_eq_coe (LaurentTower.Constants n) _).mpr ⟨p, rfl⟩
  · intro hx
    obtain ⟨p, hp⟩ := (LaurentSeries.val_le_one_iff_eq_coe (LaurentTower.Constants n) x).mp hx
    rw [← hp]
    have he := originalOrbitBranchCompletedLaurentAlgEquiv_powerSeries hn p
    change originalOrbitBranchCompletedLaurentAlgEquiv hn
      (p : LaurentSeries (LaurentTower.Constants n)) =
      (originalOrbitBranchPowerSeriesRingEquiv hn p).val at he
    rw [he]
    exact (originalOrbitBranchPowerSeriesRingEquiv hn p).property

theorem originalOrbitBranchCompletedLaurentAlgEquiv_valuationIsEquiv {n : ℕ} (hn : 1 ≤ n) :
    (Valued.v : Valuation (LaurentSeries (LaurentTower.Constants n)) ℤᵐ⁰).IsEquiv
      ((LaurentTower.baseValuation n).comap
        (originalOrbitBranchCompletedLaurentAlgEquiv hn).toRingHom) := by
  apply Valuation.isEquiv_of_val_le_one
  intro x
  exact (originalOrbitBranchCompletedLaurentAlgEquiv_integral_iff hn x).symm

end Ree.RationalEquationField
