/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.OriginalOrbitBranchPowerSeriesCoefficients
import Mathlib.RingTheory.Localization.FractionRing

/-! The completed marked coordinate gives a field isomorphism over the same
geometric constants and retains the reciprocal variable. -/
noncomputable section
namespace Ree.RationalEquationField
open scoped LaurentSeries RatFunc
set_option autoImplicit false

def originalOrbitBranchCompletedLaurentRingEquiv {n : ℕ} (hn : 1 ≤ n) :
    LaurentSeries (LaurentTower.Constants n) ≃+* LaurentTower.Base n :=
  IsFractionRing.ringEquivOfRingEquiv (originalOrbitBranchPowerSeriesRingEquiv hn)

theorem originalOrbitBranchCompletedLaurentRingEquiv_constant {n : ℕ} (hn : 1 ≤ n)
    (c : LaurentTower.Constants n) :
    originalOrbitBranchCompletedLaurentRingEquiv hn
      (algebraMap (LaurentTower.Constants n) (LaurentSeries (LaurentTower.Constants n)) c) =
      algebraMap (LaurentTower.Constants n) (LaurentTower.Base n) c := by
  change IsFractionRing.ringEquivOfRingEquiv (originalOrbitBranchPowerSeriesRingEquiv hn)
    (algebraMap (PowerSeries (LaurentTower.Constants n))
      (LaurentSeries (LaurentTower.Constants n)) (PowerSeries.C c)) = _
  rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap]
  exact originalOrbitBranchPowerSeriesRingEquiv_C hn c

def originalOrbitBranchCompletedLaurentAlgEquiv {n : ℕ} (hn : 1 ≤ n) :
    LaurentSeries (LaurentTower.Constants n) ≃ₐ[LaurentTower.Constants n] LaurentTower.Base n :=
  { originalOrbitBranchCompletedLaurentRingEquiv hn with
    commutes' := originalOrbitBranchCompletedLaurentRingEquiv_constant hn }

theorem originalOrbitBranchCompletedLaurentAlgEquiv_X {n : ℕ} (hn : 1 ≤ n) :
    originalOrbitBranchCompletedLaurentAlgEquiv hn
      (HahnSeries.single (1 : ℤ) (1 : LaurentTower.Constants n)) =
      (originalBranchLaurentParameter hn)⁻¹ := by
  have h := IsFractionRing.ringEquivOfRingEquiv_algebraMap
    (K := LaurentSeries (LaurentTower.Constants n)) (L := LaurentTower.Base n)
    (originalOrbitBranchPowerSeriesRingEquiv hn)
    (PowerSeries.X : PowerSeries (LaurentTower.Constants n))
  change originalOrbitBranchCompletedLaurentAlgEquiv hn
    ((PowerSeries.X : PowerSeries (LaurentTower.Constants n)) :
      LaurentSeries (LaurentTower.Constants n)) =
    (originalOrbitBranchPowerSeriesRingEquiv hn PowerSeries.X).val at h
  rw [PowerSeries.coe_X] at h
  exact h.trans (originalOrbitBranchPowerSeriesRingEquiv_X hn)

theorem originalOrbitBranchCompletedLaurentAlgEquiv_negativeInverse {n : ℕ} (hn : 1 ≤ n) :
    originalOrbitBranchCompletedLaurentAlgEquiv hn
      (-(HahnSeries.single (1 : ℤ) (1 : LaurentTower.Constants n))⁻¹) =
      -(originalBranchLaurentParameter hn) := by
  rw [map_neg, map_inv₀, originalOrbitBranchCompletedLaurentAlgEquiv_X, inv_inv]

end Ree.RationalEquationField
