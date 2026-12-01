/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.IntermediateAtlasPointLength
public import Ladic.RationalReciprocalWronskian

/-! The local differential length is independent of the selected target
chart. This includes poles of the ordinary target coordinate. -/

@[expose] public noncomputable section
namespace Ree.RationalEquationField

theorem reeIntermediateAtlasWronskian_target_independent (n : ℕ) (s t : Bool)
    (c : LaurentTower.Constants n) :
    (Ladic.rationalWronskian (reeIntermediateAtlasCoordinate n s t)).rootMultiplicity c =
      (Ladic.rationalWronskian (reeIntermediateAtlasCoordinate n s false)).rootMultiplicity c := by
  cases t
  · rfl
  · rw [reeIntermediateAtlasCoordinate_reciprocal]
    exact Ladic.rationalWronskian_inv_rootMultiplicity _
      (reeIntermediateAtlasCoordinate_ne_zero n s false) c

theorem reeIntermediateAtlasPointKaehler_intrinsic_length (n : ℕ) (s t : Bool)
    (c : LaurentTower.Constants n)
    (hc : (reeIntermediateAtlasCoordinate n s t).denom.eval c ≠ 0) :
    Module.length
      (Ladic.rationalChartLocalRing (reeIntermediateAtlasCoordinate n s t).denom
        (reeIntermediateAtlasPoint n s t c hc))
      (Ladic.rationalChartLocalDifferentials (reeIntermediateAtlasCoordinate n s t).num
        (reeIntermediateAtlasCoordinate n s t).denom (reeIntermediateAtlasPoint n s t c hc)) =
        ((Ladic.rationalWronskian (reeIntermediateAtlasCoordinate n s false)).rootMultiplicity c : ℕ∞) := by
  rw [reeIntermediateAtlasPointKaehler_length, reeIntermediateAtlasWronskian_target_independent]

theorem reeIntermediateFinitePoint_length_exists (n : ℕ) (c : LaurentTower.Constants n) :
    ∃ t : Bool, ∃ hc : (reeIntermediateAtlasCoordinate n false t).denom.eval c ≠ 0,
      Module.length
        (Ladic.rationalChartLocalRing (reeIntermediateAtlasCoordinate n false t).denom
          (reeIntermediateAtlasPoint n false t c hc))
        (Ladic.rationalChartLocalDifferentials (reeIntermediateAtlasCoordinate n false t).num
          (reeIntermediateAtlasCoordinate n false t).denom
          (reeIntermediateAtlasPoint n false t c hc)) =
          ((reeIntermediateWronskian n).rootMultiplicity c : ℕ∞) := by
  obtain ⟨t, hc⟩ := reeIntermediateAtlas_coordinate_covered n false c
  exact ⟨t, hc, reeIntermediateAtlasPointKaehler_intrinsic_length n false t c hc⟩

end Ree.RationalEquationField
