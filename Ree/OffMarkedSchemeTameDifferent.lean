/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.AlgClosedPolynomialPoints
public import Ree.OffMarkedOrdinaryResiduePoint
public import Ree.OffMarkedInverseResiduePoint
public import Ree.NormalizationBothChartsCover
public import Ree.IntermediateInverseNormalizationStalkRamification
public import Ree.IntermediateGlobalDifferentIdealSheafLength

/-! Off the marked quotient fiber the original intermediate scheme stalk
index is tame, and its differential length is index minus one. Every
chart, coordinate, prime lift and field-valued point is constructed. -/
@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry TopologicalSpace

theorem baseCoordinateChart_nonGeneric_point (n : ℕ) (y : gluedBaseScheme n)
    (hy : y ≠ genericPoint (gluedBaseScheme n)) :
    ∃ s : Bool, ∃ c : LaurentTower.Constants n,
      baseCoordinateChart n s ⟨Ladic.polynomialPointIdeal c, inferInstance⟩ = y := by
  obtain ⟨s, P, hP⟩ := baseCoordinateChart_covered n y
  have hne := Ladic.openChart_nonGeneric_prime_ne_bot (baseCoordinateChart n s) P
    (hP.trans_ne hy)
  obtain ⟨c, hc⟩ := Ladic.polynomialPrime_eq_point P.asIdeal hne
  refine ⟨s, c, ?_⟩
  have he : P = ⟨Ladic.polynomialPointIdeal c, inferInstance⟩ := PrimeSpectrum.ext hc
  exact (congrArg (fun Q => baseCoordinateChart n s Q) he).symm.trans hP

theorem reeIntermediateOffMarked_stalk_index_coprime (n : ℕ) (y : gluedBaseScheme n)
    (hy : y ≠ genericPoint (gluedBaseScheme n))
    (hx : reeIntermediateCurve n y ≠ reeQuotientCurve n (markedPoint n)) :
    (Ladic.schemeStalkRamificationIndex (reeIntermediateCurve n) y).Coprime 3 := by
  rcases reeIntermediateNormalizationCharts_covered n y with ⟨Q, rfl⟩ | ⟨Q, rfl⟩
  · rw [reeIntermediateNormalization_stalk_ramification]
    exact reeOrdinaryOffMarked_ramification_coprime n Q
      (Ladic.openChart_nonGeneric_prime_ne_bot (reeIntermediateNormalizationChart n) Q hy) hx
  · rw [reeIntermediateInverseNormalization_stalk_ramification]
    exact reeInverseOffMarked_ramification_coprime n Q
      (Ladic.openChart_nonGeneric_prime_ne_bot (reeIntermediateInverseNormalizationChart n) Q hy) hx

theorem reeIntermediateOffMarked_stalk_index_dvd (n : ℕ) (y : gluedBaseScheme n)
    (hy : y ≠ genericPoint (gluedBaseScheme n))
    (hx : reeIntermediateCurve n y ≠ reeQuotientCurve n (markedPoint n)) :
    Ladic.schemeStalkRamificationIndex (reeIntermediateCurve n) y ∣ q n ^ 3 + 1 := by
  rcases reeIntermediateNormalizationCharts_covered n y with ⟨Q, rfl⟩ | ⟨Q, rfl⟩
  · rw [reeIntermediateNormalization_stalk_ramification]
    exact reeOrdinaryOffMarked_ramification_dvd n Q
      (Ladic.openChart_nonGeneric_prime_ne_bot (reeIntermediateNormalizationChart n) Q hy) hx
  · rw [reeIntermediateInverseNormalization_stalk_ramification]
    exact reeInverseOffMarked_ramification_dvd n Q
      (Ladic.openChart_nonGeneric_prime_ne_bot (reeIntermediateInverseNormalizationChart n) Q hy) hx

theorem reeIntermediateOffMarked_stalk_different_length (n : ℕ) (y : gluedBaseScheme n)
    (hy : y ≠ genericPoint (gluedBaseScheme n))
    (hx : reeIntermediateCurve n y ≠ reeQuotientCurve n (markedPoint n)) :
    Ladic.schemeStalkDifferentialLength (reeIntermediateCurve n) y =
      ((Ladic.schemeStalkRamificationIndex (reeIntermediateCurve n) y - 1 : ℕ) : ℕ∞) := by
  obtain ⟨s, c, rfl⟩ := baseCoordinateChart_nonGeneric_point n y hy
  obtain ⟨t, hc⟩ := reeIntermediateAtlas_coordinate_covered n s c
  have he := reeIntermediateOffMarked_stalk_index_coprime n
    (baseCoordinateChart n s ⟨Ladic.polynomialPointIdeal c, inferInstance⟩) hy hx
  rw [reeIntermediateCurve_stalk_ramification_atlas n s t c hc] at he ⊢
  apply reeIntermediateCurve_stalk_length_tame n s t c hc
  exact (Nat.prime_three.coprime_iff_not_dvd).mp (Nat.coprime_comm.mp he)

theorem reeIntermediateOffMarked_different_ideal_sheaf_length (n : ℕ)
    (y : gluedBaseScheme n) (hy : y ≠ genericPoint (gluedBaseScheme n))
    (hx : reeIntermediateCurve n y ≠ reeQuotientCurve n (markedPoint n)) :
    reeIntermediateDifferentIdealSheafLength n y =
      ((Ladic.schemeStalkRamificationIndex (reeIntermediateCurve n) y - 1 : ℕ) : ℕ∞) :=
  (reeIntermediateDifferentIdealSheafLength_eq_native n y).trans
    ((reeIntermediateNativeDifferentLength_eq_stalk n y).trans
      (reeIntermediateOffMarked_stalk_different_length n y hy hx))

theorem reeIntermediateCurve_nonGeneric_stalk_index_pos (n : ℕ) (y : gluedBaseScheme n)
    (hy : y ≠ genericPoint (gluedBaseScheme n)) :
    0 < Ladic.schemeStalkRamificationIndex (reeIntermediateCurve n) y := by
  obtain ⟨s, c, rfl⟩ := baseCoordinateChart_nonGeneric_point n y hy
  obtain ⟨t, hc⟩ := reeIntermediateAtlas_coordinate_covered n s c
  rw [reeIntermediateCurve_stalk_ramification_atlas n s t c hc]
  exact reeIntermediateAtlasRamificationIndex_pos n s t c hc

theorem reeIntermediateOffMarked_stalk_length_zero_iff_index_one (n : ℕ)
    (y : gluedBaseScheme n) (hy : y ≠ genericPoint (gluedBaseScheme n))
    (hx : reeIntermediateCurve n y ≠ reeQuotientCurve n (markedPoint n)) :
    Ladic.schemeStalkDifferentialLength (reeIntermediateCurve n) y = 0 ↔
      Ladic.schemeStalkRamificationIndex (reeIntermediateCurve n) y = 1 := by
  rw [reeIntermediateOffMarked_stalk_different_length n y hy hx]
  have hp := reeIntermediateCurve_nonGeneric_stalk_index_pos n y hy
  constructor
  · intro h
    have hz : Ladic.schemeStalkRamificationIndex (reeIntermediateCurve n) y - 1 = 0 :=
      Nat.cast_injective (R := ℕ∞) h
    omega
  · intro h
    rw [h]
    rfl

end Ree.RationalEquationField
