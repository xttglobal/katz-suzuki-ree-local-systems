/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.OffMarkedChartSchemeUniformFiber
public import Ree.IntermediateFullDifferentialSupport
public import Ree.IntermediateQuotientFiniteFlat

/-! Every closed off-marked fiber of the original intermediate curve has
a single intrinsic index and exact degree q cubed plus one. -/
@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry TopologicalSpace

theorem reeIntermediateCurve_closed_fiber_finite (n : ℕ) (y : gluedBaseScheme n)
    (hy : y ≠ genericPoint (gluedBaseScheme n)) :
    Finite (ReeIntermediateClosedFiber n (reeIntermediateCurve n y)) := by
  rcases reeIntermediateNormalizationCharts_covered n y with ⟨Q, rfl⟩ | ⟨Q, rfl⟩
  · exact reeOrdinaryActualClosedFiber_finite n Q
      (Ladic.openChart_nonGeneric_prime_ne_bot (reeIntermediateNormalizationChart n) Q hy)
  · exact reeInverseActualClosedFiber_finite n Q
      (Ladic.openChart_nonGeneric_prime_ne_bot (reeIntermediateInverseNormalizationChart n) Q hy)

theorem reeIntermediateCurve_offMarked_fiber_uniform_index (n : ℕ) (y : gluedBaseScheme n)
    (hy : y ≠ genericPoint (gluedBaseScheme n))
    (hx : reeIntermediateCurve n y ≠ reeQuotientCurve n (markedPoint n))
    (z : ReeIntermediateClosedFiber n (reeIntermediateCurve n y)) :
    Ladic.schemeStalkRamificationIndex (reeIntermediateCurve n) z.val =
      Ladic.schemeStalkRamificationIndex (reeIntermediateCurve n) y := by
  rcases reeIntermediateNormalizationCharts_covered n y with ⟨Q, rfl⟩ | ⟨Q, rfl⟩
  · exact reeOrdinaryActualClosedFiber_uniform_index n Q
      (Ladic.openChart_nonGeneric_prime_ne_bot (reeIntermediateNormalizationChart n) Q hy) hx z
  · exact reeInverseActualClosedFiber_uniform_index n Q
      (Ladic.openChart_nonGeneric_prime_ne_bot (reeIntermediateInverseNormalizationChart n) Q hy) hx z

theorem reeIntermediateCurve_offMarked_fiber_card_mul_index (n : ℕ) (y : gluedBaseScheme n)
    (hy : y ≠ genericPoint (gluedBaseScheme n))
    (hx : reeIntermediateCurve n y ≠ reeQuotientCurve n (markedPoint n)) :
    Nat.card (ReeIntermediateClosedFiber n (reeIntermediateCurve n y)) *
      Ladic.schemeStalkRamificationIndex (reeIntermediateCurve n) y = q n ^ 3 + 1 := by
  rcases reeIntermediateNormalizationCharts_covered n y with ⟨Q, rfl⟩ | ⟨Q, rfl⟩
  · exact reeOrdinaryActualClosedFiber_card_mul_index n Q
      (Ladic.openChart_nonGeneric_prime_ne_bot (reeIntermediateNormalizationChart n) Q hy) hx
  · exact reeInverseActualClosedFiber_card_mul_index n Q
      (Ladic.openChart_nonGeneric_prime_ne_bot (reeIntermediateInverseNormalizationChart n) Q hy) hx

theorem reeIntermediateCurve_offMarked_fiber_card (n : ℕ) (y : gluedBaseScheme n)
    (hy : y ≠ genericPoint (gluedBaseScheme n))
    (hx : reeIntermediateCurve n y ≠ reeQuotientCurve n (markedPoint n)) :
    Nat.card (ReeIntermediateClosedFiber n (reeIntermediateCurve n y)) =
      (q n ^ 3 + 1) / Ladic.schemeStalkRamificationIndex (reeIntermediateCurve n) y := by
  rw [← reeIntermediateCurve_offMarked_fiber_card_mul_index n y hy hx]
  exact (Nat.mul_div_cancel _ (reeIntermediateCurve_nonGeneric_stalk_index_pos n y hy)).symm

theorem reeIntermediateCurve_offMarked_closed_fiber_profile (n : ℕ) (b : gluedBaseScheme n)
    (hb : b ≠ genericPoint (gluedBaseScheme n))
    (hx : b ≠ reeQuotientCurve n (markedPoint n)) :
    ∃ e : ℕ, 0 < e ∧ e.Coprime 3 ∧ e ∣ q n ^ 3 + 1 ∧
      Finite (ReeIntermediateClosedFiber n b) ∧
      (∀ z : ReeIntermediateClosedFiber n b,
        Ladic.schemeStalkRamificationIndex (reeIntermediateCurve n) z.val = e) ∧
      Nat.card (ReeIntermediateClosedFiber n b) * e = q n ^ 3 + 1 := by
  obtain ⟨y, rfl⟩ := (reeIntermediateCurve n).surjective b
  have hy : y ≠ genericPoint (gluedBaseScheme n) := fun he =>
    hb ((congrArg (reeIntermediateCurve n) he).trans (reeIntermediateCurve_genericPoint n))
  exact ⟨Ladic.schemeStalkRamificationIndex (reeIntermediateCurve n) y,
    reeIntermediateCurve_nonGeneric_stalk_index_pos n y hy,
    reeIntermediateOffMarked_stalk_index_coprime n y hy hx,
    reeIntermediateOffMarked_stalk_index_dvd n y hy hx,
    reeIntermediateCurve_closed_fiber_finite n y hy,
    reeIntermediateCurve_offMarked_fiber_uniform_index n y hy hx,
    reeIntermediateCurve_offMarked_fiber_card_mul_index n y hy hx⟩

end Ree.RationalEquationField
