/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.IntermediateNativeDifferentStalkLength
public import Ree.NormalizationBothChartsCover
public import Ree.IntermediateSchemeStalkLength

/-! Different quotient lengths define a chart-independent function on the
original intermediate curve. It equals the scheme stalk differential
length and has the exact rational degree budget 2q^3. This is a length
comparison, not a construction of the global ideal sheaf or Cartier
different divisor. -/

@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

def reeIntermediateNativeDifferentLength (n : ℕ) (z : gluedBaseScheme n) : ℕ∞ :=
  if h : ∃ Q, reeIntermediateNormalizationChart n Q = z then
    Ladic.localizedDifferentLength (reeQuotientPolynomialRing n)
      (reeIntermediateNormalization n) h.choose.asIdeal
  else
    let hi := (reeIntermediateNormalizationCharts_covered n z).resolve_left h
    Ladic.localizedDifferentLength (reeQuotientInversePolynomialRing n)
      (reeIntermediateInverseNormalization n) hi.choose.asIdeal

theorem reeIntermediateNativeDifferentLength_eq_stalk (n : ℕ) (z : gluedBaseScheme n) :
    reeIntermediateNativeDifferentLength n z =
      Ladic.schemeStalkDifferentialLength (reeIntermediateCurve n) z := by
  unfold reeIntermediateNativeDifferentLength
  split
  · rename_i h
    exact (reeIntermediateNormalization_stalk_different_length n h.choose).symm.trans
      (congrArg (Ladic.schemeStalkDifferentialLength (reeIntermediateCurve n)) h.choose_spec)
  · rename_i h
    let hi := (reeIntermediateNormalizationCharts_covered n z).resolve_left h
    exact (reeIntermediateInverseNormalization_stalk_different_length n hi.choose).symm.trans
      (congrArg (Ladic.schemeStalkDifferentialLength (reeIntermediateCurve n)) hi.choose_spec)

theorem reeIntermediateNativeDifferentLength_ordinary (n : ℕ)
    (Q : PrimeSpectrum (reeIntermediateNormalization n)) :
    reeIntermediateNativeDifferentLength n (reeIntermediateNormalizationChart n Q) =
      Ladic.localizedDifferentLength (reeQuotientPolynomialRing n)
        (reeIntermediateNormalization n) Q.asIdeal :=
  (reeIntermediateNativeDifferentLength_eq_stalk n _).trans
    (reeIntermediateNormalization_stalk_different_length n Q)

theorem reeIntermediateNativeDifferentLength_inverse (n : ℕ)
    (Q : PrimeSpectrum (reeIntermediateInverseNormalization n)) :
    reeIntermediateNativeDifferentLength n (reeIntermediateInverseNormalizationChart n Q) =
      Ladic.localizedDifferentLength (reeQuotientInversePolynomialRing n)
        (reeIntermediateInverseNormalization n) Q.asIdeal :=
  (reeIntermediateNativeDifferentLength_eq_stalk n _).trans
    (reeIntermediateInverseNormalization_stalk_different_length n Q)

theorem reeIntermediateNativeDifferentLength_finite (n : ℕ) (c : LaurentTower.Constants n) :
    reeIntermediateNativeDifferentLength n
      (baseCoordinateChart n false ⟨Ladic.polynomialPointIdeal c, inferInstance⟩) =
        ((reeIntermediateWronskian n).rootMultiplicity c : ℕ∞) :=
  (reeIntermediateNativeDifferentLength_eq_stalk n _).trans
    (reeIntermediateCurve_stalk_length_finite n c)

theorem reeIntermediateNativeDifferentLength_infinity (n : ℕ) :
    reeIntermediateNativeDifferentLength n
      (baseCoordinateChart n true ⟨Ladic.polynomialPointIdeal (0 : LaurentTower.Constants n), inferInstance⟩) =
        (reeIntermediateInfinityOrder n : ℕ∞) :=
  (reeIntermediateNativeDifferentLength_eq_stalk n _).trans
    (reeIntermediateCurve_stalk_length_infinity n)

theorem reeIntermediateNativeDifferentLength_zero_off_support (n : ℕ)
    (c : LaurentTower.Constants n) (hc : c ∉ (reeIntermediateWronskian n).roots.toFinset) :
    reeIntermediateNativeDifferentLength n
      (baseCoordinateChart n false ⟨Ladic.polynomialPointIdeal c, inferInstance⟩) = 0 :=
  (reeIntermediateNativeDifferentLength_eq_stalk n _).trans
    (reeIntermediateCurve_stalk_length_zero_off_support n c hc)

theorem reeIntermediateNativeDifferentLength_total (n : ℕ) :
    (∑ c ∈ (reeIntermediateWronskian n).roots.toFinset,
      reeIntermediateNativeDifferentLength n
        (baseCoordinateChart n false ⟨Ladic.polynomialPointIdeal c, inferInstance⟩)) +
      reeIntermediateNativeDifferentLength n
        (baseCoordinateChart n true
          ⟨Ladic.polynomialPointIdeal (0 : LaurentTower.Constants n), inferInstance⟩) =
      (2*q n^3 : ℕ) := by
  simp only [reeIntermediateNativeDifferentLength_eq_stalk]
  exact reeIntermediateCurve_stalk_length_total n

end Ree.RationalEquationField
