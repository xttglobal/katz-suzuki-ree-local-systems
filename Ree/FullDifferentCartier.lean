/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.FullGlobalDifferentIdealSheafLength
public import Ladic.DedekindDifferentCartier

/-! The full trace-dual different on the original source is an effective
Cartier divisor. Its closed immersion, stalk ideals, coefficients and
total use the original full quotient, for every n. -/
@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance 10] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra

theorem reeFullDifferentIdealSheaf_locallyRegular (n : ℕ) :
    Ladic.IsLocallyPrincipalRegularIdealSheaf (reeFullDifferentIdealSheaf n) := by
  intro x
  rcases reeQuotientNormalizationCharts_covered n x with ⟨P, rfl⟩ | ⟨P, rfl⟩
  · exact Ladic.nativeDifferent_regularOnChart
      (A := reeQuotientPolynomialRing n) (B := reeQuotientNormalization n)
      (reeFullDifferentIdealSheaf n) (reeQuotientNormalizationChart n)
      (reeFullDifferentIdealSheaf_ordinary n) P
  · exact Ladic.nativeDifferent_regularOnChart
      (A := reeQuotientInversePolynomialRing n) (B := reeQuotientInverseNormalization n)
      (reeFullDifferentIdealSheaf n) (reeQuotientInverseNormalizationChart n)
      (reeFullDifferentIdealSheaf_inverse n) P

def reeFullDifferentCartierDivisor (n : ℕ) :
    Ladic.EffectiveCartierDivisorData (gluedScheme n) :=
  ⟨reeFullDifferentIdealSheaf n, reeFullDifferentIdealSheaf_locallyRegular n⟩

theorem reeFullDifferentCartierDivisor_idealSheaf (n : ℕ) :
    (reeFullDifferentCartierDivisor n).idealSheaf = reeFullDifferentIdealSheaf n := rfl

theorem reeFullDifferentCartierDivisor_stalk (n : ℕ) (x : gluedScheme n) :
    Ladic.idealSheafStalk (reeFullDifferentCartierDivisor n).idealSheaf x =
      Ladic.schemeStalkKaehlerAnnihilator (reeQuotientCurve n) x :=
  reeFullDifferentIdealSheaf_stalk n x

theorem reeFullDifferentCartierDivisor_closedImmersion_ker (n : ℕ) :
    (reeFullDifferentCartierDivisor n).closedImmersion.ker =
      reeFullDifferentIdealSheaf n :=
  Scheme.IdealSheafData.ker_subschemeι _

theorem reeFullDifferentCartierDivisor_length (n : ℕ) (x : gluedScheme n) :
    Ladic.idealSheafStalkQuotientLength (reeFullDifferentCartierDivisor n).idealSheaf x =
      Ladic.schemeStalkDifferentialLength (reeQuotientCurve n) x :=
  reeFullDifferentIdealSheafLength_eq_differential n x

theorem reeFullDifferentCartierDivisor_total (n : ℕ) :
    (∑' x : gluedScheme n,
      Ladic.idealSheafStalkQuotientLength (reeFullDifferentCartierDivisor n).idealSheaf x) =
      (((q n^3 + 1) * markedDifferentExponent n +
        borelOrder n * intermediateResidualDifferent n : ℕ) : ℕ∞) :=
  reeFullActualTotalDifferent_eq n

end Ree.RationalEquationField
