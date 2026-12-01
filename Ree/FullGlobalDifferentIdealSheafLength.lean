/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.FullGlobalDifferentIdealSheaf
public import Ladic.IdealSheafStalkLength
public import Ree.FullActualTotalDifferential

/-! Coefficients and the total of the original full trace-dual different
ideal sheaf, for every parameter including zero. -/
@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry
open scoped Classical BigOperators
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

def reeFullDifferentIdealSheafLength (n : ℕ) (x : gluedScheme n) : ℕ∞ :=
  Ladic.idealSheafStalkQuotientLength (reeFullDifferentIdealSheaf n) x

theorem reeFullDifferentIdealSheafLength_eq_differential (n : ℕ) (x : gluedScheme n) :
    reeFullDifferentIdealSheafLength n x =
      Ladic.schemeStalkDifferentialLength (reeQuotientCurve n) x :=
  (Ladic.idealSheafStalkQuotientLength_eq_kaehler
    (reeFullDifferentIdealSheaf n) (reeQuotientCurve n) x
    (reeFullDifferentIdealSheaf_stalk n x)).trans
      (reeFullQuotient_annihilator_quotient_length_eq_differential n x)

theorem reeFullDifferentIdealSheafLength_ordinary (n : ℕ)
    (P : PrimeSpectrum (reeQuotientNormalization n)) :
    reeFullDifferentIdealSheafLength n (reeQuotientNormalizationChart n P) =
      Ladic.localizedDifferentLength (reeQuotientPolynomialRing n)
        (reeQuotientNormalization n) P.asIdeal :=
  (reeFullDifferentIdealSheafLength_eq_differential n _).trans
    (reeOrdinaryFull_native_stalk_comparison n P).2.symm

theorem reeFullDifferentIdealSheafLength_inverse (n : ℕ)
    (P : PrimeSpectrum (reeQuotientInverseNormalization n)) :
    reeFullDifferentIdealSheafLength n (reeQuotientInverseNormalizationChart n P) =
      Ladic.localizedDifferentLength (reeQuotientInversePolynomialRing n)
        (reeQuotientInverseNormalization n) P.asIdeal :=
  (reeFullDifferentIdealSheafLength_eq_differential n _).trans
    (reeInverseFull_native_stalk_comparison n P).2.symm

theorem reeFullDifferentIdealSheafLength_ne_top (n : ℕ) (x : gluedScheme n) :
    reeFullDifferentIdealSheafLength n x ≠ ⊤ := by
  rw [reeFullDifferentIdealSheafLength_eq_differential]
  exact reeFullQuotient_differential_length_ne_top n x

theorem reeFullDifferentIdealSheafLength_support_finite (n : ℕ) :
    (Function.support (reeFullDifferentIdealSheafLength n)).Finite := by
  have h : reeFullDifferentIdealSheafLength n =
      Ladic.schemeStalkDifferentialLength (reeQuotientCurve n) :=
    funext (reeFullDifferentIdealSheafLength_eq_differential n)
  rw [h]
  exact reeFullQuotient_differential_support_finite n

def reeFullActualTotalDifferent (n : ℕ) : ℕ∞ :=
  ∑' x : gluedScheme n, reeFullDifferentIdealSheafLength n x

theorem reeFullActualTotalDifferent_eq (n : ℕ) :
    reeFullActualTotalDifferent n =
      (((q n^3 + 1) * markedDifferentExponent n +
        borelOrder n * intermediateResidualDifferent n : ℕ) : ℕ∞) := by
  have h : reeFullActualTotalDifferent n = reeFullActualTotalDifferential n := by
    unfold reeFullActualTotalDifferent reeFullActualTotalDifferential
    simp_rw [reeFullDifferentIdealSheafLength_eq_differential]
  exact h.trans (reeFullActualTotalDifferential_eq n)

theorem reeFullActualTotalDifferent_ne_top (n : ℕ) :
    reeFullActualTotalDifferent n ≠ ⊤ := by
  rw [reeFullActualTotalDifferent_eq]
  exact ENat.coe_ne_top _

end Ree.RationalEquationField
