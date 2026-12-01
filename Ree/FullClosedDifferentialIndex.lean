/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.FullActualPointRamification
public import Ladic.LocalDifferentialZeroIndexOne

/-! At every closed quotient image, the full scheme differential vanishes
exactly when its intrinsic original full stalk index is one. All contracted
maximality/perfect-residue witnesses are constructed. -/
@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry TopologicalSpace
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

theorem reeOrdinaryFull_differential_zero_iff_index_one (n : ℕ)
    (Q : PrimeSpectrum (reeQuotientNormalization n))
    (hb : reeQuotientCurve n (reeQuotientNormalizationChart n Q) ≠ genericPoint (gluedBaseScheme n)) :
    Ladic.schemeStalkDifferentialLength (reeQuotientCurve n) (reeQuotientNormalizationChart n Q) = 0 ↔
      Ladic.schemeStalkRamificationIndex (reeQuotientCurve n) (reeQuotientNormalizationChart n Q) = 1 := by
  let p := PrimeSpectrum.comap (algebraMap (reeQuotientPolynomialRing n) (reeQuotientNormalization n)) Q
  have hp : reeQuotientAffineBaseChart n p = reeQuotientCurve n (reeQuotientNormalizationChart n Q) :=
    (congrArg (fun f : Spec (.of (reeQuotientNormalization n)) ⟶ gluedBaseScheme n => f Q)
      (reeQuotientNormalizationChart_over n)).symm
  have hpn := Ladic.openChart_nonGeneric_prime_ne_bot (reeQuotientAffineBaseChart n) p (hp.trans_ne hb)
  letI : p.asIdeal.IsMaximal := p.isPrime.isMaximal hpn
  letI : (Q.asIdeal.under (reeQuotientPolynomialRing n)).IsMaximal := p.isPrime.isMaximal hpn
  letI : PerfectField (Q.asIdeal.under (reeQuotientPolynomialRing n)).ResidueField :=
    reeQuotientPolynomialResidue_perfect n _
  have he := Ladic.schemeStalkDifferentialLength_chart (reeQuotientCurve n)
    (Spec.map (CommRingCat.ofHom (algebraMap (reeQuotientPolynomialRing n) (reeQuotientNormalization n))))
    (reeQuotientNormalizationChart n) (reeQuotientAffineBaseChart n)
    (reeQuotientNormalizationChart_over n) Q
  exact (congrArg (fun l : ℕ∞ => l = 0) he).to_iff.trans
    ((Ladic.specDifferentialLength_zero_iff_index_one Q).trans
      (congrArg (fun i : ℕ => i = 1) (reeFullNormalization_stalk_ramification n Q).symm).to_iff)

theorem reeInverseFull_differential_zero_iff_index_one (n : ℕ)
    (Q : PrimeSpectrum (reeQuotientInverseNormalization n))
    (hb : reeQuotientCurve n (reeQuotientInverseNormalizationChart n Q) ≠ genericPoint (gluedBaseScheme n)) :
    Ladic.schemeStalkDifferentialLength (reeQuotientCurve n) (reeQuotientInverseNormalizationChart n Q) = 0 ↔
      Ladic.schemeStalkRamificationIndex (reeQuotientCurve n) (reeQuotientInverseNormalizationChart n Q) = 1 := by
  let p := PrimeSpectrum.comap (algebraMap (reeQuotientInversePolynomialRing n) (reeQuotientInverseNormalization n)) Q
  have hp : reeQuotientInverseAffineBaseChart n p = reeQuotientCurve n (reeQuotientInverseNormalizationChart n Q) :=
    (congrArg (fun f : Spec (.of (reeQuotientInverseNormalization n)) ⟶ gluedBaseScheme n => f Q)
      (reeQuotientInverseNormalizationChart_over n)).symm
  have hpn := Ladic.openChart_nonGeneric_prime_ne_bot (reeQuotientInverseAffineBaseChart n) p (hp.trans_ne hb)
  letI : p.asIdeal.IsMaximal := p.isPrime.isMaximal hpn
  letI : (Q.asIdeal.under (reeQuotientInversePolynomialRing n)).IsMaximal := p.isPrime.isMaximal hpn
  letI : PerfectField (Q.asIdeal.under (reeQuotientInversePolynomialRing n)).ResidueField :=
    reeQuotientInversePolynomialResidue_perfect n _
  have he := Ladic.schemeStalkDifferentialLength_chart (reeQuotientCurve n)
    (Spec.map (CommRingCat.ofHom (algebraMap (reeQuotientInversePolynomialRing n) (reeQuotientInverseNormalization n))))
    (reeQuotientInverseNormalizationChart n) (reeQuotientInverseAffineBaseChart n)
    (reeQuotientInverseNormalizationChart_over n) Q
  exact (congrArg (fun l : ℕ∞ => l = 0) he).to_iff.trans
    ((Ladic.specDifferentialLength_zero_iff_index_one Q).trans
      (congrArg (fun i : ℕ => i = 1) (reeFullInverseNormalization_stalk_ramification n Q).symm).to_iff)

theorem reeFullQuotient_differential_zero_iff_index_one (n : ℕ) (x : gluedScheme n)
    (hb : reeQuotientCurve n x ≠ genericPoint (gluedBaseScheme n)) :
    Ladic.schemeStalkDifferentialLength (reeQuotientCurve n) x = 0 ↔
      Ladic.schemeStalkRamificationIndex (reeQuotientCurve n) x = 1 := by
  rcases reeQuotientNormalizationCharts_covered n x with ⟨Q, rfl⟩ | ⟨Q, rfl⟩
  · exact reeOrdinaryFull_differential_zero_iff_index_one n Q hb
  · exact reeInverseFull_differential_zero_iff_index_one n Q hb

end Ree.RationalEquationField
