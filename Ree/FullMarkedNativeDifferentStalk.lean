/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.NativeDifferentStalkAnnihilator
public import Ladic.NormalizationFiberFieldPointFactor
public import Ree.FullMarkedActualFiberDifferent
public import Ree.MarkedConjugateFullNativeDifferent
public import Ree.RationalCurveStalks

/-! At every marked full fiber point the original differential
annihilator quotient has the marked exponent. On both full charts this
identifies the trace-dual ideals themselves. -/
@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry TopologicalSpace
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem reeMarkedFull_annihilator_quotient_length (n : ℕ) :
    Ladic.schemeStalkKaehlerAnnihilatorLength (reeQuotientCurve n) (markedPoint n) =
      (markedDifferentExponent n : ℕ∞) := by
  have hi : Ladic.schemeStalkKaehlerAnnihilator (reeQuotientCurve n) (markedPoint n) =
      Ladic.schemeStalkKaehlerAnnihilator (gluedCoverMap n) (markedPoint n) := by
    rw [← reeIntermediateCurve_factor n]
    exact Ladic.schemeStalkKaehlerAnnihilator_comp_of_middle_zero
      (gluedCoverMap n) (reeIntermediateCurve n) (markedPoint n)
      (reeMarkedIntermediate_scheme_differential_length_zero n)
  unfold Ladic.schemeStalkKaehlerAnnihilatorLength
  rw [hi]
  exact markedGluedCover_annihilator_quotient_length n

theorem reeFull_annihilator_quotient_length_action (n : ℕ) (g : ReeMatrixGroup n)
    (x : gluedScheme n) :
    Ladic.schemeStalkKaehlerAnnihilatorLength (reeQuotientCurve n) ((matrixCurveAction n g).hom x) =
      Ladic.schemeStalkKaehlerAnnihilatorLength (reeQuotientCurve n) x := by
  rw [Ladic.schemeStalkKaehlerAnnihilatorLength_precomp_open (matrixCurveAction n g).hom,
    reeQuotientCurve_invariant]

theorem reeFullMarkedFiber_annihilator_quotient_length (n : ℕ) (x : gluedScheme n)
    (hx : reeQuotientCurve n x = reeQuotientCurve n (markedPoint n)) :
    Ladic.schemeStalkKaehlerAnnihilatorLength (reeQuotientCurve n) x =
      (markedDifferentExponent n : ℕ∞) := by
  obtain ⟨g, rfl⟩ := (Set.ext_iff.mp (reeFullMarkedFiber_eq_orbit n) x).mp hx
  rw [reeFull_annihilator_quotient_length_action]
  exact reeMarkedFull_annihilator_quotient_length n

private theorem ordinaryMarkedChart_factor (n : ℕ)
    (P : PrimeSpectrum (reeQuotientNormalization n))
    (hx : reeQuotientCurve n (reeQuotientNormalizationChart n P) = reeQuotientCurve n (markedPoint n)) :
    ∃ φ : reeQuotientNormalization n →+* LaurentTower.Constants n,
      Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientNormalizationChart n = markedGeometricPoint n := by
  exact Ladic.normalizationChart_same_fiber_fieldPoint_factor
    (A := reeQuotientPolynomialRing n) (B := reeQuotientNormalization n) (K := LaurentTower.Constants n)
    (reeQuotientCurve n) (reeQuotientAffineBaseChart n) (reeQuotientNormalizationChart n)
    (reeQuotientNormalizationChart_over n)
    (Ladic.normalizationChart_mem_range (reeQuotientCurve n) (reeQuotientAffineBaseChart n) (reeQuotientNormalizationModelIso n))
    P (markedGeometricPoint n)
    ((congrArg (reeQuotientCurve n) (markedGeometricPoint_value n _)).trans hx.symm)

 theorem reeOrdinaryFullMarked_native_different_length (n : ℕ)
    (P : PrimeSpectrum (reeQuotientNormalization n))
    (hx : reeQuotientCurve n (reeQuotientNormalizationChart n P) = reeQuotientCurve n (markedPoint n)) :
    Ladic.localizedDifferentLength (reeQuotientPolynomialRing n) (reeQuotientNormalization n) P.asIdeal =
      (markedDifferentExponent n : ℕ∞) := by
  let φ : reeQuotientNormalization n →+* LaurentTower.Constants n := (ordinaryMarkedChart_factor n P hx).choose
  have ha : Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientNormalizationChart n = markedGeometricPoint n :=
    (ordinaryMarkedChart_factor n P hx).choose_spec
  letI : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
  let Pφ : PrimeSpectrum (reeQuotientNormalization n) := ⟨RingHom.ker φ, RingHom.ker_isPrime φ⟩
  have hφ : reeQuotientNormalizationChart n Pφ = markedPoint n :=
    (congrArg (reeQuotientNormalizationChart n) (Ladic.spec_fieldPoint_eq_ker φ).symm).trans
      ((congrArg (fun f : Spec (.of (LaurentTower.Constants n)) ⟶ gluedScheme n =>
        f (IsLocalRing.closedPoint (LaurentTower.Constants n))) ha).trans (markedGeometricPoint_value n _))
  have hp : reeQuotientAffineBaseChart n (PrimeSpectrum.comap (algebraMap (reeQuotientPolynomialRing n) (reeQuotientNormalization n)) P) =
      reeQuotientCurve n (reeQuotientNormalizationChart n P) :=
    (congrArg (fun f : Spec (.of (reeQuotientNormalization n)) ⟶ gluedBaseScheme n => f P) (reeQuotientNormalizationChart_over n)).symm
  have hpφ : reeQuotientAffineBaseChart n (PrimeSpectrum.comap (algebraMap (reeQuotientPolynomialRing n) (reeQuotientNormalization n)) Pφ) =
      reeQuotientCurve n (reeQuotientNormalizationChart n Pφ) :=
    (congrArg (fun f : Spec (.of (reeQuotientNormalization n)) ⟶ gluedBaseScheme n => f Pφ) (reeQuotientNormalizationChart_over n)).symm
  have hu : P.asIdeal.under (reeQuotientPolynomialRing n) = (RingHom.ker φ).under (reeQuotientPolynomialRing n) :=
    congrArg PrimeSpectrum.asIdeal ((reeQuotientAffineBaseChart n).injective
      (hp.trans (hx.trans ((congrArg (reeQuotientCurve n) hφ).symm.trans hpφ.symm))))
  exact reeMarkedOrdinaryFullFiber_native_different_length n φ ha P.asIdeal hu

theorem reeOrdinaryFullMarked_native_stalk_ideal (n : ℕ)
    (P : PrimeSpectrum (reeQuotientNormalization n))
    (hx : reeQuotientCurve n (reeQuotientNormalizationChart n P) = reeQuotientCurve n (markedPoint n)) :
    Ladic.nativeSchemeChartStalkIdeal (reeQuotientPolynomialRing n) (reeQuotientNormalization n) (reeQuotientNormalizationChart n) P =
      Ladic.schemeStalkKaehlerAnnihilator (reeQuotientCurve n) (reeQuotientNormalizationChart n P) := by
  have hb := hx.trans_ne (reeFullDifferentialBranchLocus_nonGeneric n _
    (reeFull_marked_mem_differential_branch n))
  have hs : reeQuotientNormalizationChart n P ≠ genericPoint (gluedScheme n) := fun he =>
    hb ((congrArg (reeQuotientCurve n) he).trans (reeQuotientCurve_genericPoint n))
  letI := gluedScheme_nongeneric_discrete n _ hs
  apply (Ladic.dvr_ideal_eq_iff_quotient_length_eq _ _).mpr
  exact (Ladic.nativeSchemeChartStalkIdeal_length (reeQuotientPolynomialRing n) (reeQuotientNormalization n)
    (reeQuotientNormalizationChart n) P).trans
      ((reeOrdinaryFullMarked_native_different_length n P hx).trans
        (reeFullMarkedFiber_annihilator_quotient_length n _ hx).symm)

private theorem inverseMarkedChart_factor (n : ℕ)
    (P : PrimeSpectrum (reeQuotientInverseNormalization n))
    (hx : reeQuotientCurve n (reeQuotientInverseNormalizationChart n P) = reeQuotientCurve n (markedPoint n)) :
    ∃ φ : reeQuotientInverseNormalization n →+* LaurentTower.Constants n,
      Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientInverseNormalizationChart n = markedGeometricPoint n := by
  exact Ladic.normalizationChart_same_fiber_fieldPoint_factor
    (A := reeQuotientInversePolynomialRing n) (B := reeQuotientInverseNormalization n) (K := LaurentTower.Constants n)
    (reeQuotientCurve n) (reeQuotientInverseAffineBaseChart n) (reeQuotientInverseNormalizationChart n)
    (reeQuotientInverseNormalizationChart_over n)
    (Ladic.normalizationChart_mem_range (reeQuotientCurve n) (reeQuotientInverseAffineBaseChart n) (reeQuotientInverseNormalizationModelIso n))
    P (markedGeometricPoint n)
    ((congrArg (reeQuotientCurve n) (markedGeometricPoint_value n _)).trans hx.symm)

 theorem reeInverseFullMarked_native_different_length (n : ℕ)
    (P : PrimeSpectrum (reeQuotientInverseNormalization n))
    (hx : reeQuotientCurve n (reeQuotientInverseNormalizationChart n P) = reeQuotientCurve n (markedPoint n)) :
    Ladic.localizedDifferentLength (reeQuotientInversePolynomialRing n) (reeQuotientInverseNormalization n) P.asIdeal =
      (markedDifferentExponent n : ℕ∞) := by
  let φ : reeQuotientInverseNormalization n →+* LaurentTower.Constants n := (inverseMarkedChart_factor n P hx).choose
  have ha : Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientInverseNormalizationChart n = markedGeometricPoint n :=
    (inverseMarkedChart_factor n P hx).choose_spec
  letI : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
  let Pφ : PrimeSpectrum (reeQuotientInverseNormalization n) := ⟨RingHom.ker φ, RingHom.ker_isPrime φ⟩
  have hφ : reeQuotientInverseNormalizationChart n Pφ = markedPoint n :=
    (congrArg (reeQuotientInverseNormalizationChart n) (Ladic.spec_fieldPoint_eq_ker φ).symm).trans
      ((congrArg (fun f : Spec (.of (LaurentTower.Constants n)) ⟶ gluedScheme n =>
        f (IsLocalRing.closedPoint (LaurentTower.Constants n))) ha).trans (markedGeometricPoint_value n _))
  have hp : reeQuotientInverseAffineBaseChart n (PrimeSpectrum.comap (algebraMap (reeQuotientInversePolynomialRing n) (reeQuotientInverseNormalization n)) P) =
      reeQuotientCurve n (reeQuotientInverseNormalizationChart n P) :=
    (congrArg (fun f : Spec (.of (reeQuotientInverseNormalization n)) ⟶ gluedBaseScheme n => f P) (reeQuotientInverseNormalizationChart_over n)).symm
  have hpφ : reeQuotientInverseAffineBaseChart n (PrimeSpectrum.comap (algebraMap (reeQuotientInversePolynomialRing n) (reeQuotientInverseNormalization n)) Pφ) =
      reeQuotientCurve n (reeQuotientInverseNormalizationChart n Pφ) :=
    (congrArg (fun f : Spec (.of (reeQuotientInverseNormalization n)) ⟶ gluedBaseScheme n => f Pφ) (reeQuotientInverseNormalizationChart_over n)).symm
  have hu : P.asIdeal.under (reeQuotientInversePolynomialRing n) = (RingHom.ker φ).under (reeQuotientInversePolynomialRing n) :=
    congrArg PrimeSpectrum.asIdeal ((reeQuotientInverseAffineBaseChart n).injective
      (hp.trans (hx.trans ((congrArg (reeQuotientCurve n) hφ).symm.trans hpφ.symm))))
  exact reeMarkedInverseFullFiber_native_different_length n φ ha P.asIdeal hu

theorem reeInverseFullMarked_native_stalk_ideal (n : ℕ)
    (P : PrimeSpectrum (reeQuotientInverseNormalization n))
    (hx : reeQuotientCurve n (reeQuotientInverseNormalizationChart n P) = reeQuotientCurve n (markedPoint n)) :
    Ladic.nativeSchemeChartStalkIdeal (reeQuotientInversePolynomialRing n) (reeQuotientInverseNormalization n) (reeQuotientInverseNormalizationChart n) P =
      Ladic.schemeStalkKaehlerAnnihilator (reeQuotientCurve n) (reeQuotientInverseNormalizationChart n P) := by
  have hb := hx.trans_ne (reeFullDifferentialBranchLocus_nonGeneric n _
    (reeFull_marked_mem_differential_branch n))
  have hs : reeQuotientInverseNormalizationChart n P ≠ genericPoint (gluedScheme n) := fun he =>
    hb ((congrArg (reeQuotientCurve n) he).trans (reeQuotientCurve_genericPoint n))
  letI := gluedScheme_nongeneric_discrete n _ hs
  apply (Ladic.dvr_ideal_eq_iff_quotient_length_eq _ _).mpr
  exact (Ladic.nativeSchemeChartStalkIdeal_length (reeQuotientInversePolynomialRing n) (reeQuotientInverseNormalization n)
    (reeQuotientInverseNormalizationChart n) P).trans
      ((reeInverseFullMarked_native_different_length n P hx).trans
        (reeFullMarkedFiber_annihilator_quotient_length n _ hx).symm)

end Ree.RationalEquationField
