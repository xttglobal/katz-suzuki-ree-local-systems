/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.EtaleUpperNativeDifferentKaehler
public import Ladic.NativeDifferentStalkAnnihilator
public import Ree.FullOffMarkedDifferentialLength
public import Ree.IntermediateNormalizationDifferentKaehler

/-! Exact trace-dual ideal and quotient length comparison off the marked
full quotient image on both original finite normalization charts.
Canonical residue points, finite presentation and residue perfectness
are constructed. Full monogenicity is. -/
@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry TopologicalSpace
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

private theorem perfectResidueOfFinite (A B : Type) [CommRing A] [CommRing B]
    [Algebra A B] [Module.Finite A B] (p : Ideal A) [p.IsPrime]
    (P : Ideal B) [P.IsPrime] [P.LiesOver p] [PerfectField p.ResidueField] :
    PerfectField P.ResidueField := by
  letI := Localization.AtPrime.algebraOfLiesOver p P
  haveI : Module.Finite p.ResidueField P.ResidueField := inferInstance
  exact Algebra.IsAlgebraic.perfectField p.ResidueField

private theorem ordinaryUpperFinitePresentation (n : ℕ) :
    Algebra.FinitePresentation (reeIntermediateNormalization n) (reeQuotientNormalization n) := by
  letI : IsDedekindDomain (reeIntermediateNormalization n) := reeIntermediateNormalization_dedekind n
  letI : IsNoetherianRing (reeIntermediateNormalization n) := IsDedekindRing.toIsNoetherian
  letI : Module.Finite (reeIntermediateNormalization n) (reeQuotientNormalization n) := reeNormalizationTower_finite n
  letI : Algebra.FiniteType (reeIntermediateNormalization n) (reeQuotientNormalization n) := Module.Finite.finiteType _
  exact (Algebra.FinitePresentation.of_finiteType (R := reeIntermediateNormalization n) (A := reeQuotientNormalization n)).mp inferInstance

private theorem inverseUpperFinitePresentation (n : ℕ) :
    Algebra.FinitePresentation (reeIntermediateInverseNormalization n) (reeQuotientInverseNormalization n) := by
  letI : IsDedekindDomain (reeIntermediateInverseNormalization n) := reeIntermediateInverseNormalization_dedekind n
  letI : IsNoetherianRing (reeIntermediateInverseNormalization n) := IsDedekindRing.toIsNoetherian
  letI : Module.Finite (reeIntermediateInverseNormalization n) (reeQuotientInverseNormalization n) := reeInverseNormalizationTower_finite n
  letI : Algebra.FiniteType (reeIntermediateInverseNormalization n) (reeQuotientInverseNormalization n) := Module.Finite.finiteType _
  exact (Algebra.FinitePresentation.of_finiteType (R := reeIntermediateInverseNormalization n) (A := reeQuotientInverseNormalization n)).mp inferInstance

private theorem ordinaryNativeStalkComparison (n : ℕ)
    (P : PrimeSpectrum (reeQuotientNormalization n))
    [PerfectField (P.asIdeal.under (reeIntermediateNormalization n)).ResidueField]
    (hu : P.asIdeal.ramificationIdx (reeIntermediateNormalization n) = 1) :
    Ladic.nativeSchemeChartStalkIdeal (reeQuotientPolynomialRing n) (reeQuotientNormalization n) (reeQuotientNormalizationChart n) P =
      Ladic.schemeStalkKaehlerAnnihilator (reeQuotientCurve n) (reeQuotientNormalizationChart n P) ∧
    Ladic.localizedDifferentLength (reeQuotientPolynomialRing n) (reeQuotientNormalization n) P.asIdeal =
      Ladic.schemeStalkDifferentialLength (reeQuotientCurve n) (reeQuotientNormalizationChart n P) := by
  letI := ordinaryUpperFinitePresentation n
  have ha := Ladic.localizedFullDifferent_eq_kaehler_annihilator_of_upper_index_one
    (A := reeQuotientPolynomialRing n) (B := reeIntermediateNormalization n) (C := reeQuotientNormalization n)
    (reeIntermediateNormalization_monogenic n) P.asIdeal hu
  have hl := Ladic.localizedFullDifferent_length_eq_kaehler_of_upper_index_one
    (A := reeQuotientPolynomialRing n) (B := reeIntermediateNormalization n) (C := reeQuotientNormalization n)
    (reeIntermediateNormalization_monogenic n) P.asIdeal hu
  have hf := Ladic.schemeStalkDifferentialLength_chart (reeQuotientCurve n)
    (Spec.map (CommRingCat.ofHom (algebraMap (reeQuotientPolynomialRing n) (reeQuotientNormalization n))))
    (reeQuotientNormalizationChart n) (reeQuotientAffineBaseChart n) (reeQuotientNormalizationChart_over n) P
  have hs := Ladic.specDifferentialLength_eq_globalBase
    (A := reeQuotientPolynomialRing n) (B := reeQuotientNormalization n) P
  exact ⟨Ladic.nativeSchemeChartStalkIdeal_eq_of_localized_annihilator
    (reeQuotientCurve n) (reeQuotientNormalizationChart n) (reeQuotientAffineBaseChart n) (reeQuotientNormalizationChart_over n) P ha,
    hl.trans (hf.trans hs).symm⟩

private theorem ordinaryOffMarkedUpperIndex (n : ℕ)
    (P : PrimeSpectrum (reeQuotientNormalization n))
    (hb : reeQuotientCurve n (reeQuotientNormalizationChart n P) ≠ genericPoint (gluedBaseScheme n))
    (hx : reeQuotientCurve n (reeQuotientNormalizationChart n P) ≠ reeQuotientCurve n (markedPoint n)) :
    P.asIdeal.ramificationIdx (reeIntermediateNormalization n) = 1 := by
  letI : P.asIdeal.IsPrime := P.isPrime
  letI : Algebra (reeQuotientNormalization n) (Localization.AtPrime P.asIdeal) := OreLocalization.instAlgebra
  letI : Algebra (reeQuotientNormalization n) P.asIdeal.ResidueField :=
    IsLocalRing.ResidueField.algebra (Localization.AtPrime P.asIdeal)
  let φ := algebraMap (reeQuotientNormalization n) P.asIdeal.ResidueField
  have hker : RingHom.ker φ = P.asIdeal := Ideal.ker_algebraMap_residueField _
  have hprime : (⟨RingHom.ker φ, RingHom.ker_isPrime φ⟩ : PrimeSpectrum (reeQuotientNormalization n)) = P :=
    PrimeSpectrum.ext hker
  have hpoint : (Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientNormalizationChart n)
      (IsLocalRing.closedPoint P.asIdeal.ResidueField) = reeQuotientNormalizationChart n P :=
    congrArg (reeQuotientNormalizationChart n) ((Ladic.spec_fieldPoint_eq_ker φ).trans hprime)
  have huφ := reeOrdinaryFull_offMarked_upper_index_one n φ
    ((congrArg (reeQuotientCurve n) hpoint).trans_ne hb)
    ((congrArg (reeQuotientCurve n) hpoint).trans_ne hx)
  have hu : P.asIdeal.ramificationIdx (reeIntermediateNormalization n) = 1 :=
    (congrArg (fun I : Ideal (reeQuotientNormalization n) => I.ramificationIdx (reeIntermediateNormalization n)) hker).symm.trans huφ
  exact hu

private theorem ordinaryOffMarkedResiduePerfect (n : ℕ)
    (P : PrimeSpectrum (reeQuotientNormalization n))
    (hb : reeQuotientCurve n (reeQuotientNormalizationChart n P) ≠ genericPoint (gluedBaseScheme n)) :
    PerfectField (P.asIdeal.under (reeIntermediateNormalization n)).ResidueField := by
  letI : P.asIdeal.IsPrime := P.isPrime
  let p := PrimeSpectrum.comap (algebraMap (reeQuotientPolynomialRing n) (reeQuotientNormalization n)) P
  have hp : reeQuotientAffineBaseChart n p = reeQuotientCurve n (reeQuotientNormalizationChart n P) :=
    (congrArg (fun f : Spec (.of (reeQuotientNormalization n)) ⟶ gluedBaseScheme n => f P) (reeQuotientNormalizationChart_over n)).symm
  have hpn := Ladic.openChart_nonGeneric_prime_ne_bot (reeQuotientAffineBaseChart n) p (hp.trans_ne hb)
  letI : p.asIdeal.IsMaximal := p.isPrime.isMaximal hpn
  let Q := P.asIdeal.under (reeIntermediateNormalization n)
  letI : Q.IsPrime := Ideal.comap_isPrime _ P.asIdeal
  letI : P.asIdeal.LiesOver Q := Ideal.over_under _
  letI : P.asIdeal.LiesOver p.asIdeal := Ideal.over_under _
  letI : Q.LiesOver p.asIdeal := Ideal.LiesOver.tower_bot P.asIdeal Q p.asIdeal
  letI : PerfectField p.asIdeal.ResidueField := reeQuotientPolynomialResidue_perfect n p.asIdeal
  letI : PerfectField Q.ResidueField :=
    perfectResidueOfFinite (reeQuotientPolynomialRing n) (reeIntermediateNormalization n) p.asIdeal Q
  exact inferInstanceAs (PerfectField Q.ResidueField)

theorem reeOrdinaryFull_offMarked_native_stalk_comparison (n : ℕ)
    (P : PrimeSpectrum (reeQuotientNormalization n))
    (hb : reeQuotientCurve n (reeQuotientNormalizationChart n P) ≠ genericPoint (gluedBaseScheme n))
    (hx : reeQuotientCurve n (reeQuotientNormalizationChart n P) ≠ reeQuotientCurve n (markedPoint n)) :
    Ladic.nativeSchemeChartStalkIdeal (reeQuotientPolynomialRing n) (reeQuotientNormalization n) (reeQuotientNormalizationChart n) P =
      Ladic.schemeStalkKaehlerAnnihilator (reeQuotientCurve n) (reeQuotientNormalizationChart n P) ∧
    Ladic.localizedDifferentLength (reeQuotientPolynomialRing n) (reeQuotientNormalization n) P.asIdeal =
      Ladic.schemeStalkDifferentialLength (reeQuotientCurve n) (reeQuotientNormalizationChart n P) := by
  letI := ordinaryOffMarkedResiduePerfect n P hb
  exact ordinaryNativeStalkComparison n P (ordinaryOffMarkedUpperIndex n P hb hx)

private theorem inverseNativeStalkComparison (n : ℕ)
    (P : PrimeSpectrum (reeQuotientInverseNormalization n))
    [PerfectField (P.asIdeal.under (reeIntermediateInverseNormalization n)).ResidueField]
    (hu : P.asIdeal.ramificationIdx (reeIntermediateInverseNormalization n) = 1) :
    Ladic.nativeSchemeChartStalkIdeal (reeQuotientInversePolynomialRing n) (reeQuotientInverseNormalization n) (reeQuotientInverseNormalizationChart n) P =
      Ladic.schemeStalkKaehlerAnnihilator (reeQuotientCurve n) (reeQuotientInverseNormalizationChart n P) ∧
    Ladic.localizedDifferentLength (reeQuotientInversePolynomialRing n) (reeQuotientInverseNormalization n) P.asIdeal =
      Ladic.schemeStalkDifferentialLength (reeQuotientCurve n) (reeQuotientInverseNormalizationChart n P) := by
  letI := inverseUpperFinitePresentation n
  have ha := Ladic.localizedFullDifferent_eq_kaehler_annihilator_of_upper_index_one
    (A := reeQuotientInversePolynomialRing n) (B := reeIntermediateInverseNormalization n) (C := reeQuotientInverseNormalization n)
    (reeIntermediateInverseNormalization_monogenic n) P.asIdeal hu
  have hl := Ladic.localizedFullDifferent_length_eq_kaehler_of_upper_index_one
    (A := reeQuotientInversePolynomialRing n) (B := reeIntermediateInverseNormalization n) (C := reeQuotientInverseNormalization n)
    (reeIntermediateInverseNormalization_monogenic n) P.asIdeal hu
  have hf := Ladic.schemeStalkDifferentialLength_chart (reeQuotientCurve n)
    (Spec.map (CommRingCat.ofHom (algebraMap (reeQuotientInversePolynomialRing n) (reeQuotientInverseNormalization n))))
    (reeQuotientInverseNormalizationChart n) (reeQuotientInverseAffineBaseChart n) (reeQuotientInverseNormalizationChart_over n) P
  have hs := Ladic.specDifferentialLength_eq_globalBase
    (A := reeQuotientInversePolynomialRing n) (B := reeQuotientInverseNormalization n) P
  exact ⟨Ladic.nativeSchemeChartStalkIdeal_eq_of_localized_annihilator
    (reeQuotientCurve n) (reeQuotientInverseNormalizationChart n) (reeQuotientInverseAffineBaseChart n) (reeQuotientInverseNormalizationChart_over n) P ha,
    hl.trans (hf.trans hs).symm⟩

private theorem inverseOffMarkedUpperIndex (n : ℕ)
    (P : PrimeSpectrum (reeQuotientInverseNormalization n))
    (hb : reeQuotientCurve n (reeQuotientInverseNormalizationChart n P) ≠ genericPoint (gluedBaseScheme n))
    (hx : reeQuotientCurve n (reeQuotientInverseNormalizationChart n P) ≠ reeQuotientCurve n (markedPoint n)) :
    P.asIdeal.ramificationIdx (reeIntermediateInverseNormalization n) = 1 := by
  letI : P.asIdeal.IsPrime := P.isPrime
  letI : Algebra (reeQuotientInverseNormalization n) (Localization.AtPrime P.asIdeal) := OreLocalization.instAlgebra
  letI : Algebra (reeQuotientInverseNormalization n) P.asIdeal.ResidueField :=
    IsLocalRing.ResidueField.algebra (Localization.AtPrime P.asIdeal)
  let φ := algebraMap (reeQuotientInverseNormalization n) P.asIdeal.ResidueField
  have hker : RingHom.ker φ = P.asIdeal := Ideal.ker_algebraMap_residueField _
  have hprime : (⟨RingHom.ker φ, RingHom.ker_isPrime φ⟩ : PrimeSpectrum (reeQuotientInverseNormalization n)) = P :=
    PrimeSpectrum.ext hker
  have hpoint : (Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientInverseNormalizationChart n)
      (IsLocalRing.closedPoint P.asIdeal.ResidueField) = reeQuotientInverseNormalizationChart n P :=
    congrArg (reeQuotientInverseNormalizationChart n) ((Ladic.spec_fieldPoint_eq_ker φ).trans hprime)
  have huφ := reeInverseFull_offMarked_upper_index_one n φ
    ((congrArg (reeQuotientCurve n) hpoint).trans_ne hb)
    ((congrArg (reeQuotientCurve n) hpoint).trans_ne hx)
  have hu : P.asIdeal.ramificationIdx (reeIntermediateInverseNormalization n) = 1 :=
    (congrArg (fun I : Ideal (reeQuotientInverseNormalization n) => I.ramificationIdx (reeIntermediateInverseNormalization n)) hker).symm.trans huφ
  exact hu

private theorem inverseOffMarkedResiduePerfect (n : ℕ)
    (P : PrimeSpectrum (reeQuotientInverseNormalization n))
    (hb : reeQuotientCurve n (reeQuotientInverseNormalizationChart n P) ≠ genericPoint (gluedBaseScheme n)) :
    PerfectField (P.asIdeal.under (reeIntermediateInverseNormalization n)).ResidueField := by
  letI : P.asIdeal.IsPrime := P.isPrime
  let p := PrimeSpectrum.comap (algebraMap (reeQuotientInversePolynomialRing n) (reeQuotientInverseNormalization n)) P
  have hp : reeQuotientInverseAffineBaseChart n p = reeQuotientCurve n (reeQuotientInverseNormalizationChart n P) :=
    (congrArg (fun f : Spec (.of (reeQuotientInverseNormalization n)) ⟶ gluedBaseScheme n => f P) (reeQuotientInverseNormalizationChart_over n)).symm
  have hpn := Ladic.openChart_nonGeneric_prime_ne_bot (reeQuotientInverseAffineBaseChart n) p (hp.trans_ne hb)
  letI : p.asIdeal.IsMaximal := p.isPrime.isMaximal hpn
  let Q := P.asIdeal.under (reeIntermediateInverseNormalization n)
  letI : Q.IsPrime := Ideal.comap_isPrime _ P.asIdeal
  letI : P.asIdeal.LiesOver Q := Ideal.over_under _
  letI : P.asIdeal.LiesOver p.asIdeal := Ideal.over_under _
  letI : Q.LiesOver p.asIdeal := Ideal.LiesOver.tower_bot P.asIdeal Q p.asIdeal
  letI : PerfectField p.asIdeal.ResidueField := reeQuotientInversePolynomialResidue_perfect n p.asIdeal
  letI : PerfectField Q.ResidueField :=
    perfectResidueOfFinite (reeQuotientInversePolynomialRing n) (reeIntermediateInverseNormalization n) p.asIdeal Q
  exact inferInstanceAs (PerfectField Q.ResidueField)

theorem reeInverseFull_offMarked_native_stalk_comparison (n : ℕ)
    (P : PrimeSpectrum (reeQuotientInverseNormalization n))
    (hb : reeQuotientCurve n (reeQuotientInverseNormalizationChart n P) ≠ genericPoint (gluedBaseScheme n))
    (hx : reeQuotientCurve n (reeQuotientInverseNormalizationChart n P) ≠ reeQuotientCurve n (markedPoint n)) :
    Ladic.nativeSchemeChartStalkIdeal (reeQuotientInversePolynomialRing n) (reeQuotientInverseNormalization n) (reeQuotientInverseNormalizationChart n) P =
      Ladic.schemeStalkKaehlerAnnihilator (reeQuotientCurve n) (reeQuotientInverseNormalizationChart n P) ∧
    Ladic.localizedDifferentLength (reeQuotientInversePolynomialRing n) (reeQuotientInverseNormalization n) P.asIdeal =
      Ladic.schemeStalkDifferentialLength (reeQuotientCurve n) (reeQuotientInverseNormalizationChart n P) := by
  letI := inverseOffMarkedResiduePerfect n P hb
  exact inverseNativeStalkComparison n P (inverseOffMarkedUpperIndex n P hb hx)

end Ree.RationalEquationField
