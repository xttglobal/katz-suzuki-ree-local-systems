/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.FullActualBranchProfile
public import Ladic.EtaleUpperDifferentialLength
public import Ree.FullOffMarkedUpperIndex
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal

/-! Exact original full quotient differential lengths off the marked image.
The original finite normalization tower supplies etale upper local maps,
with all maximality, residue perfectness and canonical residue points
constructed. -/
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

private theorem ordinaryNativeDifferentialComparison (n : ℕ)
    (P : PrimeSpectrum (reeQuotientNormalization n))
    [PerfectField (P.asIdeal.under (reeIntermediateNormalization n)).ResidueField]
    (hu : P.asIdeal.ramificationIdx (reeIntermediateNormalization n) = 1) :
    Ladic.schemeStalkDifferentialLength
      (Spec.map (CommRingCat.ofHom (algebraMap (reeQuotientPolynomialRing n) (reeQuotientNormalization n)))) P =
    Ladic.schemeStalkDifferentialLength
      (Spec.map (CommRingCat.ofHom (algebraMap (reeQuotientPolynomialRing n) (reeIntermediateNormalization n))))
      (PrimeSpectrum.comap (algebraMap (reeIntermediateNormalization n) (reeQuotientNormalization n)) P) := by
  letI := ordinaryUpperFinitePresentation n
  exact Ladic.specDifferentialLength_eq_of_upper_index_one
    (A := reeQuotientPolynomialRing n) (B := reeIntermediateNormalization n) (C := reeQuotientNormalization n) P hu

private theorem inverseUpperFinitePresentation (n : ℕ) :
    Algebra.FinitePresentation (reeIntermediateInverseNormalization n) (reeQuotientInverseNormalization n) := by
  letI : IsDedekindDomain (reeIntermediateInverseNormalization n) := reeIntermediateInverseNormalization_dedekind n
  letI : IsNoetherianRing (reeIntermediateInverseNormalization n) := IsDedekindRing.toIsNoetherian
  letI : Module.Finite (reeIntermediateInverseNormalization n) (reeQuotientInverseNormalization n) := reeInverseNormalizationTower_finite n
  letI : Algebra.FiniteType (reeIntermediateInverseNormalization n) (reeQuotientInverseNormalization n) := Module.Finite.finiteType _
  exact (Algebra.FinitePresentation.of_finiteType (R := reeIntermediateInverseNormalization n) (A := reeQuotientInverseNormalization n)).mp inferInstance

private theorem inverseNativeDifferentialComparison (n : ℕ)
    (P : PrimeSpectrum (reeQuotientInverseNormalization n))
    [PerfectField (P.asIdeal.under (reeIntermediateInverseNormalization n)).ResidueField]
    (hu : P.asIdeal.ramificationIdx (reeIntermediateInverseNormalization n) = 1) :
    Ladic.schemeStalkDifferentialLength
      (Spec.map (CommRingCat.ofHom (algebraMap (reeQuotientInversePolynomialRing n) (reeQuotientInverseNormalization n)))) P =
    Ladic.schemeStalkDifferentialLength
      (Spec.map (CommRingCat.ofHom (algebraMap (reeQuotientInversePolynomialRing n) (reeIntermediateInverseNormalization n))))
      (PrimeSpectrum.comap (algebraMap (reeIntermediateInverseNormalization n) (reeQuotientInverseNormalization n)) P) := by
  letI := inverseUpperFinitePresentation n
  exact Ladic.specDifferentialLength_eq_of_upper_index_one
    (A := reeQuotientInversePolynomialRing n) (B := reeIntermediateInverseNormalization n) (C := reeQuotientInverseNormalization n) P hu

theorem reeOrdinaryFull_offMarked_differential_length (n : ℕ) {K : Type} [Field K]
    (φ : reeQuotientNormalization n →+* K)
    (hb : reeQuotientCurve n ((Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientNormalizationChart n)
      (IsLocalRing.closedPoint K)) ≠ genericPoint (gluedBaseScheme n))
    (hx : reeQuotientCurve n ((Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientNormalizationChart n)
      (IsLocalRing.closedPoint K)) ≠ reeQuotientCurve n (markedPoint n)) :
    Ladic.schemeStalkDifferentialLength (reeQuotientCurve n)
      ((Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientNormalizationChart n) (IsLocalRing.closedPoint K)) =
      Ladic.schemeStalkDifferentialLength (reeIntermediateCurve n)
        (gluedCoverMap n ((Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientNormalizationChart n) (IsLocalRing.closedPoint K))) := by
  let a := Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientNormalizationChart n
  let Q := PrimeSpectrum.comap (algebraMap (reeIntermediateNormalization n) (reeQuotientNormalization n))
    (⟨RingHom.ker φ, RingHom.ker_isPrime φ⟩ : PrimeSpectrum (reeQuotientNormalization n))
  have hm : reeIntermediateNormalizationChart n Q = gluedCoverMap n (a (IsLocalRing.closedPoint K)) :=
    Ladic.chart_fieldPoint_base_eq (gluedCoverMap n) (reeIntermediateNormalizationChart n)
      (reeQuotientNormalizationChart n) (reeNormalizationTowerChart_factor n).symm φ a rfl
  have hg : gluedCoverMap n (a (IsLocalRing.closedPoint K)) ≠ genericPoint (gluedBaseScheme n) := by
    intro he
    exact hb ((congrArg (fun f : gluedScheme n ⟶ gluedBaseScheme n => f (a (IsLocalRing.closedPoint K)))
      (reeIntermediateCurve_factor n)).symm.trans
        ((congrArg (reeIntermediateCurve n) he).trans (reeIntermediateCurve_genericPoint n)))
  have hQ := Ladic.openChart_nonGeneric_prime_ne_bot (reeIntermediateNormalizationChart n) Q (hm.trans_ne hg)
  letI : Q.asIdeal.IsMaximal := Q.isPrime.isMaximal hQ
  let p := Q.asIdeal.under (reeQuotientPolynomialRing n)
  letI : p.IsMaximal := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal Q.asIdeal
  letI : Q.asIdeal.LiesOver p := Ideal.over_under _
  letI : (RingHom.ker φ).LiesOver Q.asIdeal := Ideal.over_under _
  letI : p.IsPrime := inferInstance
  letI : PerfectField p.ResidueField := reeQuotientPolynomialResidue_perfect n p
  letI : ((RingHom.ker φ).under (reeIntermediateNormalization n)).IsPrime := Q.isPrime
  letI : PerfectField ((RingHom.ker φ).under (reeIntermediateNormalization n)).ResidueField :=
    perfectResidueOfFinite (reeQuotientPolynomialRing n) (reeIntermediateNormalization n) p Q.asIdeal
  have hu := reeOrdinaryFull_offMarked_upper_index_one n φ hb hx
  have hpoint := Ladic.spec_fieldPoint_eq_ker φ
  have hfull : reeQuotientNormalizationChart n (⟨RingHom.ker φ, RingHom.ker_isPrime φ⟩ : PrimeSpectrum (reeQuotientNormalization n)) = a (IsLocalRing.closedPoint K) :=
    congrArg (reeQuotientNormalizationChart n) hpoint.symm
  have hf := Ladic.schemeStalkDifferentialLength_chart (reeQuotientCurve n)
    (Spec.map (CommRingCat.ofHom (algebraMap (reeQuotientPolynomialRing n) (reeQuotientNormalization n))))
    (reeQuotientNormalizationChart n) (reeQuotientAffineBaseChart n)
    (reeQuotientNormalizationChart_over n)
    (⟨RingHom.ker φ, RingHom.ker_isPrime φ⟩ : PrimeSpectrum (reeQuotientNormalization n))
  have hi := Ladic.schemeStalkDifferentialLength_chart (reeIntermediateCurve n)
    (Spec.map (CommRingCat.ofHom (algebraMap (reeQuotientPolynomialRing n) (reeIntermediateNormalization n))))
    (reeIntermediateNormalizationChart n) (reeQuotientAffineBaseChart n)
    (reeIntermediateNormalizationChart_over n) Q
  have hs := ordinaryNativeDifferentialComparison n
    (⟨RingHom.ker φ, RingHom.ker_isPrime φ⟩ : PrimeSpectrum (reeQuotientNormalization n)) hu
  exact (congrArg (Ladic.schemeStalkDifferentialLength (reeQuotientCurve n)) hfull).symm.trans
    (hf.trans (hs.trans (hi.symm.trans
      (congrArg (Ladic.schemeStalkDifferentialLength (reeIntermediateCurve n)) hm))))

theorem reeInverseFull_offMarked_differential_length (n : ℕ) {K : Type} [Field K]
    (φ : reeQuotientInverseNormalization n →+* K)
    (hb : reeQuotientCurve n ((Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientInverseNormalizationChart n)
      (IsLocalRing.closedPoint K)) ≠ genericPoint (gluedBaseScheme n))
    (hx : reeQuotientCurve n ((Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientInverseNormalizationChart n)
      (IsLocalRing.closedPoint K)) ≠ reeQuotientCurve n (markedPoint n)) :
    Ladic.schemeStalkDifferentialLength (reeQuotientCurve n)
      ((Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientInverseNormalizationChart n) (IsLocalRing.closedPoint K)) =
      Ladic.schemeStalkDifferentialLength (reeIntermediateCurve n)
        (gluedCoverMap n ((Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientInverseNormalizationChart n) (IsLocalRing.closedPoint K))) := by
  let a := Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientInverseNormalizationChart n
  let Q := PrimeSpectrum.comap (algebraMap (reeIntermediateInverseNormalization n) (reeQuotientInverseNormalization n))
    (⟨RingHom.ker φ, RingHom.ker_isPrime φ⟩ : PrimeSpectrum (reeQuotientInverseNormalization n))
  have hm : reeIntermediateInverseNormalizationChart n Q = gluedCoverMap n (a (IsLocalRing.closedPoint K)) :=
    Ladic.chart_fieldPoint_base_eq (gluedCoverMap n) (reeIntermediateInverseNormalizationChart n)
      (reeQuotientInverseNormalizationChart n) (reeInverseNormalizationTowerChart_factor n).symm φ a rfl
  have hg : gluedCoverMap n (a (IsLocalRing.closedPoint K)) ≠ genericPoint (gluedBaseScheme n) := by
    intro he
    exact hb ((congrArg (fun f : gluedScheme n ⟶ gluedBaseScheme n => f (a (IsLocalRing.closedPoint K)))
      (reeIntermediateCurve_factor n)).symm.trans
        ((congrArg (reeIntermediateCurve n) he).trans (reeIntermediateCurve_genericPoint n)))
  have hQ := Ladic.openChart_nonGeneric_prime_ne_bot (reeIntermediateInverseNormalizationChart n) Q (hm.trans_ne hg)
  letI : Q.asIdeal.IsMaximal := Q.isPrime.isMaximal hQ
  let p := Q.asIdeal.under (reeQuotientInversePolynomialRing n)
  letI : p.IsMaximal := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal Q.asIdeal
  letI : Q.asIdeal.LiesOver p := Ideal.over_under _
  letI : (RingHom.ker φ).LiesOver Q.asIdeal := Ideal.over_under _
  letI : p.IsPrime := inferInstance
  letI : PerfectField p.ResidueField := reeQuotientInversePolynomialResidue_perfect n p
  letI : ((RingHom.ker φ).under (reeIntermediateInverseNormalization n)).IsPrime := Q.isPrime
  letI : PerfectField ((RingHom.ker φ).under (reeIntermediateInverseNormalization n)).ResidueField :=
    perfectResidueOfFinite (reeQuotientInversePolynomialRing n) (reeIntermediateInverseNormalization n) p Q.asIdeal
  have hu := reeInverseFull_offMarked_upper_index_one n φ hb hx
  have hpoint := Ladic.spec_fieldPoint_eq_ker φ
  have hfull : reeQuotientInverseNormalizationChart n (⟨RingHom.ker φ, RingHom.ker_isPrime φ⟩ : PrimeSpectrum (reeQuotientInverseNormalization n)) = a (IsLocalRing.closedPoint K) :=
    congrArg (reeQuotientInverseNormalizationChart n) hpoint.symm
  have hf := Ladic.schemeStalkDifferentialLength_chart (reeQuotientCurve n)
    (Spec.map (CommRingCat.ofHom (algebraMap (reeQuotientInversePolynomialRing n) (reeQuotientInverseNormalization n))))
    (reeQuotientInverseNormalizationChart n) (reeQuotientInverseAffineBaseChart n)
    (reeQuotientInverseNormalizationChart_over n)
    (⟨RingHom.ker φ, RingHom.ker_isPrime φ⟩ : PrimeSpectrum (reeQuotientInverseNormalization n))
  have hi := Ladic.schemeStalkDifferentialLength_chart (reeIntermediateCurve n)
    (Spec.map (CommRingCat.ofHom (algebraMap (reeQuotientInversePolynomialRing n) (reeIntermediateInverseNormalization n))))
    (reeIntermediateInverseNormalizationChart n) (reeQuotientInverseAffineBaseChart n)
    (reeIntermediateInverseNormalizationChart_over n) Q
  have hs := inverseNativeDifferentialComparison n
    (⟨RingHom.ker φ, RingHom.ker_isPrime φ⟩ : PrimeSpectrum (reeQuotientInverseNormalization n)) hu
  exact (congrArg (Ladic.schemeStalkDifferentialLength (reeQuotientCurve n)) hfull).symm.trans
    (hf.trans (hs.trans (hi.symm.trans
      (congrArg (Ladic.schemeStalkDifferentialLength (reeIntermediateCurve n)) hm))))

theorem reeFullQuotient_offMarked_differential_length_eq_intermediate (n : ℕ)
    (x : gluedScheme n) (hb : reeQuotientCurve n x ≠ genericPoint (gluedBaseScheme n))
    (hx : reeQuotientCurve n x ≠ reeQuotientCurve n (markedPoint n)) :
    Ladic.schemeStalkDifferentialLength (reeQuotientCurve n) x =
      Ladic.schemeStalkDifferentialLength (reeIntermediateCurve n) (gluedCoverMap n x) := by
  have he := reeActualResiduePoint_apply n x
  let p := (gluedScheme n).fromSpecResidueField x
  have hp : Ladic.schemeStalkDifferentialLength (reeQuotientCurve n) (p (IsLocalRing.closedPoint ((gluedScheme n).residueField x))) =
      Ladic.schemeStalkDifferentialLength (reeIntermediateCurve n) (gluedCoverMap n (p (IsLocalRing.closedPoint ((gluedScheme n).residueField x)))) := by
    have hbg : reeQuotientCurve n (p (IsLocalRing.closedPoint ((gluedScheme n).residueField x))) ≠ genericPoint (gluedBaseScheme n) :=
      (congrArg (reeQuotientCurve n) he).trans_ne hb
    have hxg : reeQuotientCurve n (p (IsLocalRing.closedPoint ((gluedScheme n).residueField x))) ≠ reeQuotientCurve n (markedPoint n) :=
      (congrArg (reeQuotientCurve n) he).trans_ne hx
    rcases reeQuotientNormalization_fieldPoint_factors n p with ⟨φ, hφ⟩ | ⟨φ, hφ⟩
    · rw [← hφ] at hbg hxg ⊢
      exact reeOrdinaryFull_offMarked_differential_length n φ hbg hxg
    · rw [← hφ] at hbg hxg ⊢
      exact reeInverseFull_offMarked_differential_length n φ hbg hxg
  exact (congrArg (Ladic.schemeStalkDifferentialLength (reeQuotientCurve n)) he).symm.trans
    (hp.trans (congrArg (fun y => Ladic.schemeStalkDifferentialLength (reeIntermediateCurve n) (gluedCoverMap n y)) he))

theorem reeFullQuotient_offMarked_tame_differential_length (n : ℕ)
    (x : gluedScheme n) (hb : reeQuotientCurve n x ≠ genericPoint (gluedBaseScheme n))
    (hx : reeQuotientCurve n x ≠ reeQuotientCurve n (markedPoint n)) :
    Ladic.schemeStalkDifferentialLength (reeQuotientCurve n) x =
      ((Ladic.schemeStalkRamificationIndex (reeQuotientCurve n) x - 1 : ℕ) : ℕ∞) := by
  rw [reeFullQuotient_offMarked_differential_length_eq_intermediate n x hb hx,
    reeFullQuotient_offMarked_actual_index_eq_intermediate n x hb hx]
  apply reeIntermediateOffMarked_stalk_different_length n _ (reeFullPoint_projection_nonGeneric n x hb)
  exact (congrArg (fun f : gluedScheme n ⟶ gluedBaseScheme n => f x)
    (reeIntermediateCurve_factor n)).trans_ne hx

theorem reeFullQuotient_offMarked_branch_differential_length (n : ℕ)
    (x : gluedScheme n) (hb : reeQuotientCurve n x ∈ reeFullDifferentialBranchLocus n)
    (hx : reeQuotientCurve n x ≠ reeQuotientCurve n (markedPoint n)) :
    Ladic.schemeStalkDifferentialLength (reeQuotientCurve n) x = ((e n - 1 : ℕ) : ℕ∞) := by
  rw [reeFullQuotient_offMarked_tame_differential_length n x
    (reeFullDifferentialBranchLocus_nonGeneric n _ hb) hx,
    reeFullQuotient_offMarked_full_branch_index n x hb hx]

end Ree.RationalEquationField
