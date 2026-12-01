/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.ComplementaryBaseLocalCharts
public import Ree.GrossWildAffineAction
public import Ladic.DedekindModelGeneric

/-! Canonical comparison of the inverse full-over-middle normalization
with the complementary local model, retaining its prime and the original
embedded equation field. -/
@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

attribute [local instance] complementaryLocal_baseField complementaryLocal_fractionAlgebra
  complementaryLocal_baseTower complementaryLocal_fraction complementaryLocal_fullAlgebra
  complementaryLocal_fullTower complementaryLocal_baseFullTower
  complementaryLocal_normalizationRing complementaryLocal_normalizationBaseAlgebra
  complementaryLocal_normalizationBaseSMul complementaryLocal_normalizationBaseModule
  complementaryLocal_normalizationBaseTower
attribute [local instance] complementaryChart_sourceAlgebra complementaryChart_sourceSMul
  complementaryChart_sourceModule

abbrev complementaryInverseMiddleLocalAlgebra (n : ℕ) (P : infinityChart n) (U : PrimeSpectrum (reeQuotientInverseNormalization n))
    (h : reeQuotientInverseNormalizationChart n U = infinityToGlued n P) : Algebra (reeIntermediateInverseNormalization n) (complementaryBaseLocalRing n (complementaryContractedBasePrime n P)) :=
  (complementaryInverseMiddleToLocal n P U h).toAlgebra

theorem complementaryInverseMiddleLocal_baseTower (n : ℕ) (P : infinityChart n) (U : PrimeSpectrum (reeQuotientInverseNormalization n))
    (h : reeQuotientInverseNormalizationChart n U = infinityToGlued n P) :
    letI := complementaryInverseMiddleLocalAlgebra n P U h
    letI : SMul (reeIntermediateInverseNormalization n) (complementaryBaseLocalRing n (complementaryContractedBasePrime n P)) := Algebra.toSMul
    letI : Module (reeIntermediateInverseNormalization n) (complementaryBaseLocalRing n (complementaryContractedBasePrime n P)) := Algebra.toModule
    IsScalarTower (reeIntermediateInverseNormalization n) (complementaryBaseLocalRing n (complementaryContractedBasePrime n P)) (Base n) := by
  letI := complementaryInverseMiddleLocalAlgebra n P U h
  letI : SMul (reeIntermediateInverseNormalization n) (complementaryBaseLocalRing n (complementaryContractedBasePrime n P)) := Algebra.toSMul
  letI : Module (reeIntermediateInverseNormalization n) (complementaryBaseLocalRing n (complementaryContractedBasePrime n P)) := Algebra.toModule
  exact IsScalarTower.of_algebraMap_eq' (complementaryInverseMiddleToLocal_embedding n P U h).symm

theorem complementaryInverseMiddleLocal_fieldTower (n : ℕ) (P : infinityChart n) (U : PrimeSpectrum (reeQuotientInverseNormalization n))
    (h : reeQuotientInverseNormalizationChart n U = infinityToGlued n P) :
    letI := complementaryInverseMiddleLocalAlgebra n P U h
    letI : SMul (reeIntermediateInverseNormalization n) (complementaryBaseLocalRing n (complementaryContractedBasePrime n P)) := Algebra.toSMul
    letI : Module (reeIntermediateInverseNormalization n) (complementaryBaseLocalRing n (complementaryContractedBasePrime n P)) := Algebra.toModule
    IsScalarTower (reeIntermediateInverseNormalization n) (complementaryBaseLocalRing n (complementaryContractedBasePrime n P)) (embeddedField n) := by
  letI := complementaryInverseMiddleLocalAlgebra n P U h
  letI : SMul (reeIntermediateInverseNormalization n) (complementaryBaseLocalRing n (complementaryContractedBasePrime n P)) := Algebra.toSMul
  letI : Module (reeIntermediateInverseNormalization n) (complementaryBaseLocalRing n (complementaryContractedBasePrime n P)) := Algebra.toModule
  letI := complementaryInverseMiddleLocal_baseTower n P U h
  apply IsScalarTower.of_algebraMap_eq'
  calc
    algebraMap (reeIntermediateInverseNormalization n) (embeddedField n) =
        (algebraMap (Base n) (embeddedField n)).comp (algebraMap (reeIntermediateInverseNormalization n) (Base n)) :=
      IsScalarTower.algebraMap_eq (reeIntermediateInverseNormalization n) (Base n) (embeddedField n)
    _ = (algebraMap (Base n) (embeddedField n)).comp
        ((algebraMap (complementaryBaseLocalRing n (complementaryContractedBasePrime n P)) (Base n)).comp (complementaryInverseMiddleToLocal n P U h)) :=
      congrArg (fun f : reeIntermediateInverseNormalization n →+* Base n => (algebraMap (Base n) (embeddedField n)).comp f)
        (complementaryInverseMiddleToLocal_embedding n P U h).symm
    _ = ((algebraMap (Base n) (embeddedField n)).comp
        (algebraMap (complementaryBaseLocalRing n (complementaryContractedBasePrime n P)) (Base n))).comp (complementaryInverseMiddleToLocal n P U h) :=
      (RingHom.comp_assoc _ _ _).symm
    _ = (algebraMap (complementaryBaseLocalRing n (complementaryContractedBasePrime n P)) (embeddedField n)).comp (complementaryInverseMiddleToLocal n P U h) :=
      congrArg (fun f : complementaryBaseLocalRing n (complementaryContractedBasePrime n P) →+* embeddedField n => f.comp (complementaryInverseMiddleToLocal n P U h))
        (IsScalarTower.algebraMap_eq (complementaryBaseLocalRing n (complementaryContractedBasePrime n P)) (Base n) (embeddedField n)).symm

abbrev complementaryInverseNormalizationMiddleAlgebra (n : ℕ) (P : infinityChart n) (U : PrimeSpectrum (reeQuotientInverseNormalization n))
    (h : reeQuotientInverseNormalizationChart n U = infinityToGlued n P) : Algebra (reeIntermediateInverseNormalization n) (complementaryLocalNormalization n (complementaryContractedBasePrime n P)) :=
  letI := complementaryInverseMiddleLocalAlgebra n P U h
  letI : SMul (reeIntermediateInverseNormalization n) (complementaryBaseLocalRing n (complementaryContractedBasePrime n P)) := Algebra.toSMul
  letI : Module (reeIntermediateInverseNormalization n) (complementaryBaseLocalRing n (complementaryContractedBasePrime n P)) := Algebra.toModule
  letI := complementaryInverseMiddleLocal_fieldTower n P U h
  ((integralClosure (complementaryBaseLocalRing n (complementaryContractedBasePrime n P)) (embeddedField n)).restrictScalars (reeIntermediateInverseNormalization n)).algebra

theorem complementaryInverseNormalizationMiddle_baseTower (n : ℕ) (P : infinityChart n) (U : PrimeSpectrum (reeQuotientInverseNormalization n))
    (h : reeQuotientInverseNormalizationChart n U = infinityToGlued n P) :
    letI := complementaryInverseMiddleLocalAlgebra n P U h
    letI : SMul (reeIntermediateInverseNormalization n) (complementaryBaseLocalRing n (complementaryContractedBasePrime n P)) := Algebra.toSMul
    letI : Module (reeIntermediateInverseNormalization n) (complementaryBaseLocalRing n (complementaryContractedBasePrime n P)) := Algebra.toModule
    letI := complementaryInverseNormalizationMiddleAlgebra n P U h
    letI : SMul (reeIntermediateInverseNormalization n) (complementaryLocalNormalization n (complementaryContractedBasePrime n P)) := Algebra.toSMul
    letI : Module (reeIntermediateInverseNormalization n) (complementaryLocalNormalization n (complementaryContractedBasePrime n P)) := Algebra.toModule
    IsScalarTower (reeIntermediateInverseNormalization n) (complementaryBaseLocalRing n (complementaryContractedBasePrime n P)) (complementaryLocalNormalization n (complementaryContractedBasePrime n P)) := by
  letI := complementaryInverseMiddleLocalAlgebra n P U h
  letI : SMul (reeIntermediateInverseNormalization n) (complementaryBaseLocalRing n (complementaryContractedBasePrime n P)) := Algebra.toSMul
  letI : Module (reeIntermediateInverseNormalization n) (complementaryBaseLocalRing n (complementaryContractedBasePrime n P)) := Algebra.toModule
  letI := complementaryInverseMiddleLocal_fieldTower n P U h
  letI := complementaryInverseNormalizationMiddleAlgebra n P U h
  letI : SMul (reeIntermediateInverseNormalization n) (complementaryLocalNormalization n (complementaryContractedBasePrime n P)) := Algebra.toSMul
  letI : Module (reeIntermediateInverseNormalization n) (complementaryLocalNormalization n (complementaryContractedBasePrime n P)) := Algebra.toModule
  apply IsScalarTower.of_algebraMap_eq
  intro a
  apply Subtype.ext
  exact IsScalarTower.algebraMap_apply (reeIntermediateInverseNormalization n) (complementaryBaseLocalRing n (complementaryContractedBasePrime n P)) (embeddedField n) a

variable (n : ℕ) (P : infinityChart n) (U : PrimeSpectrum (reeQuotientInverseNormalization n))
    (h : reeQuotientInverseNormalizationChart n U = infinityToGlued n P)
include h

def complementaryInverseFullToLocalNormalization : reeQuotientInverseNormalization n →+* complementaryLocalNormalization n (complementaryContractedBasePrime n P) :=
  letI := complementaryInverseMiddleLocalAlgebra n P U h
  letI : SMul (reeIntermediateInverseNormalization n) (complementaryBaseLocalRing n (complementaryContractedBasePrime n P)) := Algebra.toSMul
  letI : Module (reeIntermediateInverseNormalization n) (complementaryBaseLocalRing n (complementaryContractedBasePrime n P)) := Algebra.toModule
  letI := complementaryInverseMiddleLocal_fieldTower n P U h
  letI := complementaryInverseNormalizationMiddleAlgebra n P U h
  letI : SMul (reeIntermediateInverseNormalization n) (complementaryLocalNormalization n (complementaryContractedBasePrime n P)) := Algebra.toSMul
  letI : Module (reeIntermediateInverseNormalization n) (complementaryLocalNormalization n (complementaryContractedBasePrime n P)) := Algebra.toModule
  letI := complementaryInverseNormalizationMiddle_baseTower n P U h
  (Ladic.normalizationToLocalIntegralClosure (A := reeIntermediateInverseNormalization n) (D := complementaryBaseLocalRing n (complementaryContractedBasePrime n P))
    (B := reeQuotientInverseNormalization n) (L := embeddedField n)).toRingHom

theorem complementaryInverseFullToLocalNormalization_embedding (b : reeQuotientInverseNormalization n) :
    algebraMap (complementaryLocalNormalization n (complementaryContractedBasePrime n P)) (embeddedField n) (complementaryInverseFullToLocalNormalization n P U h b) =
      algebraMap (reeQuotientInverseNormalization n) (embeddedField n) b := rfl

theorem complementaryInverseFullToLocalNormalization_differentLength
    (Q : Ideal (complementaryLocalNormalization n (complementaryContractedBasePrime n P))) [Q.IsPrime] :
    Ladic.localizedDifferentLength (reeIntermediateInverseNormalization n) (reeQuotientInverseNormalization n)
      (Q.comap (complementaryInverseFullToLocalNormalization n P U h)) =
        complementaryLocalDifferentLength n (complementaryContractedBasePrime n P) Q := by
  letI := complementaryInverseMiddleLocalAlgebra n P U h
  letI : SMul (reeIntermediateInverseNormalization n) (complementaryBaseLocalRing n (complementaryContractedBasePrime n P)) := Algebra.toSMul
  letI : Module (reeIntermediateInverseNormalization n) (complementaryBaseLocalRing n (complementaryContractedBasePrime n P)) := Algebra.toModule
  letI := complementaryInverseMiddleLocal_baseTower n P U h
  letI := complementaryInverseMiddleLocal_fieldTower n P U h
  letI := complementaryInverseNormalizationMiddleAlgebra n P U h
  letI : SMul (reeIntermediateInverseNormalization n) (complementaryLocalNormalization n (complementaryContractedBasePrime n P)) := Algebra.toSMul
  letI : Module (reeIntermediateInverseNormalization n) (complementaryLocalNormalization n (complementaryContractedBasePrime n P)) := Algebra.toModule
  letI := complementaryInverseNormalizationMiddle_baseTower n P U h
  letI := complementaryInverseMiddleToLocal_localization n P U h
  have hl := Ladic.normalizationToLocalIntegralClosure_differentLength
    (A := reeIntermediateInverseNormalization n) (D := complementaryBaseLocalRing n (complementaryContractedBasePrime n P)) (B := reeQuotientInverseNormalization n)
    (K := Base n) (L := embeddedField n)
    ((IsLocalRing.maximalIdeal (complementaryBaseLocalRing n (complementaryContractedBasePrime n P))).comap (complementaryInverseMiddleToLocal n P U h)).primeCompl Q
  exact hl

theorem complementaryInverseFullToLocalNormalization_chart :
    Spec.map (CommRingCat.ofHom (complementaryInverseFullToLocalNormalization n P U h)) ≫
      reeQuotientInverseNormalizationChart n =
        Spec.map (CommRingCat.ofHom
          (complementaryLocalNormalizationMap n (complementaryContractedBasePrime n P)).toRingHom) ≫
            infinityToGlued n := by
  letI : IsFractionRing (complementaryLocalNormalization n (complementaryContractedBasePrime n P)) (embeddedField n) :=
    integralClosure.isFractionRing_of_finite_extension (Base n) (embeddedField n)
  have hb : (algebraMap (complementaryLocalNormalization n (complementaryContractedBasePrime n P)) (embeddedField n)).comp
      (complementaryInverseFullToLocalNormalization n P U h) =
        algebraMap (reeQuotientInverseNormalization n) (embeddedField n) := rfl
  have hi : (algebraMap (complementaryLocalNormalization n (complementaryContractedBasePrime n P)) (embeddedField n)).comp
      (complementaryLocalNormalizationMap n (complementaryContractedBasePrime n P)).toRingHom =
        algebraMap (infinityNormalization n) (embeddedField n) := rfl
  have hb0 : Spec.map (CommRingCat.ofHom (algebraMap (complementaryLocalNormalization n (complementaryContractedBasePrime n P)) (embeddedField n))) ≫
      Spec.map (CommRingCat.ofHom (complementaryInverseFullToLocalNormalization n P U h)) =
        Spec.map (CommRingCat.ofHom (algebraMap (reeQuotientInverseNormalization n) (embeddedField n))) :=
    (Spec.map_comp (CommRingCat.ofHom (complementaryInverseFullToLocalNormalization n P U h))
      (CommRingCat.ofHom (algebraMap (complementaryLocalNormalization n (complementaryContractedBasePrime n P)) (embeddedField n)))).symm.trans
        (congrArg (fun f : reeQuotientInverseNormalization n →+* embeddedField n => Spec.map (CommRingCat.ofHom f)) hb)
  have hi0 : Spec.map (CommRingCat.ofHom (algebraMap (complementaryLocalNormalization n (complementaryContractedBasePrime n P)) (embeddedField n))) ≫
      Spec.map (CommRingCat.ofHom
        (complementaryLocalNormalizationMap n (complementaryContractedBasePrime n P)).toRingHom) =
          infinityGenericPoint n :=
    (Spec.map_comp (CommRingCat.ofHom
        (complementaryLocalNormalizationMap n (complementaryContractedBasePrime n P)).toRingHom)
      (CommRingCat.ofHom (algebraMap (complementaryLocalNormalization n (complementaryContractedBasePrime n P)) (embeddedField n)))).symm.trans
        (congrArg (fun f : infinityNormalization n →+* embeddedField n => Spec.map (CommRingCat.ofHom f)) hi)
  have hbf : Spec.map (CommRingCat.ofHom (algebraMap (complementaryLocalNormalization n (complementaryContractedBasePrime n P)) (embeddedField n))) ≫
      (Spec.map (CommRingCat.ofHom (complementaryInverseFullToLocalNormalization n P U h)) ≫
        reeQuotientInverseNormalizationChart n) = equationGenericPoint n :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (fun f => f ≫ reeQuotientInverseNormalizationChart n) hb0).trans (reeQuotientInverseNormalizationChart_generic n))
  have hif : Spec.map (CommRingCat.ofHom (algebraMap (complementaryLocalNormalization n (complementaryContractedBasePrime n P)) (embeddedField n))) ≫
      (Spec.map (CommRingCat.ofHom
        (complementaryLocalNormalizationMap n (complementaryContractedBasePrime n P)).toRingHom) ≫
          infinityToGlued n) = equationGenericPoint n :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (fun f => f ≫ infinityToGlued n) hi0).trans (infinityToGlued_generic n))
  have he := hbf.trans hif.symm
  apply Ladic.hom_eq_of_generic_eq
  let e := Ladic.fractionGenericIso (.of (complementaryLocalNormalization n (complementaryContractedBasePrime n P))) (embeddedField n)
  apply (cancel_epi e.hom).mp
  simpa only [e, ← Category.assoc, Ladic.fractionGenericIso_chart] using he

theorem complementaryInverseFullToLocalNormalization_comap
    (Q : PrimeSpectrum (complementaryLocalNormalization n (complementaryContractedBasePrime n P)))
    (hQ : PrimeSpectrum.comap
      (complementaryLocalNormalizationMap n (complementaryContractedBasePrime n P)).toRingHom Q = P) :
    PrimeSpectrum.comap (complementaryInverseFullToLocalNormalization n P U h) Q = U := by
  apply (reeQuotientInverseNormalizationChart n).isOpenEmbedding.injective
  have hc := congrArg (fun f : Spec (.of (complementaryLocalNormalization n (complementaryContractedBasePrime n P))) ⟶ gluedScheme n => f Q)
    (complementaryInverseFullToLocalNormalization_chart n P U h)
  change reeQuotientInverseNormalizationChart n (PrimeSpectrum.comap (complementaryInverseFullToLocalNormalization n P U h) Q) =
    infinityToGlued n (PrimeSpectrum.comap
      (complementaryLocalNormalizationMap n (complementaryContractedBasePrime n P)).toRingHom Q) at hc
  exact hc.trans ((congrArg (infinityToGlued n) hQ).trans h.symm)

theorem complementaryInverse_native_different_length_eq_original_scheme_at_prime
    (Q : PrimeSpectrum (complementaryLocalNormalization n (complementaryContractedBasePrime n P)))
    (hQ : PrimeSpectrum.comap
      (complementaryLocalNormalizationMap n (complementaryContractedBasePrime n P)).toRingHom Q = P) :
    Ladic.localizedDifferentLength (reeIntermediateInverseNormalization n) (reeQuotientInverseNormalization n) U.asIdeal =
      Ladic.schemeStalkDifferentialLength (gluedCoverMap n) (reeQuotientInverseNormalizationChart n U) := by
  let f (V : PrimeSpectrum (reeQuotientInverseNormalization n)) : ℕ∞ :=
    letI : V.asIdeal.IsPrime := V.isPrime
    Ladic.localizedDifferentLength (reeIntermediateInverseNormalization n) (reeQuotientInverseNormalization n) V.asIdeal
  have hc := congrArg f (complementaryInverseFullToLocalNormalization_comap n P U h Q hQ)
  have hl := complementaryInverseFullToLocalNormalization_differentLength n P U h Q.asIdeal
  have hs := complementaryLocalDifferentLength_eq_original_scheme n (complementaryContractedBasePrime n P) Q.asIdeal
  change complementaryLocalDifferentLength n (complementaryContractedBasePrime n P) Q.asIdeal =
    Ladic.schemeStalkDifferentialLength (gluedCoverMap n)
      (infinityToGlued n (PrimeSpectrum.comap
        (complementaryLocalNormalizationMap n (complementaryContractedBasePrime n P)).toRingHom Q)) at hs
  have hp := (congrArg (infinityToGlued n) hQ).trans h.symm
  exact hc.symm.trans (hl.trans (hs.trans
    (congrArg (Ladic.schemeStalkDifferentialLength (gluedCoverMap n)) hp)))

theorem complementaryInverse_native_different_length_eq_original_scheme :
    Ladic.localizedDifferentLength (reeIntermediateInverseNormalization n) (reeQuotientInverseNormalization n) U.asIdeal =
      Ladic.schemeStalkDifferentialLength (gluedCoverMap n) (reeQuotientInverseNormalizationChart n U) :=
  (complementaryLocalNormalization_prime_exists n P).elim
    (fun Q hQ => complementaryInverse_native_different_length_eq_original_scheme_at_prime n P U h Q hQ)

end Ree.RationalEquationField
