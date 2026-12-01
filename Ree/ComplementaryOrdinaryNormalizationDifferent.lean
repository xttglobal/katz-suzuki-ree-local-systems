/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.ComplementaryBaseLocalCharts
public import Ree.GrossWildAffineAction
public import Ladic.DedekindModelGeneric

/-! Canonical comparison of the ordinary full-over-middle normalization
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

abbrev complementaryOrdinaryMiddleLocalAlgebra (n : ℕ) (P : infinityChart n) (U : PrimeSpectrum (reeQuotientNormalization n))
    (h : reeQuotientNormalizationChart n U = infinityToGlued n P) : Algebra (reeIntermediateNormalization n) (complementaryBaseLocalRing n (complementaryContractedBasePrime n P)) :=
  (complementaryOrdinaryMiddleToLocal n P U h).toAlgebra

theorem complementaryOrdinaryMiddleLocal_baseTower (n : ℕ) (P : infinityChart n) (U : PrimeSpectrum (reeQuotientNormalization n))
    (h : reeQuotientNormalizationChart n U = infinityToGlued n P) :
    letI := complementaryOrdinaryMiddleLocalAlgebra n P U h
    letI : SMul (reeIntermediateNormalization n) (complementaryBaseLocalRing n (complementaryContractedBasePrime n P)) := Algebra.toSMul
    letI : Module (reeIntermediateNormalization n) (complementaryBaseLocalRing n (complementaryContractedBasePrime n P)) := Algebra.toModule
    IsScalarTower (reeIntermediateNormalization n) (complementaryBaseLocalRing n (complementaryContractedBasePrime n P)) (Base n) := by
  letI := complementaryOrdinaryMiddleLocalAlgebra n P U h
  letI : SMul (reeIntermediateNormalization n) (complementaryBaseLocalRing n (complementaryContractedBasePrime n P)) := Algebra.toSMul
  letI : Module (reeIntermediateNormalization n) (complementaryBaseLocalRing n (complementaryContractedBasePrime n P)) := Algebra.toModule
  exact IsScalarTower.of_algebraMap_eq' (complementaryOrdinaryMiddleToLocal_embedding n P U h).symm

theorem complementaryOrdinaryMiddleLocal_fieldTower (n : ℕ) (P : infinityChart n) (U : PrimeSpectrum (reeQuotientNormalization n))
    (h : reeQuotientNormalizationChart n U = infinityToGlued n P) :
    letI := complementaryOrdinaryMiddleLocalAlgebra n P U h
    letI : SMul (reeIntermediateNormalization n) (complementaryBaseLocalRing n (complementaryContractedBasePrime n P)) := Algebra.toSMul
    letI : Module (reeIntermediateNormalization n) (complementaryBaseLocalRing n (complementaryContractedBasePrime n P)) := Algebra.toModule
    IsScalarTower (reeIntermediateNormalization n) (complementaryBaseLocalRing n (complementaryContractedBasePrime n P)) (embeddedField n) := by
  letI := complementaryOrdinaryMiddleLocalAlgebra n P U h
  letI : SMul (reeIntermediateNormalization n) (complementaryBaseLocalRing n (complementaryContractedBasePrime n P)) := Algebra.toSMul
  letI : Module (reeIntermediateNormalization n) (complementaryBaseLocalRing n (complementaryContractedBasePrime n P)) := Algebra.toModule
  letI := complementaryOrdinaryMiddleLocal_baseTower n P U h
  apply IsScalarTower.of_algebraMap_eq'
  calc
    algebraMap (reeIntermediateNormalization n) (embeddedField n) =
        (algebraMap (Base n) (embeddedField n)).comp (algebraMap (reeIntermediateNormalization n) (Base n)) :=
      IsScalarTower.algebraMap_eq (reeIntermediateNormalization n) (Base n) (embeddedField n)
    _ = (algebraMap (Base n) (embeddedField n)).comp
        ((algebraMap (complementaryBaseLocalRing n (complementaryContractedBasePrime n P)) (Base n)).comp (complementaryOrdinaryMiddleToLocal n P U h)) :=
      congrArg (fun f : reeIntermediateNormalization n →+* Base n => (algebraMap (Base n) (embeddedField n)).comp f)
        (complementaryOrdinaryMiddleToLocal_embedding n P U h).symm
    _ = ((algebraMap (Base n) (embeddedField n)).comp
        (algebraMap (complementaryBaseLocalRing n (complementaryContractedBasePrime n P)) (Base n))).comp (complementaryOrdinaryMiddleToLocal n P U h) :=
      (RingHom.comp_assoc _ _ _).symm
    _ = (algebraMap (complementaryBaseLocalRing n (complementaryContractedBasePrime n P)) (embeddedField n)).comp (complementaryOrdinaryMiddleToLocal n P U h) :=
      congrArg (fun f : complementaryBaseLocalRing n (complementaryContractedBasePrime n P) →+* embeddedField n => f.comp (complementaryOrdinaryMiddleToLocal n P U h))
        (IsScalarTower.algebraMap_eq (complementaryBaseLocalRing n (complementaryContractedBasePrime n P)) (Base n) (embeddedField n)).symm

abbrev complementaryOrdinaryNormalizationMiddleAlgebra (n : ℕ) (P : infinityChart n) (U : PrimeSpectrum (reeQuotientNormalization n))
    (h : reeQuotientNormalizationChart n U = infinityToGlued n P) : Algebra (reeIntermediateNormalization n) (complementaryLocalNormalization n (complementaryContractedBasePrime n P)) :=
  letI := complementaryOrdinaryMiddleLocalAlgebra n P U h
  letI : SMul (reeIntermediateNormalization n) (complementaryBaseLocalRing n (complementaryContractedBasePrime n P)) := Algebra.toSMul
  letI : Module (reeIntermediateNormalization n) (complementaryBaseLocalRing n (complementaryContractedBasePrime n P)) := Algebra.toModule
  letI := complementaryOrdinaryMiddleLocal_fieldTower n P U h
  ((integralClosure (complementaryBaseLocalRing n (complementaryContractedBasePrime n P)) (embeddedField n)).restrictScalars (reeIntermediateNormalization n)).algebra

theorem complementaryOrdinaryNormalizationMiddle_baseTower (n : ℕ) (P : infinityChart n) (U : PrimeSpectrum (reeQuotientNormalization n))
    (h : reeQuotientNormalizationChart n U = infinityToGlued n P) :
    letI := complementaryOrdinaryMiddleLocalAlgebra n P U h
    letI : SMul (reeIntermediateNormalization n) (complementaryBaseLocalRing n (complementaryContractedBasePrime n P)) := Algebra.toSMul
    letI : Module (reeIntermediateNormalization n) (complementaryBaseLocalRing n (complementaryContractedBasePrime n P)) := Algebra.toModule
    letI := complementaryOrdinaryNormalizationMiddleAlgebra n P U h
    letI : SMul (reeIntermediateNormalization n) (complementaryLocalNormalization n (complementaryContractedBasePrime n P)) := Algebra.toSMul
    letI : Module (reeIntermediateNormalization n) (complementaryLocalNormalization n (complementaryContractedBasePrime n P)) := Algebra.toModule
    IsScalarTower (reeIntermediateNormalization n) (complementaryBaseLocalRing n (complementaryContractedBasePrime n P)) (complementaryLocalNormalization n (complementaryContractedBasePrime n P)) := by
  letI := complementaryOrdinaryMiddleLocalAlgebra n P U h
  letI : SMul (reeIntermediateNormalization n) (complementaryBaseLocalRing n (complementaryContractedBasePrime n P)) := Algebra.toSMul
  letI : Module (reeIntermediateNormalization n) (complementaryBaseLocalRing n (complementaryContractedBasePrime n P)) := Algebra.toModule
  letI := complementaryOrdinaryMiddleLocal_fieldTower n P U h
  letI := complementaryOrdinaryNormalizationMiddleAlgebra n P U h
  letI : SMul (reeIntermediateNormalization n) (complementaryLocalNormalization n (complementaryContractedBasePrime n P)) := Algebra.toSMul
  letI : Module (reeIntermediateNormalization n) (complementaryLocalNormalization n (complementaryContractedBasePrime n P)) := Algebra.toModule
  apply IsScalarTower.of_algebraMap_eq
  intro a
  apply Subtype.ext
  exact IsScalarTower.algebraMap_apply (reeIntermediateNormalization n) (complementaryBaseLocalRing n (complementaryContractedBasePrime n P)) (embeddedField n) a

variable (n : ℕ) (P : infinityChart n) (U : PrimeSpectrum (reeQuotientNormalization n))
    (h : reeQuotientNormalizationChart n U = infinityToGlued n P)
include h

def complementaryOrdinaryFullToLocalNormalization : reeQuotientNormalization n →+* complementaryLocalNormalization n (complementaryContractedBasePrime n P) :=
  letI := complementaryOrdinaryMiddleLocalAlgebra n P U h
  letI : SMul (reeIntermediateNormalization n) (complementaryBaseLocalRing n (complementaryContractedBasePrime n P)) := Algebra.toSMul
  letI : Module (reeIntermediateNormalization n) (complementaryBaseLocalRing n (complementaryContractedBasePrime n P)) := Algebra.toModule
  letI := complementaryOrdinaryMiddleLocal_fieldTower n P U h
  letI := complementaryOrdinaryNormalizationMiddleAlgebra n P U h
  letI : SMul (reeIntermediateNormalization n) (complementaryLocalNormalization n (complementaryContractedBasePrime n P)) := Algebra.toSMul
  letI : Module (reeIntermediateNormalization n) (complementaryLocalNormalization n (complementaryContractedBasePrime n P)) := Algebra.toModule
  letI := complementaryOrdinaryNormalizationMiddle_baseTower n P U h
  (Ladic.normalizationToLocalIntegralClosure (A := reeIntermediateNormalization n) (D := complementaryBaseLocalRing n (complementaryContractedBasePrime n P))
    (B := reeQuotientNormalization n) (L := embeddedField n)).toRingHom

theorem complementaryOrdinaryFullToLocalNormalization_embedding (b : reeQuotientNormalization n) :
    algebraMap (complementaryLocalNormalization n (complementaryContractedBasePrime n P)) (embeddedField n) (complementaryOrdinaryFullToLocalNormalization n P U h b) =
      algebraMap (reeQuotientNormalization n) (embeddedField n) b := rfl

theorem complementaryOrdinaryFullToLocalNormalization_differentLength
    (Q : Ideal (complementaryLocalNormalization n (complementaryContractedBasePrime n P))) [Q.IsPrime] :
    Ladic.localizedDifferentLength (reeIntermediateNormalization n) (reeQuotientNormalization n)
      (Q.comap (complementaryOrdinaryFullToLocalNormalization n P U h)) =
        complementaryLocalDifferentLength n (complementaryContractedBasePrime n P) Q := by
  letI := complementaryOrdinaryMiddleLocalAlgebra n P U h
  letI : SMul (reeIntermediateNormalization n) (complementaryBaseLocalRing n (complementaryContractedBasePrime n P)) := Algebra.toSMul
  letI : Module (reeIntermediateNormalization n) (complementaryBaseLocalRing n (complementaryContractedBasePrime n P)) := Algebra.toModule
  letI := complementaryOrdinaryMiddleLocal_baseTower n P U h
  letI := complementaryOrdinaryMiddleLocal_fieldTower n P U h
  letI := complementaryOrdinaryNormalizationMiddleAlgebra n P U h
  letI : SMul (reeIntermediateNormalization n) (complementaryLocalNormalization n (complementaryContractedBasePrime n P)) := Algebra.toSMul
  letI : Module (reeIntermediateNormalization n) (complementaryLocalNormalization n (complementaryContractedBasePrime n P)) := Algebra.toModule
  letI := complementaryOrdinaryNormalizationMiddle_baseTower n P U h
  letI := complementaryOrdinaryMiddleToLocal_localization n P U h
  have hl := Ladic.normalizationToLocalIntegralClosure_differentLength
    (A := reeIntermediateNormalization n) (D := complementaryBaseLocalRing n (complementaryContractedBasePrime n P)) (B := reeQuotientNormalization n)
    (K := Base n) (L := embeddedField n)
    ((IsLocalRing.maximalIdeal (complementaryBaseLocalRing n (complementaryContractedBasePrime n P))).comap (complementaryOrdinaryMiddleToLocal n P U h)).primeCompl Q
  exact hl

theorem complementaryOrdinaryFullToLocalNormalization_chart :
    Spec.map (CommRingCat.ofHom (complementaryOrdinaryFullToLocalNormalization n P U h)) ≫
      reeQuotientNormalizationChart n =
        Spec.map (CommRingCat.ofHom
          (complementaryLocalNormalizationMap n (complementaryContractedBasePrime n P)).toRingHom) ≫
            infinityToGlued n := by
  letI : IsFractionRing (complementaryLocalNormalization n (complementaryContractedBasePrime n P)) (embeddedField n) :=
    integralClosure.isFractionRing_of_finite_extension (Base n) (embeddedField n)
  have hb : (algebraMap (complementaryLocalNormalization n (complementaryContractedBasePrime n P)) (embeddedField n)).comp
      (complementaryOrdinaryFullToLocalNormalization n P U h) =
        algebraMap (reeQuotientNormalization n) (embeddedField n) := rfl
  have hi : (algebraMap (complementaryLocalNormalization n (complementaryContractedBasePrime n P)) (embeddedField n)).comp
      (complementaryLocalNormalizationMap n (complementaryContractedBasePrime n P)).toRingHom =
        algebraMap (infinityNormalization n) (embeddedField n) := rfl
  have hb0 : Spec.map (CommRingCat.ofHom (algebraMap (complementaryLocalNormalization n (complementaryContractedBasePrime n P)) (embeddedField n))) ≫
      Spec.map (CommRingCat.ofHom (complementaryOrdinaryFullToLocalNormalization n P U h)) =
        Spec.map (CommRingCat.ofHom (algebraMap (reeQuotientNormalization n) (embeddedField n))) :=
    (Spec.map_comp (CommRingCat.ofHom (complementaryOrdinaryFullToLocalNormalization n P U h))
      (CommRingCat.ofHom (algebraMap (complementaryLocalNormalization n (complementaryContractedBasePrime n P)) (embeddedField n)))).symm.trans
        (congrArg (fun f : reeQuotientNormalization n →+* embeddedField n => Spec.map (CommRingCat.ofHom f)) hb)
  have hi0 : Spec.map (CommRingCat.ofHom (algebraMap (complementaryLocalNormalization n (complementaryContractedBasePrime n P)) (embeddedField n))) ≫
      Spec.map (CommRingCat.ofHom
        (complementaryLocalNormalizationMap n (complementaryContractedBasePrime n P)).toRingHom) =
          infinityGenericPoint n :=
    (Spec.map_comp (CommRingCat.ofHom
        (complementaryLocalNormalizationMap n (complementaryContractedBasePrime n P)).toRingHom)
      (CommRingCat.ofHom (algebraMap (complementaryLocalNormalization n (complementaryContractedBasePrime n P)) (embeddedField n)))).symm.trans
        (congrArg (fun f : infinityNormalization n →+* embeddedField n => Spec.map (CommRingCat.ofHom f)) hi)
  have hbf : Spec.map (CommRingCat.ofHom (algebraMap (complementaryLocalNormalization n (complementaryContractedBasePrime n P)) (embeddedField n))) ≫
      (Spec.map (CommRingCat.ofHom (complementaryOrdinaryFullToLocalNormalization n P U h)) ≫
        reeQuotientNormalizationChart n) = equationGenericPoint n :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (fun f => f ≫ reeQuotientNormalizationChart n) hb0).trans (reeQuotientNormalizationChart_generic n))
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

theorem complementaryOrdinaryFullToLocalNormalization_comap
    (Q : PrimeSpectrum (complementaryLocalNormalization n (complementaryContractedBasePrime n P)))
    (hQ : PrimeSpectrum.comap
      (complementaryLocalNormalizationMap n (complementaryContractedBasePrime n P)).toRingHom Q = P) :
    PrimeSpectrum.comap (complementaryOrdinaryFullToLocalNormalization n P U h) Q = U := by
  apply (reeQuotientNormalizationChart n).isOpenEmbedding.injective
  have hc := congrArg (fun f : Spec (.of (complementaryLocalNormalization n (complementaryContractedBasePrime n P))) ⟶ gluedScheme n => f Q)
    (complementaryOrdinaryFullToLocalNormalization_chart n P U h)
  change reeQuotientNormalizationChart n (PrimeSpectrum.comap (complementaryOrdinaryFullToLocalNormalization n P U h) Q) =
    infinityToGlued n (PrimeSpectrum.comap
      (complementaryLocalNormalizationMap n (complementaryContractedBasePrime n P)).toRingHom Q) at hc
  exact hc.trans ((congrArg (infinityToGlued n) hQ).trans h.symm)

theorem complementaryOrdinary_native_different_length_eq_original_scheme_at_prime
    (Q : PrimeSpectrum (complementaryLocalNormalization n (complementaryContractedBasePrime n P)))
    (hQ : PrimeSpectrum.comap
      (complementaryLocalNormalizationMap n (complementaryContractedBasePrime n P)).toRingHom Q = P) :
    Ladic.localizedDifferentLength (reeIntermediateNormalization n) (reeQuotientNormalization n) U.asIdeal =
      Ladic.schemeStalkDifferentialLength (gluedCoverMap n) (reeQuotientNormalizationChart n U) := by
  let f (V : PrimeSpectrum (reeQuotientNormalization n)) : ℕ∞ :=
    letI : V.asIdeal.IsPrime := V.isPrime
    Ladic.localizedDifferentLength (reeIntermediateNormalization n) (reeQuotientNormalization n) V.asIdeal
  have hc := congrArg f (complementaryOrdinaryFullToLocalNormalization_comap n P U h Q hQ)
  have hl := complementaryOrdinaryFullToLocalNormalization_differentLength n P U h Q.asIdeal
  have hs := complementaryLocalDifferentLength_eq_original_scheme n (complementaryContractedBasePrime n P) Q.asIdeal
  change complementaryLocalDifferentLength n (complementaryContractedBasePrime n P) Q.asIdeal =
    Ladic.schemeStalkDifferentialLength (gluedCoverMap n)
      (infinityToGlued n (PrimeSpectrum.comap
        (complementaryLocalNormalizationMap n (complementaryContractedBasePrime n P)).toRingHom Q)) at hs
  have hp := (congrArg (infinityToGlued n) hQ).trans h.symm
  exact hc.symm.trans (hl.trans (hs.trans
    (congrArg (Ladic.schemeStalkDifferentialLength (gluedCoverMap n)) hp)))

theorem complementaryOrdinary_native_different_length_eq_original_scheme :
    Ladic.localizedDifferentLength (reeIntermediateNormalization n) (reeQuotientNormalization n) U.asIdeal =
      Ladic.schemeStalkDifferentialLength (gluedCoverMap n) (reeQuotientNormalizationChart n U) :=
  (complementaryLocalNormalization_prime_exists n P).elim
    (fun Q hQ => complementaryOrdinary_native_different_length_eq_original_scheme_at_prime n P U h Q hQ)

end Ree.RationalEquationField
