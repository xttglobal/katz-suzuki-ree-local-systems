/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.NativeDifferentEquivariance
public import Ladic.MonogenicLocalizedDifferent
public import Ladic.DvrIdealQuotientLength
public import Ladic.NormalizationGaloisOrbit

/-! An invariant ideal has equal localized quotient lengths at conjugate
primes. In particular, the different length is constant on a prime fiber
of a finite Galois integral closure. -/
@[expose] public noncomputable section
namespace Ladic

theorem localizedIdealLength_equiv {B : Type*} [CommRing B]
    (I : Ideal B) (ρ : B ≃+* B) (hI : I.map ρ = I)
    (P Q : Ideal B) [P.IsPrime] [Q.IsPrime] (hQP : Q = P.comap ρ) :
    Module.length (Localization.AtPrime Q)
        (Localization.AtPrime Q ⧸ I.map (algebraMap B (Localization.AtPrime Q))) =
      Module.length (Localization.AtPrime P)
        (Localization.AtPrime P ⧸ I.map (algebraMap B (Localization.AtPrime P))) := by
  let e := Localization.localRingEquiv Q P ρ hQP
  have he : e.toRingHom.comp (algebraMap B (Localization.AtPrime Q)) =
      (algebraMap B (Localization.AtPrime P)).comp ρ.toRingHom := by
    ext x
    exact Localization.localRingHom_to_map Q P ρ hQP x
  have heI : (I.map (algebraMap B (Localization.AtPrime Q))).map e =
      I.map (algebraMap B (Localization.AtPrime P)) := by
    change (I.map (algebraMap B (Localization.AtPrime Q))).map e.toRingHom = _
    have hI' : I.map ρ.toRingHom = I := hI
    rw [Ideal.map_map, he, ← Ideal.map_map, hI']
  have hl := ringEquiv_ideal_quotient_length e
    (I.map (algebraMap B (Localization.AtPrime Q)))
  rw [heI] at hl
  exact hl.symm

variable {A K B L : Type*} [CommRing A] [Field K] [CommRing B] [Field L]
  [Algebra A K] [Algebra A B] [Algebra B L] [Algebra K L] [Algebra A L]
  [IsScalarTower A K L] [IsScalarTower A B L]
  [IsDomain A] [IsFractionRing A K] [IsFractionRing B L]
  [FiniteDimensional K L] [Algebra.IsSeparable K L] [IsIntegralClosure B A L]
  [IsIntegrallyClosed A] [IsDedekindDomain B] [Module.IsTorsionFree A B]

include K L in
theorem localizedDifferentLength_equiv (ρ : B ≃ₐ[A] B) (σ : L ≃ₐ[K] L)
    (h : ∀ b, σ (algebraMap B L b) = algebraMap B L (ρ b))
    (P Q : Ideal B) [P.IsPrime] [Q.IsPrime] (hQP : Q = P.comap ρ.toRingHom) :
    localizedDifferentLength A B Q = localizedDifferentLength A B P := by
  exact localizedIdealLength_equiv (differentIdeal A B) ρ.toRingEquiv
    (nativeDifferent_map_equiv ρ σ h) P Q hQP

include K L in
theorem localizedDifferentLength_galois_fiber [IsGalois K L]
    (P Q : Ideal B) [P.IsPrime] [Q.IsPrime] (hPQ : P.under A = Q.under A) :
    localizedDifferentLength A B P = localizedDifferentLength A B Q := by
  obtain ⟨σ, hσ⟩ := normalization_primes_galois_orbit A K L B P Q hPQ
  exact localizedDifferentLength_equiv (galRestrict A K L B σ) σ
    (fun b => (algebraMap_galRestrict_apply A σ b).symm) Q P hσ.symm

end Ladic
