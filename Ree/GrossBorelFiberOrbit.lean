/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.GrossBorelAffineAction
public import Ladic.NormalizationGaloisOrbit

@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry

theorem infinityIntegralAutomorphism_eq_galRestrict (n : ℕ)
    (σ : embeddedField n ≃ₐ[Base n] embeddedField n) :
    infinityIntegralAutomorphism n σ =
      galRestrict (infinityBase n) (Base n) (embeddedField n) (infinityNormalization n) σ := by
  apply AlgEquiv.ext
  intro x
  apply Subtype.val_injective
  exact (algebraMap_galRestrict_apply (infinityBase n) σ x).symm

theorem infinity_same_fiber_borel_orbit (n : ℕ) (p q : infinityChart n)
    (hpq : infinityCoverMap n p = infinityCoverMap n q) :
    ∃ b : BorelGroup n, (matrixCurveAction n (matrixGroupBorel n b)).hom
      (infinityToGlued n q) = infinityToGlued n p := by
  letI : IsFractionRing (infinityNormalization n) (embeddedField n) :=
    IsIntegralClosure.isFractionRing_of_finite_extension (infinityBase n) (Base n)
      (embeddedField n) (infinityNormalization n)
  have hPQ : p.asIdeal.under (infinityBase n) = q.asIdeal.under (infinityBase n) :=
    congrArg PrimeSpectrum.asIdeal hpq
  obtain ⟨σ, hσ⟩ := Ladic.normalization_primes_galois_orbit
    (infinityBase n) (Base n) (embeddedField n) (infinityNormalization n)
    p.asIdeal q.asIdeal hPQ
  let b := (borelGaloisEquiv n).symm σ⁻¹
  have hb : (borelGaloisEquiv n b)⁻¹ = σ := by
    rw [MulEquiv.apply_symm_apply, inv_inv]
  have he : Spec.map (CommRingCat.ofHom (infinityBorelAutomorphism n b).toRingHom) q = p := by
    apply PrimeSpectrum.ext
    change Ideal.comap (infinityBorelAutomorphism n b).toRingHom q.asIdeal = p.asIdeal
    unfold infinityBorelAutomorphism
    rw [hb, infinityIntegralAutomorphism_eq_galRestrict]
    exact hσ
  refine ⟨b, ?_⟩
  have hc := congrArg (fun k : infinityChart n ⟶ gluedScheme n => k q)
    (matrixCurveAction_borel_infinity n b)
  exact hc.trans (congrArg (infinityToGlued n) he)

end Ree.RationalEquationField
