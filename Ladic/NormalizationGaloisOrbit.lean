/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.RingTheory.Invariant.Galois

/-! The prime fibers of a finite Galois normalization are Galois orbits,
stated using the contravariant prime-spectrum map. -/

@[expose] public noncomputable section
namespace Ladic
open scoped Pointwise

theorem normalization_primes_galois_orbit
    (A K L B : Type*) [CommRing A] [CommRing B] [Field K] [Field L]
    [Algebra A K] [IsFractionRing A K] [Algebra B L] [IsFractionRing B L]
    [Algebra A B] [Algebra K L] [Algebra A L]
    [IsScalarTower A K L] [IsScalarTower A B L]
    [IsIntegrallyClosed A] [IsIntegralClosure B A L]
    [FiniteDimensional K L] [IsGalois K L]
    (P Q : Ideal B) [P.IsPrime] [Q.IsPrime] (hPQ : P.under A = Q.under A) :
    ∃ σ : L ≃ₐ[K] L, Ideal.comap (galRestrict A K L B σ).toRingHom Q = P := by
  letI := IsIntegralClosure.MulSemiringAction A K L B
  letI := Algebra.isInvariant_of_isGalois A K L B
  letI : SMulCommClass (L ≃ₐ[K] L) A B :=
    ⟨fun g a b => (galRestrict A K L B g).toLinearEquiv.map_smul a b⟩
  obtain ⟨σ, hσ⟩ := Algebra.IsInvariant.exists_smul_of_under_eq A B (L ≃ₐ[K] L) P Q hPQ
  refine ⟨σ, ?_⟩
  rw [hσ]
  ext x
  change σ • x ∈ σ • P ↔ x ∈ P
  exact Ideal.smul_mem_pointwise_smul_iff

end Ladic
