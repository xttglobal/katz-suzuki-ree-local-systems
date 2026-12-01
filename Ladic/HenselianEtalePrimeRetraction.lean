/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.HenselianLocalEtale
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal

@[expose] public section
open IsLocalRing
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- A residue-preserving pointed étale neighborhood of a henselian local
ring has a retraction inducing its specified prime. Stacks 04GG (1) ⇒ (8). -/
theorem henselianLocal_etale_prime_retraction (R T : Type u)
    [CommRing R] [HenselianLocalRing R] [CommRing T] [Algebra R T] [Algebra.Etale R T]
    (P : Ideal T) [P.IsPrime] [P.LiesOver (maximalIdeal R)]
    (hP : Function.Bijective (Ideal.ResidueField.mapₐ (maximalIdeal R) P
      (Algebra.ofId R T) (P.over_def (maximalIdeal R)))) :
    ∃ τ : T →ₐ[R] R, (maximalIdeal R).comap τ.toRingHom = P := by
  let e₀ : (R ⧸ maximalIdeal R) ≃ₐ[R] (maximalIdeal R).ResidueField :=
    AlgEquiv.ofBijective (IsScalarTower.toAlgHom R _ _)
      (maximalIdeal R).bijective_algebraMap_quotient_residueField
  let e₁ : (maximalIdeal R).ResidueField ≃ₐ[R] P.ResidueField :=
    AlgEquiv.ofBijective _ hP
  let f : T →ₐ[R] R ⧸ maximalIdeal R :=
    e₀.symm.toAlgHom.comp (e₁.symm.toAlgHom.comp (IsScalarTower.toAlgHom R T _))
  obtain ⟨τ, hτ⟩ := (henselianLocal_etale_comp_bijective R T).surjective f
  refine ⟨τ, ?_⟩
  ext t
  change τ t ∈ maximalIdeal R ↔ t ∈ P
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  have hval := DFunLike.congr_fun hτ t
  change Ideal.Quotient.mk (maximalIdeal R) (τ t) = f t at hval
  rw [hval]
  change e₀.symm (e₁.symm (algebraMap T P.ResidueField t)) = 0 ↔ t ∈ P
  rw [← map_zero e₀.symm, e₀.symm.injective.eq_iff,
    ← map_zero e₁.symm, e₁.symm.injective.eq_iff]
  exact Ideal.algebraMap_residueField_eq_zero

end Ladic
