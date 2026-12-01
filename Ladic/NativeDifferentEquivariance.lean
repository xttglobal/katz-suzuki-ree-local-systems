/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.RingTheory.DedekindDomain.Different

/-! The trace-dual different is preserved by compatible base-fixing
automorphisms of an integral closure and its fraction field. -/
@[expose] public noncomputable section
namespace Ladic
open Algebra Submodule
variable {A K B L : Type*} [CommRing A] [Field K] [CommRing B] [Field L]
  [Algebra A K] [Algebra A B] [Algebra B L] [Algebra K L] [Algebra A L]
  [IsScalarTower A K L] [IsScalarTower A B L]

private theorem one_mem_transport (ρ : B ≃ₐ[A] B) (σ : L ≃ₐ[K] L)
    (h : ∀ b, σ (algebraMap B L b) = algebraMap B L (ρ b))
    (x : L) (hx : x ∈ (1 : Submodule B L)) : σ x ∈ (1 : Submodule B L) := by
  obtain ⟨b, rfl⟩ := Submodule.mem_one.mp hx
  rw [h]
  exact Submodule.mem_one.mpr ⟨ρ b, rfl⟩

private theorem inverse_compatibility (ρ : B ≃ₐ[A] B) (σ : L ≃ₐ[K] L)
    (h : ∀ b, σ (algebraMap B L b) = algebraMap B L (ρ b)) :
    ∀ b, σ.symm (algebraMap B L b) = algebraMap B L (ρ.symm b) := by
  intro b
  apply σ.injective
  rw [σ.apply_symm_apply, h, ρ.apply_symm_apply]

private theorem traceDual_mem_transport (ρ : B ≃ₐ[A] B) (σ : L ≃ₐ[K] L)
    (h : ∀ b, σ (algebraMap B L b) = algebraMap B L (ρ b))
    (x : L) (hx : x ∈ Submodule.traceDual A K (1 : Submodule B L)) :
    σ x ∈ Submodule.traceDual A K (1 : Submodule B L) := by
  rw [Submodule.mem_traceDual] at hx ⊢
  intro y hy
  have hy' := one_mem_transport ρ.symm σ.symm (inverse_compatibility ρ σ h) y hy
  have ht : traceForm K L (σ x) y = traceForm K L x (σ.symm y) := by
    rw [traceForm_apply, traceForm_apply]
    calc
      Algebra.trace K L (σ x * y) = Algebra.trace K L (σ (x * σ.symm y)) := by
        rw [map_mul σ, σ.apply_symm_apply]
      _ = Algebra.trace K L (x * σ.symm y) := Algebra.trace_eq_of_algEquiv σ _
  rw [ht]
  exact hx _ hy'

variable [IsDomain A] [IsFractionRing A K] [IsFractionRing B L]
  [FiniteDimensional K L] [Algebra.IsSeparable K L] [IsIntegralClosure B A L]
  [IsIntegrallyClosed A] [IsDedekindDomain B] [Module.IsTorsionFree A B]

private theorem nativeDifferent_mem_iff (x : B) :
    x ∈ differentIdeal A B ↔
      ∀ y ∈ Submodule.traceDual A K (1 : Submodule B L),
        algebraMap B L x * y ∈ (1 : Submodule B L) := by
  have he : algebraMap B L x ∈ IsLocalization.coeSubmodule L (differentIdeal A B) ↔
      x ∈ differentIdeal A B := by
    rw [FractionalIdeal.mem_coeSubmodule]
    constructor
    · rintro ⟨z, hz, he⟩
      exact (FaithfulSMul.algebraMap_injective B L he) ▸ hz
    · intro hx
      exact ⟨x, hx, rfl⟩
  rw [coeSubmodule_differentIdeal A K] at he
  exact he.symm.trans Submodule.mem_div_iff_forall_mul_mem

include K L in
theorem nativeDifferent_mem_equiv (ρ : B ≃ₐ[A] B) (σ : L ≃ₐ[K] L)
    (h : ∀ b, σ (algebraMap B L b) = algebraMap B L (ρ b)) (x : B)
    (hx : x ∈ differentIdeal A B) : ρ x ∈ differentIdeal A B := by
  rw [nativeDifferent_mem_iff (K := K) (L := L)] at hx ⊢
  intro y hy
  have hy' := traceDual_mem_transport ρ.symm σ.symm (inverse_compatibility ρ σ h) y hy
  have hp := one_mem_transport ρ σ h _ (hx (σ.symm y) hy')
  simpa only [map_mul, h, σ.apply_symm_apply] using hp

include K L in
theorem nativeDifferent_map_equiv (ρ : B ≃ₐ[A] B) (σ : L ≃ₐ[K] L)
    (h : ∀ b, σ (algebraMap B L b) = algebraMap B L (ρ b)) :
    (differentIdeal A B).map ρ.toRingHom = differentIdeal A B := by
  apply le_antisymm
  · exact Ideal.map_le_iff_le_comap.mpr (fun x hx => nativeDifferent_mem_equiv ρ σ h x hx)
  · intro x hx
    have h' := nativeDifferent_mem_equiv ρ.symm σ.symm (inverse_compatibility ρ σ h) x hx
    have hm := Ideal.mem_map_of_mem ρ.toRingHom h'
    change ρ (ρ.symm x) ∈ (differentIdeal A B).map ρ.toRingHom at hm
    simpa only [ρ.apply_symm_apply] using hm

end Ladic
