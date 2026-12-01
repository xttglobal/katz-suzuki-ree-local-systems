/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.RingTheory.DedekindDomain.Different
public import Mathlib.RingTheory.Localization.Integer
public import Mathlib.RingTheory.Localization.Finiteness

/-! Trace-dual localization begins with a common-denominator argument on a
finite module, rather than finiteness at an individual source prime. -/
@[expose] public noncomputable section
namespace Ladic
open Algebra Module Submodule
universe u v w
set_option backward.isDefEq.respectTransparency false

section Tests
variable {A K B L : Type*} [CommRing A] [Field K] [CommRing B] [Field L]
  [Algebra A K] [Algebra A B] [Algebra A L] [Algebra B L] [Algebra K L]
  [IsScalarTower A B L] [IsScalarTower A K L]

theorem mem_traceDual_one_test (x : L) :
    x ∈ Submodule.traceDual A K (1 : Submodule B L) ↔
      ∀ b : B, Algebra.traceForm K L x (algebraMap B L b) ∈ (algebraMap A K).range := by
  simp only [Submodule.mem_traceDual, Submodule.mem_one, forall_exists_index,
    forall_apply_eq_imp_iff]

theorem mem_traceDual_one_of_span {ι : Type*} (g : ι → B)
    (hg : Submodule.span A (Set.range g) = ⊤) (x : L)
    (hx : ∀ i, Algebra.traceForm K L x (algebraMap B L (g i)) ∈ (algebraMap A K).range) :
    x ∈ Submodule.traceDual A K (1 : Submodule B L) := by
  let f : B →ₗ[A] K := ((Algebra.traceForm K L x).restrictScalars A).comp
    (IsScalarTower.toAlgHom A B L).toLinearMap
  have hspan : Submodule.span A (Set.range g) ≤ (1 : Submodule A K).comap f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact (Submodule.mem_one.mpr (hx i))
  rw [hg] at hspan
  apply (mem_traceDual_one_test x).mpr
  intro b
  exact (Submodule.mem_one.mp (hspan Submodule.mem_top))

end Tests

section Denominators
variable {A A' K B L : Type*} [CommRing A] [CommRing A'] [Field K] [CommRing B] [Field L]
  [Algebra A A'] [Algebra A K] [Algebra A' K] [IsScalarTower A A' K]
  [Algebra A B] [Algebra A L] [Algebra B L] [Algebra K L]
  [IsScalarTower A B L] [IsScalarTower A K L] [Module.Finite A B]
  (M : Submonoid A) [IsLocalization M A']

/-- A single base denominator clears every trace pairing with the finite source algebra. -/
theorem traceDual_one_clear_denominators (x : L)
    (hx : ∀ b : B, Algebra.traceForm K L x (algebraMap B L b) ∈ (algebraMap A' K).range) :
    ∃ s : M, (s : A) • x ∈ Submodule.traceDual A K (1 : Submodule B L) := by
  classical
  obtain ⟨r, g, hg⟩ := Module.Finite.exists_fin (R := A) (M := B)
  choose a ha using fun i : Fin r => hx (g i)
  obtain ⟨s, hs⟩ := IsLocalization.exist_integer_multiples_of_finite M a
  refine ⟨s, mem_traceDual_one_of_span g hg _ ?_⟩
  intro i
  obtain ⟨b, hb⟩ := hs i
  refine ⟨b, ?_⟩
  calc
    algebraMap A K b = algebraMap A' K ((s : A) • a i) := by
      rw [← hb, ← IsScalarTower.algebraMap_apply A A' K]
    _ = (s : A) • Algebra.traceForm K L x (algebraMap B L (g i)) := by
      rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply, ha,
        Algebra.smul_def]
    _ = Algebra.traceForm K L ((s : A) • x) (algebraMap B L (g i)) := by
      rw [← IsScalarTower.algebraMap_smul K (s : A) x,
        LinearMap.map_smul, LinearMap.smul_apply,
        IsScalarTower.algebraMap_smul]

end Denominators
end Ladic
