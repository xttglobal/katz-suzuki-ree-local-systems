/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.TraceDualBaseLocalization

/-! The trace dual of a finite source algebra commutes with simultaneous
base and source localization, in the same fraction fields. -/
@[expose] public noncomputable section
namespace Ladic
open Algebra Module Submodule
set_option backward.isDefEq.respectTransparency false

variable {A A' B B' K L : Type*}
  [CommRing A] [CommRing A'] [CommRing B] [CommRing B'] [Field K] [Field L]
  [Algebra A A'] [Algebra A B] [Algebra A B'] [Algebra B B'] [Algebra A' B']
  [IsScalarTower A B B'] [IsScalarTower A A' B']
  [Algebra A K] [Algebra A' K] [IsScalarTower A A' K]
  [Algebra A L] [Algebra A' L] [Algebra B L] [Algebra B' L] [Algebra K L]
  [IsScalarTower A B L] [IsScalarTower A K L] [IsScalarTower A A' L]
  [IsScalarTower A' B' L] [IsScalarTower A' K L] [IsScalarTower B B' L]
  [Module.Finite A B] (M : Submonoid A) [IsLocalization M A']
  [IsLocalization (Algebra.algebraMapSubmonoid B M) B']

include M in
theorem mem_traceDual_one_baseLocalization_iff (x : L) :
    x ∈ Submodule.traceDual A' K (1 : Submodule B' L) ↔
      ∀ b : B, Algebra.traceForm K L x (algebraMap B L b) ∈ (algebraMap A' K).range := by
  constructor
  · intro hx b
    have h := (mem_traceDual_one_test x).mp hx (algebraMap B B' b)
    simpa only [← IsScalarTower.algebraMap_apply B B' L] using h
  · intro hx
    obtain ⟨r, g, hg⟩ := Module.Finite.exists_fin (R := A) (M := B)
    have hg' : Submodule.span A' (Set.range (fun i => algebraMap B B' (g i))) = ⊤ := by
      change Submodule.span A' (Set.range ((algebraMap B B') ∘ g)) = ⊤
      rw [Set.range_comp]
      exact span_eq_top_localization_localization A' M B' hg
    apply mem_traceDual_one_of_span (fun i => algebraMap B B' (g i)) hg' x
    intro i
    simpa only [← IsScalarTower.algebraMap_apply B B' L] using hx (g i)

include M in
/-- The localized trace dual is the extension of the global trace dual. -/
theorem traceDual_one_baseLocalization_span :
    Submodule.traceDual A' K (1 : Submodule B' L) =
      Submodule.span B' (Submodule.traceDual A K (1 : Submodule B L) : Set L) := by
  haveI : IsScalarTower A B' L := IsScalarTower.of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply A A' B',
      IsScalarTower.algebraMap_apply A A' L, IsScalarTower.algebraMap_apply A' B' L]
  apply le_antisymm
  · intro x hx
    obtain ⟨s, hs⟩ := traceDual_one_clear_denominators (A' := A') M x
      ((mem_traceDual_one_baseLocalization_iff (A' := A') (B := B) (B' := B') (K := K) M x).mp hx)
    have hu : IsUnit (algebraMap A B' (s : A)) := by
      rw [IsScalarTower.algebraMap_apply A A' B']
      exact (IsLocalization.map_units A' s).map (algebraMap A' B')
    have hm : algebraMap A B' (s : A) • x ∈
        Submodule.span B' (Submodule.traceDual A K (1 : Submodule B L) : Set L) := by
      rw [IsScalarTower.algebraMap_smul]
      exact Submodule.subset_span hs
    exact (Submodule.smul_mem_iff_of_isUnit _ hu).mp hm
  · apply Submodule.span_le.mpr
    intro x hx
    apply (mem_traceDual_one_baseLocalization_iff (A' := A') (B := B) (B' := B') (K := K) M x).mpr
    intro b
    obtain ⟨a, ha⟩ := (mem_traceDual_one_test x).mp hx b
    exact ⟨algebraMap A A' a, by rw [← IsScalarTower.algebraMap_apply A A' K, ha]⟩

end Ladic
