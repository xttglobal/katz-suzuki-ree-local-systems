/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.KummerCohomology
public import Ladic.CoefficientGlobalSections

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme
universe u v w r
namespace Ladic

/-- Surjectivity on terminal sections gives surjectivity on H⁰, using
the natural terminal-evaluation equivalence. -/
theorem sheafHZero_map_surjective_of_terminal
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    [HasSheafify J Ab.{w}] [HasExt.{r} (Sheaf J Ab.{w})]
    {T : C} (hT : IsTerminal T) {F G : Sheaf J Ab.{w}} (f : F ⟶ G)
    (hf : Function.Surjective (f.hom.app (op T))) :
    Function.Surjective (Sheaf.H.map.{r, w} f 0) := by
  intro y
  obtain ⟨x, hx⟩ := hf (Sheaf.H.equiv₀ G hT y)
  refine ⟨(Sheaf.H.equiv₀ F hT).symm x, ?_⟩
  apply (Sheaf.H.equiv₀ G hT).injective
  rw [← Sheaf.H.equiv₀_naturality]
  simpa only [AddEquiv.apply_symm_apply] using hx

/-- For the structural multiplicative group, divisibility of global
units makes nth power surjective on H⁰. -/
theorem proetaleMultiplicativePower_hZero_surjective
    (X : Scheme.{u}) (n : ℕ)
    (hroots : ∀ a : Γ(X, ⊤)ˣ, ∃ b : Γ(X, ⊤)ˣ, b ^ n = a) :
    Function.Surjective
      (Sheaf.H.map.{u + 1, u + 1} (largeProetaleMultiplicativePower X n) 0) := by
  apply sheafHZero_map_surjective_of_terminal (proetaleIdentityIsTerminal X)
  intro a
  change ULift.{u + 1} (Additive Γ(X, ⊤)ˣ) at a
  obtain ⟨b, hb⟩ := hroots a.down.toMul
  refine ⟨ULift.up (Additive.ofMul b), ?_⟩
  change ULift.up (Additive.ofMul (b ^ n)) = a
  rw [hb]
  rfl

set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
attribute [local irreducible] largeProetaleMultiplicativeGroup
  largeProetaleMultiplicativePower

/-- The Kummer H¹ inclusion is injective when global units have nth
roots. No Picard or change-of-site comparison is involved. -/
theorem proetaleKummerHOne_injective_of_global_roots
    (X : Scheme.{u}) (n : ℕ) (hn : 0 < n)
    (hnUnit : IsUnit (n : Γ(X, ⊤)))
    (hroots : ∀ a : Γ(X, ⊤)ˣ, ∃ b : Γ(X, ⊤)ˣ, b ^ n = a) :
    Function.Injective (Sheaf.H.map.{u + 1, u + 1}
      (kernel.ι (largeProetaleMultiplicativePower X n)) 1) := by
  have hsurj := proetaleMultiplicativePower_hZero_surjective X n hroots
  have hbefore := proetaleKummerCohomology_exact_before_boundary X n hn hnUnit 0
  have hafter := proetaleKummerCohomology_exact_after_boundary X n hn hnUnit 0
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨y, rfl⟩ := (hafter x).mp hx
  obtain ⟨z, rfl⟩ := hsurj y
  exact hbefore.apply_apply_eq_zero z

/-- The image consists exactly of the classes annihilated by n, stated
in the cohomology group of the structural multiplicative sheaf. -/
theorem proetaleKummerHOne_mem_image_iff
    (X : Scheme.{u}) (n : ℕ) (hn : 0 < n)
    (hnUnit : IsUnit (n : Γ(X, ⊤)))
    (x : Sheaf.H.{u + 1, u + 1} (largeProetaleMultiplicativeGroup X) 1) :
    (∃ y, Sheaf.H.map.{u + 1, u + 1}
      (kernel.ι (largeProetaleMultiplicativePower X n)) 1 y = x) ↔ n • x = 0 := by
  have h := proetaleKummerCohomology_exact_at_multiplicative X n hn hnUnit 1 x
  rw [proetaleMultiplicativePower_cohomology] at h
  exact h.symm

end Ladic
