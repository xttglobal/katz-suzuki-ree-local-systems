/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.RingTheory.Finiteness.Projective
public import Mathlib.CategoryTheory.MorphismProperty.Retract

/-! A natural comparison checked on finite free modules extends to finite
projective modules. This is the retract argument needed for geometric
global-section comparison. -/

@[expose] public noncomputable section
universe u v w
namespace Ladic
open CategoryTheory

variable {R : Type u} [CommRing R]
  {C : Type v} [Category.{w} C] {F G : ModuleCat.{u} R ⥤ C}

/-- Finite projectivity extends a natural isomorphism criterion from finite
free modules to the module, using its split finite presentation. -/
theorem finiteProjectiveComparison_isIso (τ : F ⟶ G)
    (hfree : ∀ n : ℕ, IsIso (τ.app (ModuleCat.of R (Fin n → R))))
    (M : ModuleCat.{u} R) [Module.Finite R M] [Module.Projective R M] :
    IsIso (τ.app M) := by
  obtain ⟨n, f, g, _, _, hfg⟩ := Module.Finite.exists_comp_eq_id_of_projective R M
  let h : Retract M (ModuleCat.of R (Fin n → R)) :=
    { i := ModuleCat.ofHom g
      r := ModuleCat.ofHom f
      retract := by
        apply ModuleCat.hom_ext
        exact hfg }
  exact MorphismProperty.of_retract (P := MorphismProperty.isomorphisms C)
    (τ.retractArrowApp h) (hfree n)

end Ladic
