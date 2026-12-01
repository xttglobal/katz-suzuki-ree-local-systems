/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.IntegralSheaf
public import Mathlib.CategoryTheory.Endomorphism

@[expose] public section

/-! # Fixed sections as a sheaf

A finite group action on a sheaf of modules defines an equalizer sheaf of
fixed sections. We prove its universal property using sheaf morphisms. This
is the invariant-section construction needed for torsor descent.
-/

open CategoryTheory Limits
universe v w w' z
namespace Ladic

variable {C : Type w} [Category.{w'} C] {J : GrothendieckTopology C}
  {R : Sheaf J RingCat.{v}} {G : Type z} [Group G] [Finite G]
  {M : SheafOfModules.{v} R} (ρ : G →* Aut M)

/-- The sheaf of fixed sections of a finite group action on a module sheaf.
It is an equalizer of sheaves, not a prescribed numerical dimension. -/
noncomputable def invariantSheaf : SheafOfModules.{v} R :=
  equalizer (Pi.lift fun g : G => (ρ g).hom) (Pi.lift fun _ : G => 𝟙 M)

noncomputable def invariantSheafι : invariantSheaf ρ ⟶ M := equalizer.ι _ _

@[reassoc (attr := simp)]
theorem invariantSheafι_fixed (g : G) : invariantSheafι ρ ≫ (ρ g).hom = invariantSheafι ρ := by
  have h := congrArg (fun f => f ≫ Pi.π (fun _ : G => M) g)
    (equalizer.condition (Pi.lift fun g : G => (ρ g).hom) (Pi.lift fun _ : G => 𝟙 M))
  simpa only [invariantSheafι, invariantSheaf, Category.assoc, Pi.lift_π, Category.comp_id] using h

/-- Any invariant morphism factors through the fixed-section sheaf. -/
noncomputable def invariantSheafLift {N : SheafOfModules.{v} R} (f : N ⟶ M)
    (hf : ∀ g : G, f ≫ (ρ g).hom = f) : N ⟶ invariantSheaf ρ :=
  equalizer.lift f (by
    apply Pi.hom_ext
    intro g
    simp only [Category.assoc, Pi.lift_π, Category.comp_id]
    exact hf g)

@[reassoc (attr := simp)]
theorem invariantSheafLift_ι {N : SheafOfModules.{v} R} (f : N ⟶ M)
    (hf : ∀ g : G, f ≫ (ρ g).hom = f) :
    invariantSheafLift ρ f hf ≫ invariantSheafι ρ = f := equalizer.lift_ι _ _

theorem invariantSheaf_hom_ext {N : SheafOfModules.{v} R}
    {f g : N ⟶ invariantSheaf ρ} (h : f ≫ invariantSheafι ρ = g ≫ invariantSheafι ρ) :
    f = g := equalizer.hom_ext h

/-- The fixed-section construction has the expected universal property. -/
noncomputable def invariantSheafHomEquiv (N : SheafOfModules.{v} R) :
    (N ⟶ invariantSheaf ρ) ≃ {f : N ⟶ M // ∀ g : G, f ≫ (ρ g).hom = f} where
  toFun f := ⟨f ≫ invariantSheafι ρ, fun g => by simp⟩
  invFun f := invariantSheafLift ρ f.val f.property
  left_inv f := invariantSheaf_hom_ext ρ (by simp)
  right_inv f := Subtype.ext (by simp)

end Ladic
