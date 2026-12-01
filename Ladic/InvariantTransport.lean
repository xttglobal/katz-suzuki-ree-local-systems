/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.InvariantSheaf
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers

@[expose] public section
open CategoryTheory Limits
universe v w w' z v' w''
namespace Ladic
variable {C : Type w} [Category.{w'} C] {J : GrothendieckTopology C}
  {R : Sheaf J RingCat.{v}} {G : Type z} [Group G] [Finite G]
  {M : SheafOfModules.{v} R} (ρ : G →* Aut M)
  {D : Type w''} [Category.{v'} D] (F : SheafOfModules.{v} R ⥤ D)
  [PreservesFiniteLimits F]

/-- Fixed morphisms factor through the image of the invariant sheaf under
any finite-limit-preserving functor. -/
noncomputable def invariantSheafTransportLift {N : D} (t : N ⟶ F.obj M)
    (ht : ∀ g, t ≫ F.map (ρ g).hom = t) : N ⟶ F.obj (invariantSheaf ρ) := by
  let p := Pi.lift (fun g : G => (ρ g).hom)
  let q := Pi.lift (fun _ : G => 𝟙 M)
  have h : t ≫ F.map p = t ≫ F.map q := by
    apply (isLimitOfPreserves F (limit.isLimit (Discrete.functor (fun _ : G => M)))).hom_ext
    intro ⟨g⟩
    change (t ≫ F.map p) ≫ F.map (Pi.π (fun _ : G => M) g) =
      (t ≫ F.map q) ≫ F.map (Pi.π (fun _ : G => M) g)
    simpa only [Category.assoc, ← F.map_comp, p, q, Pi.lift_π,
      F.map_id, Category.comp_id] using ht g
  exact (isLimitOfHasEqualizerOfPreservesLimit F p q).lift (Fork.ofι t h)

@[reassoc (attr := simp)]
theorem invariantSheafTransportLift_ι {N : D} (t : N ⟶ F.obj M)
    (ht : ∀ g, t ≫ F.map (ρ g).hom = t) :
    invariantSheafTransportLift ρ F t ht ≫ F.map (invariantSheafι ρ) = t := by
  exact (isLimitOfHasEqualizerOfPreservesLimit F _ _).fac _ WalkingParallelPair.zero
end Ladic
