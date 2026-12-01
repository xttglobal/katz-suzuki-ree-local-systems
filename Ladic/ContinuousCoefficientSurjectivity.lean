/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.PadicCoefficientSections
public import Mathlib.CategoryTheory.NatIso

@[expose] public noncomputable section
namespace Ladic

/-- A surjective map onto discrete coefficients has a continuous set-section,
so postcomposition is surjective on continuous coefficient functions. -/
theorem continuousMapCoefficientHom_surjective {U K L : Type*}
    [TopologicalSpace U] [CommRing K] [CommRing L]
    [TopologicalSpace K] [TopologicalSpace L] [IsTopologicalRing K] [IsTopologicalRing L]
    [DiscreteTopology L] (φ : K →+* L) (hφ : Continuous φ)
    (hs : Function.Surjective φ) :
    Function.Surjective (continuousMapCoefficientHom (U := U) φ hφ) := by
  choose s hs using hs
  intro f
  refine ⟨⟨fun x => s (f x), continuous_of_discreteTopology.comp f.continuous⟩, ?_⟩
  apply ContinuousMap.ext
  intro x
  exact hs (f x)

open CategoryTheory

theorem epi_map_of_natIso {C D : Type*} [Category C] [Category D]
    {F G : C ⥤ D} (e : F ≅ G) {X Y : C} (f : X ⟶ Y) [Epi (G.map f)] :
    Epi (F.map f) := by
  rw [← NatIso.naturality_2 e f]
  infer_instance

end Ladic
