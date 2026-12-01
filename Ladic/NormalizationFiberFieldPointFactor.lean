/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.NormalizationChartCover
public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion

/-! Original normalization chart range constructs field-point lifts in
the same full quotient fiber, rather than supplying a lift externally. -/
@[expose] public noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry
universe u

theorem normalizationChart_same_fiber_fieldPoint_factor
    {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    {X Y : Scheme.{u}} (f : X ⟶ Y) (j : Spec (.of A) ⟶ Y)
    (i : Spec (.of B) ⟶ X) [IsOpenImmersion i]
    (hs : i ≫ f = Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ j)
    (hr : ∀ x : X, (∃ z, i z = x) ↔ ∃ p, j p = f x)
    (P : PrimeSpectrum B) {K : Type u} [Field K] (a : Spec (.of K) ⟶ X)
    (hx : f (a (IsLocalRing.closedPoint K)) = f (i P)) :
    ∃ φ : B →+* K, Spec.map (CommRingCat.ofHom φ) ≫ i = a := by
  have hp : j (PrimeSpectrum.comap (algebraMap A B) P) = f (i P) :=
    (congrArg (fun g : Spec (.of B) ⟶ Y => g P) hs).symm
  have hmem : ∃ z, i z = a (IsLocalRing.closedPoint K) :=
    (hr _).mpr ⟨PrimeSpectrum.comap (algebraMap A B) P, hp.trans hx.symm⟩
  have hrange : Set.range a ⊆ Set.range i := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨z, hz⟩ := hmem
    exact ⟨z, hz.trans (congrArg a (Subsingleton.elim _ _))⟩
  exact affine_fieldPoint_factor i a
    ⟨IsOpenImmersion.lift i a hrange, IsOpenImmersion.lift_fac i a hrange⟩

end Ladic
