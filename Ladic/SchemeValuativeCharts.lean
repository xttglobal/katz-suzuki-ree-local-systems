/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.AlgebraicGeometry.ValuativeCriterion

@[expose] public noncomputable section

namespace Ladic

open CategoryTheory AlgebraicGeometry

universe u

theorem fieldPoint_factors_binary {X U V : Scheme.{u}} (i : U ⟶ X) (j : V ⟶ X)
    [IsOpenImmersion i] [IsOpenImmersion j]
    (cover : ∀ x : X, (∃ u, i u = x) ∨ (∃ v, j v = x))
    {K : Type u} [Field K] (a : Spec (.of K) ⟶ X) :
    (∃ b, b ≫ i = a) ∨ (∃ b, b ≫ j = a) := by
  rcases cover (a default) with hi | hj
  · left
    have h : Set.range a ⊆ Set.range i := by
      rintro _ ⟨x, rfl⟩
      obtain ⟨u, hu⟩ := hi
      refine ⟨u, ?_⟩
      exact hu.trans (congrArg a (Subsingleton.elim _ _))
    exact ⟨IsOpenImmersion.lift i a h, IsOpenImmersion.lift_fac i a h⟩
  · right
    have h : Set.range a ⊆ Set.range j := by
      rintro _ ⟨x, rfl⟩
      obtain ⟨v, hv⟩ := hj
      refine ⟨v, ?_⟩
      exact hv.trans (congrArg a (Subsingleton.elim _ _))
    exact ⟨IsOpenImmersion.lift j a h, IsOpenImmersion.lift_fac j a h⟩

private theorem spec_comp {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    (f : B →+* C) (g : A →+* B) :
    Spec.map (CommRingCat.ofHom f) ≫ Spec.map (CommRingCat.ofHom g) =
      Spec.map (CommRingCat.ofHom (f.comp g)) :=
  (Spec.map_comp (CommRingCat.ofHom g) (CommRingCat.ofHom f)).symm

theorem ring_compatibility_of_spec_square
    {k A R K : Type u} [CommRing k] [CommRing A] [CommRing R] [CommRing K]
    (c : k →+* A) (α : A →+* K) (β : k →+* R) (ι : R →+* K)
    (h : Spec.map (CommRingCat.ofHom α) ≫ Spec.map (CommRingCat.ofHom c) =
      Spec.map (CommRingCat.ofHom ι) ≫ Spec.map (CommRingCat.ofHom β)) :
    α.comp c = ι.comp β := by
  rw [spec_comp, spec_comp] at h
  exact congrArg (fun f => f.hom) (Spec.map_injective h)

theorem scheme_lift_of_ring_alternative
    {k A B O R K : Type u} [CommRing k] [CommRing A] [CommRing B]
    [CommRing O] [CommRing R] [CommRing K]
    (cA : k →+* A) (cB : k →+* B) (u : A →+* O) (v : B →+* O)
    {X : Scheme.{u}} (jA : Spec (.of A) ⟶ X) (jB : Spec (.of B) ⟶ X)
    (f : X ⟶ Spec (.of k))
    (hA : jA ≫ f = Spec.map (CommRingCat.ofHom cA))
    (hB : jB ≫ f = Spec.map (CommRingCat.ofHom cB))
    (hglue : Spec.map (CommRingCat.ofHom u) ≫ jA =
      Spec.map (CommRingCat.ofHom v) ≫ jB)
    (α : A →+* K) (β : k →+* R) (ι : R →+* K)
    (h : (∃ a : A →+* R, a.comp cA = β ∧ ι.comp a = α) ∨
      (∃ (b : B →+* R) (γ : O →+* K),
        b.comp cB = β ∧ γ.comp u = α ∧ γ.comp v = ι.comp b)) :
    ∃ l : Spec (.of R) ⟶ X,
      Spec.map (CommRingCat.ofHom ι) ≫ l = Spec.map (CommRingCat.ofHom α) ≫ jA ∧
      l ≫ f = Spec.map (CommRingCat.ofHom β) := by
  rcases h with ⟨a, ha, hα⟩ | ⟨b, γ, hb, hγα, hγb⟩
  · refine ⟨Spec.map (CommRingCat.ofHom a) ≫ jA, ?_, ?_⟩
    · rw [← Category.assoc, spec_comp, hα]
    · rw [Category.assoc, hA, spec_comp, ha]
  · refine ⟨Spec.map (CommRingCat.ofHom b) ≫ jB, ?_, ?_⟩
    · rw [← Category.assoc, spec_comp, ← hγb, ← spec_comp,
        Category.assoc, ← hglue, ← Category.assoc, spec_comp, hγα]
    · rw [Category.assoc, hB, spec_comp, hb]

end Ladic
