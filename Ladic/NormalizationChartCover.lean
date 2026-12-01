/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.AlgebraicGeometry.PullbackCarrier

/-! An isomorphism with a pullback preserves precisely the preimage of the
base chart. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
universe u

theorem normalizationChart_mem_range {X Y U B : Scheme.{u}}
    (f : X ⟶ Y) (j : U ⟶ Y) (E : pullback f j ≅ B) (x : X) :
    (∃ b : B, (E.inv ≫ pullback.fst f j) b = x) ↔
      ∃ v : U, j v = f x := by
  have he : Set.range (E.inv ≫ pullback.fst f j) = Set.range (pullback.fst f j) := by
    ext z
    constructor
    · rintro ⟨b, rfl⟩
      exact ⟨E.inv b, rfl⟩
    · rintro ⟨v, hv⟩
      obtain ⟨b, hb⟩ := E.inv.surjective v
      refine ⟨b, ?_⟩
      change (pullback.fst f j) (E.inv b) = z
      rw [hb, hv]
  exact (Set.ext_iff.mp (he.trans (Scheme.Pullback.range_fst f j)) x)

theorem iso_comp_mem_range {U V Y : Scheme.{u}} (E : U ≅ V) (j : V ⟶ Y) (y : Y) :
    (∃ x : U, (E.hom ≫ j) x = y) ↔ ∃ x : V, j x = y := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨E.hom x, hx⟩
  · rintro ⟨x, hx⟩
    obtain ⟨z, hz⟩ := E.hom.surjective x
    refine ⟨z, ?_⟩
    change j (E.hom z) = y
    rw [hz, hx]

theorem affine_fieldPoint_factor {A : CommRingCat.{u}} {X : Scheme.{u}}
    (j : Spec A ⟶ X) {K : Type u} [Field K] (a : Spec (.of K) ⟶ X)
    (h : ∃ b : Spec (.of K) ⟶ Spec A, b ≫ j = a) :
    ∃ φ : A →+* K, Spec.map (CommRingCat.ofHom φ) ≫ j = a := by
  obtain ⟨b, hb⟩ := h
  obtain ⟨φ, rfl⟩ := Spec.map_surjective b
  exact ⟨φ.hom, hb⟩

end Ladic
