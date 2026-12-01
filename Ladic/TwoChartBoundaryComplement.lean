/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.Data.Set.Function

/-! The complement of a common open chart in two injectively embedded,
jointly covering charts is exactly the union of their local boundaries. -/

@[expose] public section
namespace Ladic

theorem twoChartBoundaryComplement
    {O A B P ZA ZB : Type*}
    (f : O → A) (g : O → B) (i : A → P) (j : B → P)
    (a : ZA → A) (b : ZB → B)
    (hi : Function.Injective i) (hj : Function.Injective j)
    (hcover : ∀ p, (∃ x, i x = p) ∨ (∃ y, j y = p))
    (hcommon : ∀ o, i (f o) = j (g o))
    (ha : Set.range a = (Set.range f)ᶜ)
    (hb : Set.range b = (Set.range g)ᶜ) :
    Set.range (i ∘ a) ∪ Set.range (j ∘ b) = (Set.range (i ∘ f))ᶜ := by
  ext p
  constructor
  · rintro (⟨z, rfl⟩ | ⟨z, rfl⟩) ⟨o, ho⟩
    · have hz : a z ∉ Set.range f := by
        change a z ∈ (Set.range f)ᶜ
        rw [← ha]
        exact ⟨z, rfl⟩
      exact hz ⟨o, hi ho⟩
    · have hz : b z ∉ Set.range g := by
        change b z ∈ (Set.range g)ᶜ
        rw [← hb]
        exact ⟨z, rfl⟩
      exact hz ⟨o, hj ((hcommon o).symm.trans ho)⟩
  · intro hp
    rcases hcover p with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · have hx : x ∉ Set.range f := by
        rintro ⟨o, rfl⟩
        exact hp ⟨o, rfl⟩
      change x ∈ (Set.range f)ᶜ at hx
      rw [← ha] at hx
      rcases hx with ⟨z, rfl⟩
      exact Or.inl ⟨z, rfl⟩
    · have hy : y ∉ Set.range g := by
        rintro ⟨o, rfl⟩
        exact hp ⟨o, hcommon o⟩
      change y ∈ (Set.range g)ᶜ at hy
      rw [← hb] at hy
      rcases hy with ⟨z, rfl⟩
      exact Or.inr ⟨z, rfl⟩

end Ladic
