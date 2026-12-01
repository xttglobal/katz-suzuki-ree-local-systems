/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-! Separate one point from a finite-support total in an additive monoid. -/
@[expose] public noncomputable section
namespace Ladic
open scoped Classical BigOperators
variable {X M : Type*} [AddCommMonoid M] [TopologicalSpace M]

theorem finiteSupportSum_point_split (w : X → M) (S : Finset X)
    (hw : ∀ x ∉ S, w x = 0) (b : X) :
    w b + (∑' x : {x // x ≠ b}, w x.val) = ∑' x : X, w x := by
  have hz : ∀ x ∉ insert b (S.erase b), w x = 0 := by
    intro x hx
    apply hw x
    intro hs
    by_cases he : x = b
    · exact hx (Finset.mem_insert.mpr (Or.inl he))
    · exact hx (Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨he, hs⟩)))
  have hi : ∀ x ∉ S.erase b, ({x : X | x ≠ b} : Set X).indicator w x = 0 := by
    intro x hx
    by_cases he : x = b
    · simp [he]
    · have hs : x ∉ S := fun hs => hx (Finset.mem_erase.mpr ⟨he, hs⟩)
      simp [hw x hs]
  change w b + (∑' x : ({x : X | x ≠ b} : Set X), w x.val) = _
  rw [tsum_subtype, tsum_eq_sum hi, tsum_eq_sum hz,
    Finset.sum_insert (show b ∉ S.erase b by simp)]
  apply congrArg (fun m => w b + m)
  apply Finset.sum_congr rfl
  intro x hx
  simp [(Finset.mem_erase.mp hx).1]

end Ladic
