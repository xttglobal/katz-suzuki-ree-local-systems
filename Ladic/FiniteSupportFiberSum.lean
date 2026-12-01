/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Reindex a finitely supported point weight by whole fibers. No
finiteness or cardinality assumption on those fibers is needed. -/
@[expose] public noncomputable section
namespace Ladic
open scoped Classical BigOperators
variable {X Y M : Type*} [AddCommMonoid M] [TopologicalSpace M]

theorem finiteSupportFiberSum_eq_filter (f : X → Y) (w : X → M) (S : Finset X)
    (hw : ∀ x ∉ S, w x = 0) (b : Y) :
    (∑' x : {x // f x = b}, w x.val) = ∑ x ∈ S with f x = b, w x := by
  change (∑' x : ({x : X | f x = b} : Set X), w x.val) = _
  rw [tsum_subtype]
  rw [tsum_eq_sum (s := S) (fun x hx => by simp [hw x hx])]
  simp only [Set.indicator, Set.mem_setOf_eq, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : f x = b <;> simp [hx]

theorem finiteSupportFiberSum_zero_off_image (f : X → Y) (w : X → M) (S : Finset X)
    (hw : ∀ x ∉ S, w x = 0) (b : Y) (hb : b ∉ S.image f) :
    (∑' x : {x // f x = b}, w x.val) = 0 := by
  have hz : ∀ x : {x // f x = b}, w x.val = 0 := fun x =>
    hw x.val (fun hx => hb (Finset.mem_image.mpr ⟨x.val, hx, x.property⟩))
  simp only [hz, tsum_zero]

theorem finiteSupportFiberSum_total (f : X → Y) (w : X → M) (S : Finset X)
    (hw : ∀ x ∉ S, w x = 0) :
    (∑' b : Y, ∑' x : {x // f x = b}, w x.val) = ∑' x : X, w x := by
  rw [tsum_eq_sum (finiteSupportFiberSum_zero_off_image f w S hw)]
  simp_rw [finiteSupportFiberSum_eq_filter f w S hw]
  rw [Finset.sum_fiberwise_of_maps_to (fun x hx => Finset.mem_image_of_mem f hx)]
  exact (tsum_eq_sum hw).symm

end Ladic
