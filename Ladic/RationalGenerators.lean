/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.FieldTheory.RatFunc.IntermediateField

@[expose] public section

namespace Ladic

variable (k K : Type*) [Field k] [Field K] [Algebra k K]
  [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K]

/-- A rational-base generating set already generates over constants if
the rational coordinate belongs to the field it generates. -/
theorem adjoin_top_of_ratFunc_generators (s : Set K)
    (hgen : IntermediateField.adjoin (RatFunc k) s = ⊤)
    (hX : algebraMap (RatFunc k) K RatFunc.X ∈ IntermediateField.adjoin k s) :
    IntermediateField.adjoin k s = ⊤ := by
  let J := IntermediateField.adjoin k s
  have hb (b : RatFunc k) : algebraMap (RatFunc k) K b ∈ J := by
    have hm : b ∈ IntermediateField.adjoin k ({RatFunc.X} : Set (RatFunc k)) := by
      rw [RatFunc.adjoin_X]
      trivial
    refine IntermediateField.adjoin_induction k
      (p := fun b _ => algebraMap (RatFunc k) K b ∈ J) ?_ ?_ ?_ ?_ ?_ hm
    · intro b hb
      rcases Set.mem_singleton_iff.mp hb with rfl
      exact hX
    · intro a
      rw [← IsScalarTower.algebraMap_apply k (RatFunc k) K]
      exact J.algebraMap_mem a
    · intro a b _ _ ha hb
      simpa only [map_add] using J.add_mem ha hb
    · intro a _ ha
      simpa only [map_inv₀] using J.inv_mem ha
    · intro a b _ _ ha hb
      simpa only [map_mul] using J.mul_mem ha hb
  apply top_unique
  intro z _
  have hz : z ∈ IntermediateField.adjoin (RatFunc k) s := by rw [hgen]; trivial
  exact IntermediateField.adjoin_induction (RatFunc k)
    (p := fun z _ => z ∈ J)
    (fun z hz => IntermediateField.subset_adjoin k s hz) hb
    (fun _ _ _ _ ha hb => J.add_mem ha hb)
    (fun _ _ ha => J.inv_mem ha)
    (fun _ _ _ _ ha hb => J.mul_mem ha hb) hz

end Ladic
