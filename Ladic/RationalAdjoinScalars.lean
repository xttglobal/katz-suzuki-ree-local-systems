/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.RationalGenerators

/-! Rational-base and constant-base adjoining agree once the rational
coordinate lies in the constant-generated field. -/
@[expose] public section
namespace Ladic
variable (k K : Type*) [Field k] [Field K] [Algebra k K]
  [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K]

theorem ratFunc_algebraMap_mem_adjoin_of_X_mem (s : Set K)
    (hX : algebraMap (RatFunc k) K RatFunc.X ∈ IntermediateField.adjoin k s)
    (b : RatFunc k) : algebraMap (RatFunc k) K b ∈ IntermediateField.adjoin k s := by
  let J := IntermediateField.adjoin k s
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

theorem adjoin_ratFunc_restrictScalars_eq_of_X_mem (s : Set K)
    (hX : algebraMap (RatFunc k) K RatFunc.X ∈ IntermediateField.adjoin k s) :
    (IntermediateField.adjoin (RatFunc k) s).restrictScalars k =
      IntermediateField.adjoin k s := by
  let J := IntermediateField.adjoin k s
  apply le_antisymm
  · intro z hz
    exact IntermediateField.adjoin_induction (RatFunc k)
      (p := fun z _ => z ∈ J)
      (fun z hz => IntermediateField.subset_adjoin k s hz)
      (ratFunc_algebraMap_mem_adjoin_of_X_mem k K s hX)
      (fun _ _ _ _ ha hb => J.add_mem ha hb)
      (fun _ _ ha => J.inv_mem ha)
      (fun _ _ _ _ ha hb => J.mul_mem ha hb) hz
  · apply IntermediateField.adjoin_le_iff.mpr
    intro z hz
    exact IntermediateField.subset_adjoin (RatFunc k) s hz

end Ladic
