/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.TowerInvolutionInverse
public import Ree.TowerCoordinateTransport

@[expose] public section

namespace Ree.CoordinateChange

variable {K L : Type*} [Field K] [Field L]

theorem mapCoordinates_involution (f : K →+* L) (n : ℕ) (x : Coordinates K) :
    mapCoordinates f (involutionCoordinates n x) =
      involutionCoordinates n (mapCoordinates f x) := by
  apply Coordinates.ext <;>
    simp only [mapCoordinates, involutionCoordinates, auxiliary₁₀, auxiliary₉,
      auxiliary₈, auxiliary₇, auxiliary₆, auxiliary₅, auxiliary₄, auxiliaryV,
      auxiliary₃, auxiliary₂, auxiliary₁, map_div₀, map_add, map_sub, map_mul, map_pow]

variable (k : Type*) [Field k] [Algebra k K]

theorem involutionCoordinates_mem (J : IntermediateField k K) (n : ℕ)
    (x : Coordinates K) (hR : x.R ∈ J) (hU : x.U ∈ J) (hV : x.V ∈ J) :
    (involutionCoordinates n x).R ∈ J ∧ (involutionCoordinates n x).U ∈ J ∧
      (involutionCoordinates n x).V ∈ J := by
  let y : Coordinates J := ⟨⟨x.R, hR⟩, ⟨x.U, hU⟩, ⟨x.V, hV⟩⟩
  have he := mapCoordinates_involution J.val.toRingHom n y
  change mapCoordinates J.val.toRingHom (involutionCoordinates n y) =
    involutionCoordinates n x at he
  refine ⟨?_, ?_, ?_⟩
  · rw [← congrArg Coordinates.R he]
    exact (involutionCoordinates n y).R.property
  · rw [← congrArg Coordinates.U he]
    exact (involutionCoordinates n y).U.property
  · rw [← congrArg Coordinates.V he]
    exact (involutionCoordinates n y).V.property

theorem adjoin_involutionCoordinates [CharP K 3] (n : ℕ) (S : K)
    (x : Coordinates K) (hx : IsSolution n S x) (hd : auxiliary₈ n x ≠ 0) :
    IntermediateField.adjoin k
      ({(involutionCoordinates n x).R, (involutionCoordinates n x).U,
        (involutionCoordinates n x).V} : Set K) =
      IntermediateField.adjoin k ({x.R, x.U, x.V} : Set K) := by
  have step (y : Coordinates K) :
      IntermediateField.adjoin k
        ({(involutionCoordinates n y).R, (involutionCoordinates n y).U,
          (involutionCoordinates n y).V} : Set K) ≤
        IntermediateField.adjoin k ({y.R, y.U, y.V} : Set K) := by
    have hm := involutionCoordinates_mem k
      (IntermediateField.adjoin k ({y.R, y.U, y.V} : Set K)) n y
      (IntermediateField.subset_adjoin k _ (by simp))
      (IntermediateField.subset_adjoin k _ (by simp))
      (IntermediateField.subset_adjoin k _ (by simp))
    apply IntermediateField.adjoin_le_iff.mpr
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl
    · exact hm.1
    · exact hm.2.1
    · exact hm.2.2
  refine le_antisymm (step x) ?_
  simpa only [involutionCoordinates_involutive n S x hx hd] using
    step (involutionCoordinates n x)

end Ree.CoordinateChange
