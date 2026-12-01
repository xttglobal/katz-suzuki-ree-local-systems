/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.Topology.KrullDimension

@[expose] public section

namespace Ladic

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

theorem schemeDimension_eq_iSup_stalk (X : Scheme.{u}) :
    topologicalKrullDim X = ⨆ x : X, ringKrullDim (X.presheaf.stalk x) := by
  calc
    topologicalKrullDim X = Order.krullDim X :=
      Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := X))
    _ = ⨆ x : X, ringKrullDim (X.presheaf.stalk x) := by
      simp only [Order.krullDim_eq_iSup_coheight, ringKrullDim_stalk_eq_coheight]

theorem specStalk_dimension_le (R : CommRingCat.{u}) (d : ℕ) [Ring.KrullDimLE d R]
    (x : Spec R) : ringKrullDim ((Spec R).presheaf.stalk x) ≤ d := by
  rw [ringKrullDim_stalk_eq_coheight, ← idealHeight_eq_coheight R x]
  exact x.asIdeal.height_le_ringKrullDim_of_isPrime.trans
    (Ring.krullDimLE_iff.mp inferInstance)

theorem schemeDimension_le_of_binaryCover {A B X : Scheme.{u}}
    (i : A ⟶ X) (j : B ⟶ X) [IsOpenImmersion i] [IsOpenImmersion j]
    (cover : ∀ x : X, (∃ a, i a = x) ∨ (∃ b, j b = x)) (d : ℕ)
    (hA : ∀ a : A, ringKrullDim (A.presheaf.stalk a) ≤ d)
    (hB : ∀ b : B, ringKrullDim (B.presheaf.stalk b) ≤ d) :
    topologicalKrullDim X ≤ d := by
  rw [schemeDimension_eq_iSup_stalk]
  apply iSup_le
  intro x
  rcases cover x with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · exact (ringKrullDim_eq_of_ringEquiv
      (asIso (i.stalkMap a)).commRingCatIsoToRingEquiv).trans_le (hA a)
  · exact (ringKrullDim_eq_of_ringEquiv
      (asIso (j.stalkMap b)).commRingCatIsoToRingEquiv).trans_le (hB b)

end Ladic
