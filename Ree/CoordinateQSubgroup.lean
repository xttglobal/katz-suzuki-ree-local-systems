/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.CoordinateBorelGroup
public import Mathlib.Algebra.Group.Subgroup.Finite

/-! The classical subgroup Q of Borel translations with A=0.
Its embedded Borel image has order q squared. -/
@[expose] public noncomputable section
namespace Ree

def coordinateQSubgroup (n : ℕ) : Subgroup (CoordinateBorelGroup n) :=
  (ThreeGroup.Qsub n (ReeField n)).map SemidirectProduct.inl

theorem mem_coordinateQSubgroup (n : ℕ) (g : CoordinateBorelGroup n) :
    g ∈ coordinateQSubgroup n ↔ g.right = 1 ∧ g.left.A = 0 := by
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨rfl, ThreeGroup.mem_Qsub.mp ha⟩
  · rintro ⟨hr, hA⟩
    refine ⟨g.left, ThreeGroup.mem_Qsub.mpr hA, ?_⟩
    apply SemidirectProduct.ext
    · rfl
    · exact hr.symm

private def coordinateQPairEquiv (n : ℕ) :
    ThreeGroup.Qsub n (ReeField n) ≃ ReeField n × ReeField n where
  toFun a := (a.val.B, a.val.C)
  invFun bc := ⟨⟨0, bc.1, bc.2⟩, ThreeGroup.mem_Qsub.mpr rfl⟩
  left_inv a := by
    apply Subtype.ext
    ext
    · exact (ThreeGroup.mem_Qsub.mp a.property).symm
    · rfl
    · rfl
  right_inv _ := rfl

theorem coordinateQ_card (n : ℕ) : Nat.card (ThreeGroup.Qsub n (ReeField n)) = q n ^ 2 := by
  rw [Nat.card_congr (coordinateQPairEquiv n), Nat.card_prod, reeField_card, pow_two]

theorem coordinateQSubgroup_card (n : ℕ) : Nat.card (coordinateQSubgroup n) = q n ^ 2 := by
  exact (Nat.card_congr ((ThreeGroup.Qsub n (ReeField n)).equivMapOfInjective
    SemidirectProduct.inl SemidirectProduct.inl_injective).toEquiv).symm.trans (coordinateQ_card n)

end Ree
