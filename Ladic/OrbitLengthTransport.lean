/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.DoubleCosetOrbitEquivalence
public import Mathlib.SetTheory.Cardinal.Finite

/-! Transport along equality of acting subgroups preserves orbit
cardinalities on the quotient of a fixed action space. -/

@[expose] public noncomputable section
namespace Ladic

theorem equiv_index_symm {α β : Type*} (e : α ≃ β) (f : β → ℕ) (g : α → ℕ)
    (h : ∀ x, f (e x) = g x) (y : β) : f y = g (e.symm y) :=
  (congrArg f (e.apply_symm_apply y)).symm.trans (h (e.symm y))

variable {G X : Type*} [Group G] [MulAction G X]

theorem subgroupOrbitQuotientCongr_length (H K : Subgroup G) (h : H = K)
    (x : Quotient (MulAction.orbitRel H X)) :
    Nat.card (MulAction.orbitRel.Quotient.orbit (subgroupOrbitQuotientCongr H K h x)) =
      Nat.card (MulAction.orbitRel.Quotient.orbit x) := by
  cases h
  rfl

end Ladic
