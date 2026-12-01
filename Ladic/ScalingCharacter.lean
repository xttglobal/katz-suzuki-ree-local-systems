/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public noncomputable section

/-! # An additive character fixed by a nonidentity scalar is trivial -/

namespace Ladic

variable {k M : Type*} [Field k] [CommGroup M]

/-- Scaling invariance by a scalar other than one forces triviality. -/
theorem addChar_eq_one_of_scaling (χ : AddChar k M) (a : k) (ha : a ≠ 1)
    (hinv : ∀ x, χ (a*x) = χ x) : χ = 1 := by
  ext x
  have hne : a-1 ≠ 0 := sub_ne_zero.mpr ha
  have h := hinv (x/(a-1))
  have hx : a*(x/(a-1)) = x + x/(a-1) := by field_simp; ring
  rw [hx, χ.map_add_eq_mul] at h
  exact mul_right_cancel (h.trans (one_mul _).symm)

end Ladic
