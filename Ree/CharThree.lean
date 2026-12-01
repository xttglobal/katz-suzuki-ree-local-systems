/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Ree

variable {k : Type*} [CommRing k] [CharP k 3]

/-- A characteristic-three identity used by the tower modules. -/
theorem two_eq_neg_one : (2 : k) = -1 := by
  have h3 : ((3 : ℕ) : k) = 0 := (CharP.cast_eq_zero_iff k 3 3).mpr dvd_rfl
  push_cast at h3
  linear_combination h3

end Ree
