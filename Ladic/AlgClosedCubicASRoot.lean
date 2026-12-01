/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic

namespace Ladic
open Polynomial
set_option autoImplicit false
variable {K : Type*} [Field K] [IsAlgClosed K]

theorem algClosedCubicASRoot (a : K) : ∃ z : K, z ^ 3 - z = a := by
  let p : K[X] := X ^ 3 - X - C a
  have hd : p.degree ≠ 0 := by
    intro he
    have hcoef : p.coeff 3 = 0 := Polynomial.coeff_eq_zero_of_degree_lt
      (by rw [he]; norm_num)
    have hcone : p.coeff 3 = 1 := by simp [p, Polynomial.coeff_X]
    exact one_ne_zero (hcone.symm.trans hcoef)
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root p hd
  have hzero : z ^ 3 - z - a = 0 := by
    simpa only [p, IsRoot.def, eval_sub, eval_pow, eval_X, eval_C] using hz
  exact ⟨z, sub_eq_zero.mp hzero⟩

end Ladic
