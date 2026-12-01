/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.OriginalReeOrbitSumRationalNormalForm
import Ladic.RationalSimplePoleDegree

/-! The produced same full-Ree invariant has rational base extension
degree q^3+1. This supplies the field-generation comparison. -/
noncomputable section
namespace Ree.RationalEquationField
set_option autoImplicit false

theorem originalReeOrbitSumBase_finrank (n : ℕ) :
    Module.finrank (IntermediateField.adjoin (LaurentTower.Constants n)
      {originalReeOrbitSumBase n}) (Base n) = q n ^ 3 + 1 := by
  obtain ⟨p, hp, _, hd⟩ := originalReeOrbitSumBase_normal_form n
  have hp0 : p ≠ 0 := by
    intro hz
    rw [hz, Polynomial.natDegree_zero] at hd
    exact (Nat.ne_of_gt (Nat.pow_pos (q_pos n))) hd.symm
  have he := (Ladic.rationalSimplePole_finrank p hp0).trans
    (congrArg (fun d : ℕ => d + 1) hd)
  rw [← hp] at he
  exact he

end Ree.RationalEquationField
