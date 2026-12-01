/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.Algebra.Module.Basic
public import Mathlib.Algebra.Group.Units.Equiv

@[expose] public noncomputable section

namespace Ladic

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- A section is a frame precisely when scalar multiplication identifies
the coefficient ring with the module. -/
def IsModuleFrame (x : M) : Prop := Function.Bijective (fun r : R => r • x)

theorem IsModuleFrame.unit_smul {x : M} (hx : IsModuleFrame (R := R) x) (u : Rˣ) :
    IsModuleFrame (R := R) ((u : R) • x) := by
  simpa only [IsModuleFrame, Function.comp_def, Units.mulRight_apply, mul_smul] using
    hx.comp u.mulRight.bijective

/-- Two rank-one bases differ by a unique unit, not merely a scalar. -/
theorem IsModuleFrame.existsUnique_unit_smul {x y : M}
    (hx : IsModuleFrame (R := R) x) (hy : IsModuleFrame (R := R) y) :
    ∃! u : Rˣ, (u : R) • x = y := by
  obtain ⟨r, hr⟩ := hx.2 y
  obtain ⟨t, ht⟩ := hy.2 x
  have htr : t * r = 1 := hx.1 (by simpa [mul_smul, hr, one_smul] using ht)
  let u : Rˣ := ⟨r, t, by simpa [mul_comm] using htr, htr⟩
  refine ⟨u, hr, ?_⟩
  intro v hv
  apply Units.ext
  exact hx.1 (hv.trans hr.symm)

end Ladic
