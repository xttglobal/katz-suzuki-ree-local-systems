/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.RationalWronskian
import Mathlib.RingTheory.Multiplicity

/-! Changing the target coordinate to its reciprocal preserves the
Wronskian divisor, including at poles of the original coordinate. -/

@[expose] public noncomputable section
namespace Ladic
open Polynomial

theorem rationalWronskian_inv_associated {K : Type*} [Field K]
    (f : RatFunc K) (hf : f ≠ 0) :
    Associated (rationalWronskian f⁻¹) (rationalWronskian f) := by
  obtain ⟨u, hu⟩ := (RatFunc.associated_denom_inv hf).symm
  have hcross : f⁻¹.num * f.num = f.denom * f⁻¹.denom := by
    apply (RatFunc.num_mul_eq_mul_denom_iff (RatFunc.num_ne_zero hf)).mpr
    conv_lhs => rw [← RatFunc.num_div_denom f, inv_div]
  have hn : f⁻¹.num = f.denom * (u : K[X]) := by
    apply mul_right_cancel₀ (RatFunc.num_ne_zero hf)
    rw [hcross, ← hu]
    ring
  have hw : rationalWronskian f⁻¹ =
      rationalWronskian f * (-(u : K[X])^2) := by
    simp only [rationalWronskian, hn, ← hu, wronskian, derivative_mul]
    ring
  rw [hw]
  exact associated_mul_unit_left _ _ ((u.isUnit.pow 2).neg)

theorem rationalWronskian_inv_rootMultiplicity {K : Type*} [Field K]
    (f : RatFunc K) (hf : f ≠ 0) (c : K) :
    (rationalWronskian f⁻¹).rootMultiplicity c =
      (rationalWronskian f).rootMultiplicity c := by
  classical
  have h := rationalWronskian_inv_associated f hf
  simp only [rootMultiplicity_eq_multiplicity, h.eq_zero_iff,
    multiplicity_eq_of_associated_right h]

end Ladic
