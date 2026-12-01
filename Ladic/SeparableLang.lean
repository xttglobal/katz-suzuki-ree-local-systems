/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.FieldTheory.SeparableClosure
public import Mathlib.Algebra.CharP.Algebra

@[expose] public section

open Polynomial

namespace Ladic

variable {B K : Type*} [Field B] [Field K] [Algebra B K]

/-- A Lang value separable over the base has only separable preimages.
The coefficient is allowed to lie in the relative separable closure. -/
theorem isSeparable_of_lang (p r : ℕ) [CharP K p] (hr : r ≠ 0)
    {x : K} (hx : IsSeparable B (x ^ p ^ r - x)) : IsSeparable B x := by
  let L := separableClosure B K
  letI : CharP L p := (algebraMap L K).charP (algebraMap L K).injective p
  let a : L := ⟨x ^ p ^ r - x, hx⟩
  let f : L[X] := X ^ p ^ r - X - C a
  have hp : ((p ^ r : ℕ) : L) = 0 := by
    rw [Nat.cast_pow, CharP.cast_eq_zero, zero_pow hr]
  have hf : f.Separable := by
    simp only [f, separable_def, derivative_sub, derivative_X_pow, hp,
      C_0, zero_mul, derivative_X, derivative_C, sub_zero, zero_sub]
    exact isCoprime_one_right.neg_right
  have he : aeval x f = 0 := by
    simp [f, a, L]
  have hs : IsSeparable L x := hf.of_dvd (minpoly.dvd L x he)
  exact IsSeparable.of_algebra_isSeparable_of_isSeparable B hs

/-- Taking a root of order invertible in the field preserves separability.
This also handles the zero root without a separability claim for X^m. -/
theorem isSeparable_of_power (m : ℕ) (hm : (m : K) ≠ 0)
    {x : K} (hx : IsSeparable B (x ^ m)) : IsSeparable B x := by
  by_cases hzero : x = 0
  · rw [hzero]
    simpa only [map_zero] using (isSeparable_algebraMap (F := B) (K := K) 0)
  let L := separableClosure B K
  let a : L := ⟨x ^ m, hx⟩
  have hmL : (m : L) ≠ 0 := by
    intro he
    apply hm
    simpa only [map_natCast, map_zero] using congrArg (algebraMap L K) he
  have ha : a ≠ 0 := by
    intro he
    exact pow_ne_zero m hzero (congrArg (fun t : L => (t : K)) he)
  have hf : (X ^ m - C a : L[X]).Separable := separable_X_pow_sub_C a hmL ha
  have he : aeval x (X ^ m - C a : L[X]) = 0 := by
    simp [a, L]
  have hs : IsSeparable L x := hf.of_dvd (minpoly.dvd L x he)
  exact IsSeparable.of_algebra_isSeparable_of_isSeparable B hs

end Ladic
