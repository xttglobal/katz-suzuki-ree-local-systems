/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.RingTheory.Algebraic.Basic

/-! An affine linear expression fixes a transcendental element only
with identity coefficients. -/
@[expose] public section
namespace Ladic
open Polynomial

theorem affine_fixed_transcendental_coefficients {k K : Type*} [Field k] [Field K]
    [Algebra k K] {x : K} (hx : Transcendental k x) (a b : k)
    (he : algebraMap k K a * x + algebraMap k K b = x) : a = 1 ∧ b = 0 := by
  have hp : (C a * X + C b : k[X]) = X := by
    apply transcendental_iff_injective.mp hx
    simpa only [aeval_add, aeval_mul, aeval_C, aeval_X] using he
  exact ⟨by simpa using congrArg (fun p : k[X] => p.coeff 1) hp,
    by simpa using congrArg (fun p : k[X] => p.coeff 0) hp⟩

end Ladic
