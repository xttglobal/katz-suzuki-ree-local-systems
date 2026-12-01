/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination

/-! The finite Frobenius sum supplies the scalar Artin--Schreier root
and its original additive restriction law. -/
noncomputable section
namespace Ladic
variable {A B : Type*} [CommRing A] [CommRing B] [CharP A 3]
local instance instFactPrimeThreeFrobeniusTrace : Fact (Nat.Prime 3) := ⟨by decide⟩

 def nativeFrobeniusTraceScalar (d : ℕ) (x : A) : A :=
  ∑ i ∈ Finset.range d, x ^ (3 ^ i)

 theorem nativeFrobeniusTraceScalar_add (d : ℕ) (x y : A) :
    nativeFrobeniusTraceScalar d (x + y) =
      nativeFrobeniusTraceScalar d x + nativeFrobeniusTraceScalar d y := by
  simp only [nativeFrobeniusTraceScalar, add_pow_char_pow, Finset.sum_add_distrib]

 theorem nativeFrobeniusTraceScalar_map (d : ℕ) (f : A →+* B) (x : A) :
    f (nativeFrobeniusTraceScalar d x) = nativeFrobeniusTraceScalar d (f x) := by
  simp only [nativeFrobeniusTraceScalar, map_sum, map_pow]

 theorem nativeFrobeniusTraceScalar_equation (d : ℕ) (x : A) :
    nativeFrobeniusTraceScalar d x ^ 3 - nativeFrobeniusTraceScalar d x =
      x ^ (3 ^ d) - x := by
  induction d with
  | zero => simp [nativeFrobeniusTraceScalar]
  | succ d ih =>
    simp only [nativeFrobeniusTraceScalar, Finset.sum_range_succ]
    change (nativeFrobeniusTraceScalar d x + x ^ (3 ^ d)) ^ 3 -
      (nativeFrobeniusTraceScalar d x + x ^ (3 ^ d)) = x ^ (3 ^ (d + 1)) - x
    rw [add_pow_char]
    have hp : (x ^ (3 ^ d)) ^ 3 = x ^ (3 ^ (d + 1)) := by
      rw [← pow_mul, pow_succ]
    rw [hp]
    linear_combination ih

end Ladic
