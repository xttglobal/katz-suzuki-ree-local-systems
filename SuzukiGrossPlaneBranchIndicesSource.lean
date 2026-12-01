/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiGrossPlaneInvariantSource

/-! The finite branch of the Timpanella quotient and Gross's fifth
orbit mark. The places at zero have geometric inertia e; over the
finite field the decomposition group has an additional residue-degree
four factor (Gross, Corollary to Theorem 1(d)). -/
noncomputable section
namespace Suzuki.GrossPlane
open Polynomial
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
variable (n : ℕ) {k : Type*} [Field k] [CharP k 2]

def affineBorelValue (x : k) := (x ^ q n + x) ^ (q n - 1)
def affineQuotientValue (x : k) := dicksonNumerator n (affineBorelValue n x) ^ e n /
    affineBorelValue n x ^ (q n ^ 2)

theorem affineQuotientValue_square (x : k) :
    affineQuotientValue n (x ^ 2) = (affineQuotientValue n x) ^ 2 := by
  change affineQuotientValue n (frobenius k 2 x) = frobenius k 2 (affineQuotientValue n x)
  simp only [affineQuotientValue,affineBorelValue,dicksonNumerator,map_div₀,map_pow,map_add,map_one]

/-- On the free fifth orbit, squaring both affine coordinates stays in
the same orbit, and the quotient has a finite, nonzero value. These
two geometric facts force the value of the explicit quotient to be one. -/
theorem freeOrbit_mark (x : k) (hnz : affineQuotientValue n x ≠ 0)
    (hsame : affineQuotientValue n (x ^ 2) = affineQuotientValue n x) :
    affineQuotientValue n x = 1 := by
  rw [affineQuotientValue_square,pow_two] at hsame
  exact mul_left_cancel₀ hnz (hsame.trans (mul_one _).symm)

theorem dickson_derivative :
    derivative (dicksonNumerator n (X : k[X])) = X ^ (q n + 2*h n) := by
  have hq : (q n : k) = 0 := by simp [q,CharTwo.two_eq_zero]
  have hθ : ((q n + 2*h n : ℕ) : k) = 0 := by simp [Nat.cast_add,Nat.cast_mul,hq,CharTwo.two_eq_zero]
  simp [dicksonNumerator,Polynomial.derivative_X_pow,hq,hθ]

theorem dickson_simple_root {a : k} (ha : (dicksonNumerator n (X : k[X])).IsRoot a) :
    (derivative (dicksonNumerator n (X : k[X]))).eval a ≠ 0 := by
  rw [dickson_derivative,eval_pow,eval_X]
  apply pow_ne_zero
  rintro rfl
  have hq := q_gt_one n
  have hh := h_pos n
  simp [Polynomial.IsRoot,dicksonNumerator,zero_pow (by omega : q n ≠ 0),
    zero_pow (by omega : q n + 2*h n ≠ 0)] at ha

theorem geometricOrbitCounts : (q n ^ 2 + 1) * wildIndex n =
    e n * (q n ^ 2 * (q n - 1) * (q n + 2*h n + 1)) := by
  rw [←coxeter_product,wildIndex]
  ring

theorem firstSimpleCase : (q 1,e 1,wildIndex 1,q 1 ^ 2+1,
    wildIndex 1 * (q 1 + 2*h 1+1),wildIndex 1 * (q 1 ^ 2+1)) = (8,5,448,65,5824,29120) := by
  decide

end Suzuki.GrossPlane
