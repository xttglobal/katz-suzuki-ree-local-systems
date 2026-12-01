/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.OriginalLaurentClusterReducedScalarRoot
import Ree.OriginalLaurentIntegralASRoot
import Mathlib.Tactic

/- The full polar expression in source equations (5) and (7) has an
explicit root in the original field. -/
noncomputable section
namespace Ree.LaurentTower
open CoordinateChange Ladic
set_option autoImplicit false
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

theorem originalCluster_odd_e (n : ℕ) : Odd (e n) := by
  obtain ⟨j, hj⟩ := even_h_sub_one n
  refine ⟨3 * h n * j, ?_⟩
  rw [e_eq_three_h_mul, hj]
  ring

def originalClusterPreFrobeniusScalar (n : ℕ) (eta : (FiniteConstants n)ˣ)
    (a : FiniteConstants n) : Extension n :=
  originalClusterZeta n eta * originalClusterR n a ^ (3 * h n + 2) +
    originalClusterZeta n eta ^ h n * originalClusterR n a ^ (2 * h n + 1) -
    originalClusterZeta n eta ^ e n * originalClusterR n a

def originalClusterFullPolarScalar (n : ℕ) (eta : (FiniteConstants n)ˣ)
    (a : FiniteConstants n) : Extension n :=
  -originalClusterZeta n eta * originalClusterR n a ^ (q n * (3 * h n + 2)) -
    originalClusterZeta n eta ^ h n * originalClusterR n a ^ (q n * (2 * h n + 1)) +
    originalClusterZeta n eta ^ e n * originalClusterR n a ^ q n -
    originalClusterZeta n eta ^ (2 * h n - 1) * originalClusterR n a ^ (q n * h n)

theorem originalClusterPreFrobeniusScalar_pow_q (n : ℕ)
    (eta : (FiniteConstants n)ˣ) (a : FiniteConstants n) :
    originalClusterPreFrobeniusScalar n eta a ^ q n =
      -originalClusterZeta n eta * originalClusterR n a ^ (q n * (3 * h n + 2)) -
      originalClusterZeta n eta ^ h n * originalClusterR n a ^ (q n * (2 * h n + 1)) +
      originalClusterZeta n eta ^ e n * originalClusterR n a ^ q n := by
  have hz := recenterCluster_pow_q n _ (originalClusterZeta_spec n eta)
  have hh : Odd (h n) := Odd.pow (by decide : Odd (3 : ℕ))
  change (_ - _) ^ (3 ^ (2 * n + 1)) = _
  rw [sub_pow_char_pow, add_pow_char_pow]
  simp only [mul_pow]
  change (originalClusterZeta n eta ^ q n) *
      (originalClusterR n a ^ (3 * h n + 2)) ^ q n +
      (originalClusterZeta n eta ^ h n) ^ q n *
      (originalClusterR n a ^ (2 * h n + 1)) ^ q n -
      (originalClusterZeta n eta ^ e n) ^ q n * originalClusterR n a ^ q n = _
  rw [pow_right_comm (originalClusterZeta n eta) (h n) (q n),
    pow_right_comm (originalClusterZeta n eta) (e n) (q n),
    hz, hh.neg_pow, (originalCluster_odd_e n).neg_pow,
    ← pow_mul, ← pow_mul,
    Nat.mul_comm (3 * h n + 2) (q n), Nat.mul_comm (2 * h n + 1) (q n)]
  ring

def originalClusterFullPolarASPrimitive (n : ℕ) (eta : (FiniteConstants n)ˣ)
    (a : FiniteConstants n) : Extension n :=
  nativeFrobeniusTraceScalar (2 * n + 1) (originalClusterPreFrobeniusScalar n eta a) +
    originalClusterRecenterASPrimitive n eta a + originalClusterReducedScalarASPrimitive n eta a

theorem originalClusterFullPolarASPrimitive_equation (n : ℕ)
    (eta : (FiniteConstants n)ˣ) (a : FiniteConstants n) :
    originalClusterFullPolarASPrimitive n eta a ^ 3 -
      originalClusterFullPolarASPrimitive n eta a = originalClusterFullPolarScalar n eta a := by
  have hf := nativeFrobeniusTraceScalar_equation (2 * n + 1)
    (originalClusterPreFrobeniusScalar n eta a)
  change _ = originalClusterPreFrobeniusScalar n eta a ^ q n -
    originalClusterPreFrobeniusScalar n eta a at hf
  rw [originalClusterPreFrobeniusScalar_pow_q] at hf
  have hp := originalClusterRecenterASPrimitive_equation n eta a
  have hr := originalClusterReducedScalarASPrimitive_equation n eta a
  rw [originalClusterFullPolarASPrimitive, add_pow_char, add_pow_char]
  dsimp only [originalClusterFullPolarScalar, originalClusterPreFrobeniusScalar] at hf ⊢
  linear_combination hf + hp + hr

end Ree.LaurentTower
