/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.PhaseDerivative

/- The source derivative has degree at most q(q-1), without any
root-count hypothesis. -/
namespace Ree
open Polynomial
set_option autoImplicit false
variable {K : Type*} [CommRing K]

theorem descentPhase_natDegree_le (n : ℕ) (s : K) : (descentPhase n s).natDegree ≤ D n := by
  have hm : m n ≤ D n := by
    rw [m, D_eq_e_mul_a]
    apply Nat.mul_le_mul_left
    dsimp [a]
    have := q_gt_one n
    omega
  have hl : l n ≤ D n := by
    rw [l, D_eq_e_mul_a]
    apply Nat.mul_le_mul_left
    dsimp [a]
    omega
  have he : e n ≤ D n := by
    rw [D_eq_e_mul_a]
    calc
      e n = e n * 1 := (Nat.mul_one _).symm
      _ ≤ e n * a n := Nat.mul_le_mul_left _ (by dsimp [a]; omega)
  have hD : 1 ≤ D n := by have := D_sub_one n; omega
  have hmon (x : K) (k : ℕ) (hk : k ≤ D n) : (C x * X ^ k).natDegree ≤ D n := by
    exact (natDegree_C_mul_X_pow_le x k).trans hk
  have hsub (p r : K[X]) (hp : p.natDegree ≤ D n) (hr : r.natDegree ≤ D n) :
      (p - r).natDegree ≤ D n := (natDegree_sub_le p r).trans (max_le hp hr)
  unfold descentPhase
  apply natDegree_add_le_of_degree_le
  · exact hsub _ _
      (hsub _ _ (hsub _ _ (hmon _ _ le_rfl) (hmon _ _ hm)) (hmon _ _ hl))
      (hmon _ _ he)
  · simpa only [pow_one] using hmon (s ^ a n) 1 hD

theorem descentPhase_derivative_natDegree_le (n : ℕ) (s : K) :
    (descentPhase n s).derivative.natDegree ≤ q n * (q n - 1) := by
  have hb := (natDegree_derivative_le (descentPhase n s)).trans
    (Nat.sub_le_sub_right (descentPhase_natDegree_le n s) 1)
  rwa [D_sub_one, Nat.add_sub_cancel] at hb

end Ree
