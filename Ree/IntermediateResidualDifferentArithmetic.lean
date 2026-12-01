/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.IntermediateWildDifferentExponent

/-! The residual arithmetic used only after the original global and
marked-fiber sums have been identified. It includes the degenerate n=0. -/
@[expose] public noncomputable section
namespace Ree.RationalEquationField

def intermediateResidualDifferent (n : ℕ) : ℕ := (q n + 1) * a n * (e n - 1)

theorem intermediateDegree_factor (n : ℕ) :
    (q n + 1) * a n * e n = q n ^ 3 + 1 := by
  rw [q_cube_add_one, D_eq_e_mul_a]
  ring

theorem intermediateResidualDifferent_add_wild (n : ℕ) :
    intermediateResidualDifferent n + intermediateWildDifferentExponent n = 2 * q n ^ 3 := by
  have hd := intermediateDegree_factor n
  have hq := q_pos n
  have he := e_pos n
  have heq := e_add n
  have hr : intermediateResidualDifferent n + (q n + 1) * a n = q n ^ 3 + 1 := by
    unfold intermediateResidualDifferent
    calc
      _ = (q n + 1) * a n * ((e n - 1) + 1) := by ring
      _ = (q n + 1) * a n * e n := by rw [Nat.sub_add_cancel he]
      _ = q n ^ 3 + 1 := hd
  have ha : (q n + 1) * a n = q n ^ 2 + 2 * q n + 3 * h n * (q n + 1) + 1 := by
    unfold a
    ring
  unfold intermediateWildDifferentExponent
  omega

theorem intermediateResidualDifferent_lt_degree (n : ℕ) :
    intermediateResidualDifferent n < q n ^ 3 + 1 := by
  have hp : 0 < (q n + 1) * a n := by unfold a; positivity
  have he := e_pos n
  have hd := intermediateDegree_factor n
  have hr : intermediateResidualDifferent n + (q n + 1) * a n = q n ^ 3 + 1 := by
    unfold intermediateResidualDifferent
    calc
      _ = (q n + 1) * a n * ((e n - 1) + 1) := by ring
      _ = (q n + 1) * a n * e n := by rw [Nat.sub_add_cancel he]
      _ = q n ^ 3 + 1 := hd
  omega

theorem intermediateResidualDifferent_pos {n : ℕ} (hn : 1 ≤ n) :
    0 < intermediateResidualDifferent n := by
  have he := e_add n
  have hq := three_h_lt_q hn
  have hep : 0 < e n - 1 := by omega
  unfold intermediateResidualDifferent a
  positivity

theorem intermediateResidualDifferent_zero : intermediateResidualDifferent 0 = 0 := by
  norm_num [intermediateResidualDifferent, e, q, h]

end Ree.RationalEquationField
