/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.BruhatDecomposition
public import Mathlib.RingTheory.Coprime.Lemmas

/-! Exact Hall arithmetic for the original Ree Coxeter order e=q+1-3h.
The subgroup theorem applies to any independently constructed subgroup of
that order. It constructs no named torus and assumes no conjugacy. -/

@[expose] public noncomputable section
namespace Ree

private theorem e_integer_formula (n : ℕ) :
    (e n : ℤ) = 3 * (h n : ℤ)^2 - 3 * (h n : ℤ) + 1 := by
  have he : (e n : ℤ) + 3 * (h n : ℤ) = (q n : ℤ) + 1 := by
    exact_mod_cast e_add n
  have hq : (q n : ℤ) = 3 * (h n : ℤ)^2 := by exact_mod_cast q_eq n
  omega

theorem coxeterOrder_coprime_q (n : ℕ) : Nat.Coprime (e n) (q n) := by
  have ht : Nat.Coprime (e n) 3 := by
    apply IsCoprime.natCoprime
    refine ⟨1, -(h n : ℤ) * ((h n : ℤ) - 1), ?_⟩
    rw [e_integer_formula]
    ring
  exact ht.pow_right (2 * n + 1)

theorem coxeterOrder_coprime_q_sub_one (n : ℕ) : Nat.Coprime (e n) (q n - 1) := by
  apply IsCoprime.natCoprime
  refine ⟨3 * (h n : ℤ) + 2, -(3 * (h n : ℤ) - 1), ?_⟩
  rw [Nat.cast_sub (q_pos n), Nat.cast_one, e_integer_formula]
  have hq : (q n : ℤ) = 3 * (h n : ℤ)^2 := by exact_mod_cast q_eq n
  rw [hq]
  ring

theorem coxeterOrder_coprime_q_add_one (n : ℕ) : Nat.Coprime (e n) (q n + 1) := by
  apply IsCoprime.natCoprime
  refine ⟨(h n : ℤ), -((h n : ℤ) - 1), ?_⟩
  rw [Nat.cast_add, Nat.cast_one, e_integer_formula]
  have hq : (q n : ℤ) = 3 * (h n : ℤ)^2 := by exact_mod_cast q_eq n
  rw [hq]
  ring

theorem coxeterOrders_coprime (n : ℕ) : Nat.Coprime (e n) (a n) := by
  have hh : Odd (h n) := by unfold h; exact Odd.pow (by decide)
  obtain ⟨j, hj⟩ := hh
  apply IsCoprime.natCoprime
  refine ⟨(j : ℤ) + 1, -(j : ℤ), ?_⟩
  rw [e_integer_formula]
  have ha : (a n : ℤ) = 3 * (h n : ℤ)^2 + 3 * (h n : ℤ) + 1 := by
    unfold a
    push_cast
    have hq : (q n : ℤ) = 3 * (h n : ℤ)^2 := by exact_mod_cast q_eq n
    rw [hq]
  have hj' : (h n : ℤ) = 2 * (j : ℤ) + 1 := by exact_mod_cast hj
  rw [ha, hj']
  ring

def coxeterOrderIndex (n : ℕ) : ℕ := q n ^ 3 * (q n + 1) * a n * (q n - 1)

theorem coxeterOrder_mul_index (n : ℕ) : e n * coxeterOrderIndex n = reeOrder n := by
  unfold coxeterOrderIndex reeOrder
  rw [q_cube_add_one, D_eq_e_mul_a]
  ring

theorem coxeterOrder_coprime_index (n : ℕ) : Nat.Coprime (e n) (coxeterOrderIndex n) :=
  (((coxeterOrder_coprime_q n).pow_right 3).mul_right
    (coxeterOrder_coprime_q_add_one n)).mul_right (coxeterOrders_coprime n) |>.mul_right
      (coxeterOrder_coprime_q_sub_one n)

theorem matrixSubgroup_coxeterOrder_hall (n : ℕ) (H : Subgroup (ReeMatrixGroup n))
    (hH : Nat.card H = e n) : Nat.Coprime (Nat.card H) H.index := by
  have hi : H.index = coxeterOrderIndex n := by
    apply Nat.eq_of_mul_eq_mul_left (e_pos n)
    calc
      e n * H.index = Nat.card (ReeMatrixGroup n) := hH ▸ H.card_mul_index
      _ = reeOrder n := matrixGroup_card n
      _ = e n * coxeterOrderIndex n := (coxeterOrder_mul_index n).symm
  rw [hH, hi]
  exact coxeterOrder_coprime_index n

end Ree
