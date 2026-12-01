/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.MatrixDeterminant
public import Mathlib.GroupTheory.OrderOfElement

@[expose] public noncomputable section

namespace Ree

open Matrix

theorem seven_coprime_q_sub_one (n : ℕ) : Nat.Coprime 7 (q n - 1) := by
  have hc : q n ^ 3 % 7 = 6 := by
    rw [q, ← pow_mul]
    have he : (2 * n + 1) * 3 = 6 * n + 3 := by omega
    rw [he, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
    norm_num
  apply (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 7)).mpr
  intro hd
  have hq : q n = (q n - 1) + 1 := by have := q_pos n; omega
  have hm : q n % 7 = 1 := by
    rw [hq, Nat.add_mod, Nat.mod_eq_zero_of_dvd hd]
  rw [Nat.pow_mod, hm] at hc
  norm_num at hc

theorem reeField_pow_seven_eq_one (n : ℕ) (a : ReeField n) (ha : a ^ 7 = 1) : a = 1 := by
  classical
  letI := Fintype.ofFinite (ReeField n)
  have hn : a ≠ 0 := by intro hz; simp [hz] at ha
  have hq : a ^ (q n - 1) = 1 := by
    simpa only [Fintype.card_eq_nat_card, reeField_card] using
      FiniteField.pow_card_sub_one_eq_one a hn
  have hd := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one ha) (orderOf_dvd_of_pow_eq_one hq)
  rw [(seven_coprime_q_sub_one n).gcd_eq_one] at hd
  exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one hd)

theorem matrixGroup_scalar_eq_one (n : ℕ) (g : ReeMatrixGroup n) (a : ReeField n)
    (ha : (g.val : Matrix (Fin 7) (Fin 7) (ReeField n)) = Matrix.diagonal (fun _ => a)) :
    g = 1 := by
  have hd := matrixGroup_det n g
  rw [ha, det_diagonal] at hd
  have hp : a ^ 7 = 1 := by simpa using hd
  have he := reeField_pow_seven_eq_one n a hp
  apply Subtype.ext
  apply Units.ext
  change (g.val : Matrix (Fin 7) (Fin 7) (ReeField n)) = 1
  simpa only [he, Matrix.diagonal_one] using ha

end Ree
