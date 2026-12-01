/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.NumberTheory.JacobiSum.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public noncomputable section

/-! # An elementary quadratic-character sum

The proof counts square roots and uses the standard inverse-character
Jacobi sum from mathlib.
-/

namespace Ree

open scoped BigOperators Classical

variable {F : Type*} [Field F] [Fintype F]

theorem quadraticChar_sum_sq_add (hF : ringChar F ≠ 2) (a : F) (ha : a ≠ 0) :
    (∑ x : F, quadraticChar F (x^2+a)) = -1 := by
  have hf := Finset.sum_fiberwise' (Finset.univ : Finset F) (fun x : F => x^2)
    (fun y => quadraticChar F (y+a))
  have hs : (∑ x : F, quadraticChar F (x^2+a)) =
      ∑ y : F, (quadraticChar F y+1) * quadraticChar F (y+a) := by
    rw [← hf]
    apply Finset.sum_congr rfl
    intro y _
    rw [Finset.sum_const, nsmul_eq_mul]
    congr 1
    simpa using quadraticChar_card_sqrts hF y
  rw [hs]
  simp only [add_mul, one_mul, Finset.sum_add_distrib]
  have hz : (∑ y : F, quadraticChar F (y+a)) = 0 := by
    simpa using (_root_.Equiv.sum_comp (Equiv.addRight a) (quadraticChar F)).trans
      (quadraticChar_sum_zero hF)
  rw [hz, add_zero]
  have hj := jacobiSum_nontrivial_inv (quadraticChar_ne_one hF)
  rw [(quadraticChar_isQuadratic (F := F)).inv] at hj
  have hc := _root_.Equiv.sum_comp (Equiv.mulLeft₀ (-a) (neg_ne_zero.mpr ha))
    (fun y => quadraticChar F y * quadraticChar F (y+a))
  rw [← hc]
  calc
    _ = ∑ x : F, quadraticChar F (-1) *
        (quadraticChar F x * quadraticChar F (1-x)) := by
      apply Finset.sum_congr rfl
      intro x _
      change quadraticChar F (-a*x) * quadraticChar F (-a*x+a) = _
      rw [show -a*x+a = a*(1-x) by ring, show -a*x = -1*a*x by ring,
        map_mul, map_mul, map_mul]
      have hh := quadraticChar_sq_one (F := F) ha
      calc
        _ = quadraticChar F (-1) * (quadraticChar F a)^2 *
            (quadraticChar F x * quadraticChar F (1-x)) := by ring
        _ = _ := by rw [hh, mul_one]
    _ = -1 := by
      rw [← Finset.mul_sum, ← jacobiSum, hj]
      have hm := quadraticChar_sq_one (F := F) (neg_ne_zero.mpr (one_ne_zero : (1 : F) ≠ 0))
      nlinarith

end Ree
