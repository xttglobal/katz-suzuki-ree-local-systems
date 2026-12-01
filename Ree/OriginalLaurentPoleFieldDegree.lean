/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.LaurentTameDegree
import Ree.LaurentFullDegree

noncomputable section
namespace Ree.LaurentTower
set_option autoImplicit false

theorem originalPoleField_degree (n : ℕ) :
    Module.finrank (tameField n) (Extension n) = q n ^ 3 := by
  have hd : q n - 1 ≠ 0 := (Nat.sub_pos_of_lt (q_gt_one n)).ne'
  have ht := Module.finrank_mul_finrank (Base n) (tameField n) (Extension n)
  rw [tameField_finrank, full_degree] at ht
  exact mul_left_cancel₀ hd (ht.trans (mul_comm _ _))

end Ree.LaurentTower
