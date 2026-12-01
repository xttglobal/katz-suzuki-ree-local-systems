/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.ScalarTower

/-! Exact phase definitions and substitutions from §1 of the source proof.
These are equalities of Witt vectors, before taking characters or
compactly supported cohomology.
-/

namespace Suzuki

variable {k : Type*} [Field k]

/-- The unnormalized Witt phase of the original Airy family. -/
noncomputable def airyPhase (n : ℕ) (a x : k) : W₂ k :=
  Q n (x ^ e n) + W₂.pair 0 (a * x)

/-- The descent uses `t = a^e`. -/
noncomputable def descendedPhase (n : ℕ) (t x : k) : W₂ k :=
  Q n (x ^ e n / t) + W₂.pair 0 x

/-- The local phase after `t=s^D` and `x=s^(h+1)*z`. -/
noncomputable def localPhase (n : ℕ) (s z : k) : W₂ k :=
  Q n (s * z ^ e n) + W₂.pair 0 (s ^ (h n + 1) * z)

theorem descendedPhase_change_variable (n : ℕ) (a x : k) (ha : a ≠ 0) :
    descendedPhase n (a ^ e n) (a * x) = airyPhase n a x := by
  unfold descendedPhase airyPhase
  rw [mul_pow, mul_div_cancel_left₀ _ (pow_ne_zero _ ha)]

theorem descendedPhase_local_substitution (n : ℕ) (s z : k) (hs : s ≠ 0) :
    descendedPhase n (s ^ D n) (s ^ (h n + 1) * z) = localPhase n s z := by
  unfold descendedPhase localPhase
  congr 2
  rw [mul_pow, ← pow_mul, Nat.mul_comm (h n + 1), descent_exponent, pow_succ]
  field_simp

/-- The explicit approximate center of Supplement C1, §3. -/
noncomputable def approximateCenter (n : ℕ) (s z R : k) : k :=
  z + (z * R + z ^ h n * R ^ (h n ^ 2)) / s

theorem approximateCenter_fourier (n : ℕ) (s z R : k) (hs : s ≠ 0) :
    s ^ (h n + 1) * approximateCenter n s z R =
      s ^ h n * (s * z + (z * R + z ^ h n * R ^ (h n ^ 2))) := by
  rw [approximateCenter, pow_succ]
  field_simp

variable [CharP k 2]

theorem approximateCenter_fourier_class_zero (n : ℕ) (s z R : k)
    (hs : s ≠ 0) (hz : z ^ q n = z) (hR : R ^ q n + R = s) :
    W₂.secondClass (s ^ (h n + 1) * approximateCenter n s z R) = 0 := by
  rw [approximateCenter_fourier n s z R hs]
  exact fourier_scalar_class_zero n z R s hz hR

end Suzuki
