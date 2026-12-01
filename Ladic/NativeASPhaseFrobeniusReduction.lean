/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.NativeFrobeniusTraceScalar
import Mathlib.Tactic.Ring

noncomputable section
namespace Ladic
variable {A : Type*} [CommRing A] [CharP A 3]

theorem nativeASPhaseFrobeniusReduction (n q : ℕ) (lam mu x : A)
    (hq : q = 3 * (3 ^ n) ^ 2) (hm : mu ^ (3 ^ n) = lam) :
    lam * x ^ (2 * 3 ^ n) * (x ^ q - x) -
        (mu * x ^ (3 * 3 ^ n + 2) - lam * x ^ (2 * 3 ^ n + 1)) =
      nativeFrobeniusTraceScalar n (mu * x ^ (3 * 3 ^ n + 2)) ^ 3 -
        nativeFrobeniusTraceScalar n (mu * x ^ (3 * 3 ^ n + 2)) := by
  rw [nativeFrobeniusTraceScalar_equation]
  have hexp : (3 * 3 ^ n + 2) * 3 ^ n = 2 * 3 ^ n + q := by
    rw [hq]
    ring
  have hz : (mu * x ^ (3 * 3 ^ n + 2)) ^ (3 ^ n) =
      lam * x ^ (2 * 3 ^ n + q) := by
    rw [mul_pow, hm, ← pow_mul, hexp]
  have hp : x ^ (2 * 3 ^ n) * x ^ q = x ^ (2 * 3 ^ n + q) :=
    (pow_add _ _ _).symm
  have hn : x ^ (2 * 3 ^ n) * x = x ^ (2 * 3 ^ n + 1) :=
    (pow_succ _ _).symm
  rw [hz, mul_sub, mul_assoc, mul_assoc, hp, hn]
  ring

end Ladic
