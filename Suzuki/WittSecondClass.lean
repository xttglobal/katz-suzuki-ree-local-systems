/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.WittPhase

/-! The second-coordinate AS-Witt class vanishes exactly when its scalar
is an ordinary Artin–Schreier coboundary.
-/

namespace Suzuki.W₂

variable {K : Type*} [CommRing K] [CharP K 2]

theorem secondClass_eq_zero_iff (x : K) :
    secondClass x = 0 ↔ ∃ b : K, b ^ 2 + b = x := by
  constructor
  · intro hh
    obtain ⟨a, ha⟩ := (QuotientAddGroup.eq_zero_iff (N := (artinSchreier (k := K)).range) _).mp hh
    rw [eq_pair a, artinSchreier_pair] at ha
    have h₀ := congrArg (fun w : W₂ K => w.coeff 0) ha
    have h₁ := congrArg (fun w : W₂ K => w.coeff 1) ha
    change a.coeff 0 ^ 2 + a.coeff 0 = 0 at h₀
    change a.coeff 1 ^ 2 + a.coeff 1 + a.coeff 0 ^ 2 + a.coeff 0 ^ 3 = x at h₁
    have hs : a.coeff 0 ^ 2 = a.coeff 0 := by
      simpa only [CharTwo.neg_eq] using eq_neg_of_add_eq_zero_left h₀
    have hc : a.coeff 0 ^ 3 = a.coeff 0 ^ 2 := by
      rw [pow_succ, hs, ← pow_two]
      exact hs
    rw [hc, add_assoc, CharTwo.add_self_eq_zero, add_zero] at h₁
    exact ⟨a.coeff 1, h₁⟩
  · rintro ⟨b, hb⟩
    apply (QuotientAddGroup.eq_zero_iff (N := (artinSchreier (k := K)).range) _).mpr
    refine ⟨pair 0 b, ?_⟩
    change artinSchreier (pair 0 b) = pair 0 x
    simp only [artinSchreier_pair, zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 3 ≠ 0),
      add_zero, hb]

end Suzuki.W₂
