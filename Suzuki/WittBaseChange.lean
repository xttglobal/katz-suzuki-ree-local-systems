/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.AiryPhase

/-! Coefficient maps on the AS-Witt quotient, compatible with the phase
polynomial and the local family.
-/

namespace Suzuki

section Ring

variable {K L : Type*} [CommRing K] [CommRing L] [CharP K 2] [CharP L 2]

noncomputable def W₂.mapClass (f : K →+* L) : W₂.ASClass K →+ W₂.ASClass L :=
  QuotientAddGroup.map (W₂.artinSchreier (k := K)).range (W₂.artinSchreier (k := L)).range (W₂.map f) (by
    rintro x ⟨a, rfl⟩
    exact ⟨W₂.map f a, (W₂.map_artinSchreier f a).symm⟩)

theorem W₂.mapClass_classMap (f : K →+* L) (x : W₂ K) :
    W₂.mapClass f (W₂.classMap x) = W₂.classMap (W₂.map f x) := rfl

theorem W₂.mapClass_secondClass (f : K →+* L) (x : K) :
    W₂.mapClass f (W₂.secondClass x) = W₂.secondClass (f x) := by
  rw [W₂.secondClass_apply, W₂.mapClass_classMap, W₂.map_pair, map_zero]
  rfl

omit [CharP K 2] [CharP L 2] in
theorem map_Q (f : K →+* L) (n : ℕ) (x : K) : W₂.map f (Q n x) = Q n (f x) := by
  rw [Q, W₂.map_pair, Q, quadraticSecond, quadraticSecond, map_mul]
  congr 1
  congr 1
  simp only [frobeniusSum, map_sum, map_pow]

end Ring

variable {K L : Type*} [Field K] [Field L]

theorem map_localPhase (f : K →+* L) (n : ℕ) (s x : K) :
    W₂.map f (localPhase n s x) = localPhase n (f s) (f x) := by
  rw [localPhase, map_add, map_Q, W₂.map_pair, map_zero, map_mul, map_pow, map_mul, map_pow]
  rfl

end Suzuki
