/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.QuadraticInfinityUniformizerDifference

/-! A displacement bound on the infinity uniformizer is equivalent to
the same bound on every element of the local ring. This is proved from
the residue-field identification and the principal maximal ideal.
-/

namespace Suzuki

open IsLocalRing IsDiscreteValuationRing

variable {K : Type*} [Field K]

theorem quadraticInfinityLocal_decomposition (n : ℕ) (x : QuadraticInfinityLocalRing K n) :
    ∃ c : K, ∃ y : QuadraticInfinityLocalRing K n,
      x = algebraMap K (QuadraticInfinityLocalRing K n) c + quadraticInfinityLocalW n * y := by
  let c := quadraticInfinityLocalReduction n x
  have hz : quadraticInfinityLocalReduction n (x - algebraMap K (QuadraticInfinityLocalRing K n) c) = 0 := by
    rw [map_sub, quadraticInfinityLocalReduction_const]
    exact sub_self _
  have hm : x - algebraMap K (QuadraticInfinityLocalRing K n) c ∈ maximalIdeal (QuadraticInfinityLocalRing K n) := by
    apply (residue_eq_zero_iff _).mp
    apply (quadraticInfinityLocalResidueEquiv n).injective
    change quadraticInfinityLocalReduction n (x - algebraMap K (QuadraticInfinityLocalRing K n) c) =
      quadraticInfinityLocalResidueEquiv n 0
    rw [hz, map_zero]
  rw [quadraticInfinityLocal_maximalIdeal] at hm
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp hm
  exact ⟨c, y, by linear_combination hy⟩

theorem quadraticInfinityLocal_uniformizer_bound_iff (n : ℕ)
    (σ : QuadraticInfinityLocalRing K n ≃ₐ[K] QuadraticInfinityLocalRing K n) (m : ℕ) :
    (m : ℕ∞) ≤ addVal (QuadraticInfinityLocalRing K n) (σ (quadraticInfinityLocalW n) - quadraticInfinityLocalW n) ↔
      ∀ x : QuadraticInfinityLocalRing K n, (m : ℕ∞) ≤ addVal (QuadraticInfinityLocalRing K n) (σ x - x) := by
  constructor
  · induction m with
    | zero => intro _ x; exact bot_le
    | succ m ih =>
      intro hw x
      obtain ⟨c, y, hxy⟩ := quadraticInfinityLocal_decomposition n x
      have hm : (m : ℕ∞) ≤ (m + 1 : ℕ) := by exact_mod_cast Nat.le_succ m
      have hy := ih (hm.trans hw) y
      have heq : σ x - x = (σ (quadraticInfinityLocalW n) - quadraticInfinityLocalW n) * σ y +
          quadraticInfinityLocalW n * (σ y - y) := by
        rw [hxy, map_add, map_mul, AlgEquiv.commutes]
        ring
      rw [heq]
      apply le_trans (le_min ?_ ?_) addVal_add
      · rw [addVal_mul]
        exact hw.trans le_self_add
      · rw [addVal_mul, quadraticInfinityLocalW_addVal]
        simpa only [Nat.cast_add, Nat.cast_one, add_comm] using add_le_add_left hy 1
  · intro hh
    exact hh (quadraticInfinityLocalW n)

end Suzuki
