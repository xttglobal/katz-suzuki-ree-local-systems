/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeLocalComparison
import Mathlib.FieldTheory.Finite.Trace

/-! The nonzero coefficient of an exact critical cubic chart detects a
central translation. Choose its value to be one in the original
Frobenius trace of the equation tower. -/

noncomputable section
namespace Ree.LaurentTower
open Ladic
set_option autoImplicit false
set_option maxHeartbeats 300000

theorem weightedCriticalCentralTrace_one {n : ℕ}
    (weight : FiniteConstants n) (nonzero : weight ≠ 0) :
    ∃ c : FiniteConstants n,
      nativeFrobeniusTraceScalar (2 * n + 1) (constantEmbedding n (weight * c)) = 1 := by
  let K := FiniteConstants n
  obtain ⟨a, ha⟩ := Algebra.trace_surjective (ZMod 3) K (1 : ZMod 3)
  have hf : Module.finrank (ZMod 3) K = 2 * n + 1 := GaloisField.finrank 3 (by omega)
  have hcard : Nat.card (ZMod 3) = 3 := by rw [Nat.card_eq_fintype_card, ZMod.card]
  have htrace := FiniteField.algebraMap_trace_eq_sum_pow (ZMod 3) K a
  rw [ha, map_one, hf, hcard] at htrace
  refine ⟨weight⁻¹ * a, ?_⟩
  rw [← mul_assoc, mul_inv_cancel₀ nonzero, one_mul]
  rw [← nativeFrobeniusTraceScalar_map (2 * n + 1) (constantEmbedding n)]
  change constantEmbedding n (∑ i ∈ Finset.range (2 * n + 1), a ^ (3 ^ i)) = 1
  rw [← htrace, map_one]

end Ree.LaurentTower
