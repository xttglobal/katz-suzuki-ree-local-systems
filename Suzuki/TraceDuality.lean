/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.TracePolynomial
import Mathlib.LinearAlgebra.BilinearForm.Properties

/-! A proper F₂-subspace of Fq has a nonzero annihilator for the trace
pairing. This supplies the character needed in the additive degree argument.
-/

namespace Suzuki

theorem trace_annihilator_exists (n : ℕ) (S : Submodule (ZMod 2) (SuzukiField n)) (hS : S ≠ ⊤) :
    ∃ z : SuzukiField n, z ≠ 0 ∧ ∀ r ∈ S, V n (z * r) = 0 := by
  obtain ⟨f, hf, hmap⟩ := S.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.mpr hS) inferInstance
  let e := (Algebra.traceForm (ZMod 2) (SuzukiField n)).toDual
    (traceForm_nondegenerate (ZMod 2) (SuzukiField n))
  have hz : e.symm f ≠ 0 := by
    intro hh
    have he := e.apply_symm_apply f
    rw [hh, map_zero] at he
    exact hf he.symm
  refine ⟨e.symm f, hz, fun r hr => ?_⟩
  rw [V_zero_iff_trace_zero]
  change Algebra.trace (ZMod 2) (SuzukiField n) (e.symm f * r) = 0
  change Algebra.traceForm (ZMod 2) (SuzukiField n) (e.symm f) r = 0
  dsimp only [e]
  rw [LinearMap.BilinForm.apply_toDual_symm_apply]
  have hm := Submodule.mem_map_of_mem (f := f) hr
  rw [hmap, Submodule.mem_bot] at hm
  exact hm

end Suzuki
