/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

namespace Ladic
set_option autoImplicit false
variable {F E : Type*} [Field F] [Field E] [Algebra F E]

theorem algEquivFixesAdjoinSingleton (σ : E ≃ₐ[F] E) (x : E) (hx : σ x = x)
    (y : E) (hy : y ∈ IntermediateField.adjoin F {x}) : σ y = y := by
  refine IntermediateField.adjoin_induction F (p := fun y _ => σ y = y)
    ?_ ?_ ?_ ?_ ?_ hy
  · intro z hz
    exact (Set.mem_singleton_iff.mp hz) ▸ hx
  · intro b
    exact σ.commutes b
  · intro a b _ _ ha hb
    rw [map_add, ha, hb]
  · intro a _ ha
    rw [map_inv₀, ha]
  · intro a b _ _ ha hb
    rw [map_mul, ha, hb]

end Ladic
