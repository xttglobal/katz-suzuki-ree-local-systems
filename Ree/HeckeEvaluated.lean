/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.HeckeParameterValue
public import Ree.NormSlice
public import Ree.HeckeTrace
public import Mathlib.Tactic.Module

@[expose] public noncomputable section

/-! # Evaluated Ree norm sum and Hecke operator identity -/

namespace Ree

open scoped BigOperators Classical

variable (n : ℕ) [Fintype (ReeField n)]

theorem reeNorm_shifted_character_sum :
    (∑ d : ReeField n, ∑ c : ReeField n, quadraticChar (ReeField n)
      (d*reeTitsTheta n d-d^2+c^2-reeTitsTheta n c-1)) = -(q n : ℤ) :=
  (quadraticHeckeParameter_value_iff n).mp (quadraticHeckeParameter_value n)

theorem quadraticHecke_square_evaluated {E : Type} [Field E] :
    (quadraticHeckeLinear (E := E) n).comp (quadraticHeckeLinear n) =
      (q n^3 : E) • LinearMap.id + ((q n : E)-(q n : E)^2) • quadraticHeckeLinear n := by
  rw [quadraticHecke_square,quadraticHeckeParameter_value]
  simp only [Int.cast_sub,Int.cast_pow,Int.cast_natCast]

theorem quadraticHecke_factored {E : Type} [Field E] :
    ((quadraticHeckeLinear (E := E) n)+(q n : E)^2 • LinearMap.id).comp
      (quadraticHeckeLinear n-(q n : E) • LinearMap.id) = 0 := by
  rw [LinearMap.add_comp,LinearMap.comp_sub,LinearMap.comp_smul,LinearMap.comp_id,
    LinearMap.smul_comp,LinearMap.id_comp,quadraticHecke_square_evaluated]
  apply LinearMap.ext
  intro x
  simp only [LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,
    LinearMap.zero_apply,smul_sub,smul_smul,sub_smul]
  module

end Ree
