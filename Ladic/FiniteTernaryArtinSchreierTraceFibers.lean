/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

/-! Finite-field cubic AS fibres: exactly three points when the trace
vanishes, and none otherwise. -/
noncomputable section
namespace Ladic
open Module LinearMap
open scoped Classical
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
variable (F : Type*) [Field F] [Fintype F] [Algebra (ZMod 3) F]

def finiteTernaryASLinearMap : F →ₗ[ZMod 3] F :=
  (FiniteField.frobeniusAlgHom (ZMod 3) F).toLinearMap - LinearMap.id

@[simp] theorem finiteTernaryASLinearMap_apply (x : F) :
    finiteTernaryASLinearMap F x = x ^ 3 - x := by
  simp only [finiteTernaryASLinearMap, LinearMap.sub_apply, LinearMap.id_apply,
    AlgHom.toLinearMap_apply, FiniteField.coe_frobeniusAlgHom, ZMod.card]

theorem finiteTernaryASLinearMap_kernel :
    (finiteTernaryASLinearMap F).ker = (Algebra.linearMap (ZMod 3) F).range := by
  ext x
  change (finiteTernaryASLinearMap F x = 0) ↔ ∃ a : ZMod 3, algebraMap (ZMod 3) F a = x
  rw [finiteTernaryASLinearMap_apply]
  have hf : x ^ 3 - x = x * (x - 1) * (x + 1) := by ring
  constructor
  · rw [hf, mul_eq_zero, mul_eq_zero] 
    rintro ((hx | hx) | hx)
    · exact ⟨0, by simpa using hx.symm⟩
    · exact ⟨1, by simpa using (sub_eq_zero.mp hx).symm⟩
    · exact ⟨-1, by simpa using (eq_neg_of_add_eq_zero_left hx).symm⟩
  · rintro ⟨a, rfl⟩
    rw [← map_pow, ← map_sub]
    have ha : a ^ 3 = a := by simpa using FiniteField.pow_card a
    rw [ha, sub_self, map_zero]

theorem finiteTernaryASLinearMap_kernel_finrank :
    Module.finrank (ZMod 3) (finiteTernaryASLinearMap F).ker = 1 := by
  rw [finiteTernaryASLinearMap_kernel,
    LinearMap.finrank_range_of_inj (FaithfulSMul.algebraMap_injective (ZMod 3) F),
    Module.finrank_self]

theorem finiteTernaryAS_trace_zero (x : F) :
    Algebra.trace (ZMod 3) F (finiteTernaryASLinearMap F x) = 0 := by
  rw [finiteTernaryASLinearMap_apply, map_sub]
  have ht := Algebra.trace_eq_of_algEquiv
    (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 3) F) x
  have ht' : Algebra.trace (ZMod 3) F (x ^ 3) = Algebra.trace (ZMod 3) F x := by
    simpa only [FiniteField.coe_frobeniusAlgEquivOfAlgebraic, ZMod.card] using ht
  rw [ht', sub_self]

theorem finiteTernaryASLinearMap_range :
    (finiteTernaryASLinearMap F).range = (Algebra.trace (ZMod 3) F).ker := by
  have hle : (finiteTernaryASLinearMap F).range ≤ (Algebra.trace (ZMod 3) F).ker := by
    rintro _ ⟨x, rfl⟩
    exact finiteTernaryAS_trace_zero F x
  apply Submodule.eq_of_le_of_finrank_eq hle
  have hAS := (finiteTernaryASLinearMap F).finrank_range_add_finrank_ker
  rw [finiteTernaryASLinearMap_kernel_finrank] at hAS
  have htrace := (Algebra.trace (ZMod 3) F).finrank_range_add_finrank_ker
  have hs : (Algebra.trace (ZMod 3) F).range = ⊤ :=
    LinearMap.range_eq_top.mpr (Algebra.trace_surjective (ZMod 3) F)
  rw [hs, _root_.finrank_top, Module.finrank_self] at htrace
  omega

theorem finiteTernaryAS_exists_iff_trace_zero (a : F) :
    (∃ x : F, x ^ 3 - x = a) ↔ Algebra.trace (ZMod 3) F a = 0 := by
  have h : a ∈ (finiteTernaryASLinearMap F).range ↔ a ∈ (Algebra.trace (ZMod 3) F).ker := by
    rw [finiteTernaryASLinearMap_range]
  simpa only [LinearMap.mem_range, LinearMap.mem_ker, finiteTernaryASLinearMap_apply] using h

private def finiteTernaryASFiberEquivKer (a x₀ : F) (hx₀ : x₀ ^ 3 - x₀ = a) :
    {x : F // x ^ 3 - x = a} ≃ (finiteTernaryASLinearMap F).ker where
  toFun x := ⟨x.val - x₀, by
    change finiteTernaryASLinearMap F (x.val - x₀) = 0
    rw [map_sub, finiteTernaryASLinearMap_apply, finiteTernaryASLinearMap_apply,
      x.property, hx₀, sub_self]⟩
  invFun x := ⟨x.val + x₀, by
    change finiteTernaryASLinearMap F (x.val + x₀) = a
    rw [map_add, show finiteTernaryASLinearMap F x.val = 0 from x.property,
      finiteTernaryASLinearMap_apply, hx₀, zero_add]⟩
  left_inv x := Subtype.ext (sub_add_cancel x.val x₀)
  right_inv x := Subtype.ext (add_sub_cancel_right x.val x₀)

theorem finiteTernaryAS_fiber_card (a : F) :
    Fintype.card {x : F // x ^ 3 - x = a} =
      if Algebra.trace (ZMod 3) F a = 0 then 3 else 0 := by
  by_cases ha : Algebra.trace (ZMod 3) F a = 0
  · rw [if_pos ha]
    obtain ⟨x₀, hx₀⟩ := (finiteTernaryAS_exists_iff_trace_zero F a).mpr ha
    rw [Fintype.card_congr (finiteTernaryASFiberEquivKer F a x₀ hx₀),
      Module.card_eq_pow_finrank (K := ZMod 3), finiteTernaryASLinearMap_kernel_finrank,
      ZMod.card, pow_one]
  · rw [if_neg ha]
    haveI : IsEmpty {x : F // x ^ 3 - x = a} := ⟨fun x =>
      ha ((finiteTernaryAS_exists_iff_trace_zero F a).mp ⟨x.val, x.property⟩)⟩
    exact Fintype.card_of_isEmpty

end Ladic
