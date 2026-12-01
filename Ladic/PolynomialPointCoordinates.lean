/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.AlgClosedPolynomialPoints

/-! Affine-line points retain their coordinate, and an open chart maps
each of them to a nongeneric point of the original scheme. -/
@[expose] public noncomputable section
namespace Ladic
open Polynomial AlgebraicGeometry TopologicalSpace
variable {K : Type*} [Field K]

theorem polynomialPointIdeal_X_mem_iff (c : K) :
    X ∈ polynomialPointIdeal c ↔ c = 0 := by
  rw [polynomialPointIdeal, ← ker_evalRingHom, RingHom.mem_ker]
  simp

theorem polynomialPointIdeal_injective : Function.Injective (polynomialPointIdeal (K := K)) := by
  intro c d h
  have hm : X - C c ∈ polynomialPointIdeal d := h ▸ Ideal.subset_span (Set.mem_singleton _)
  rw [polynomialPointIdeal, ← ker_evalRingHom, RingHom.mem_ker] at hm
  simpa using (sub_eq_zero.mp (by simpa using hm : d - c = 0)).symm

theorem openChart_polynomialPoint_nonGeneric {Y : Scheme} [IsIntegral Y]
    (i : Spec (.of K[X]) ⟶ Y) [IsOpenImmersion i] (c : K) :
    i ⟨polynomialPointIdeal c, inferInstance⟩ ≠ genericPoint Y := by
  intro he
  have hg := genericPoint_eq_of_isOpenImmersion i
  rw [genericPoint_eq_bot_of_affine] at hg
  have hp := i.isOpenEmbedding.injective (he.trans hg.symm)
  exact polynomialPointIdeal_ne_bot c (congrArg PrimeSpectrum.asIdeal hp)

end Ladic
