/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic

@[expose] public noncomputable section

namespace Ladic

variable {k F J : Type*} [Field k] [Field F] [Algebra k F] [IsAlgClosed k]
  [Fintype J] [DecidableEq J]

omit [DecidableEq J] in
/-- A scalar preserving a nonzero finite span over algebraically closed
constants must itself be constant. -/
theorem row_eigenvalue_mem_constants (w : J → F) (hw : ∃ i, w i ≠ 0)
    (M : Matrix J J k) (a : F)
    (he : ∀ i, Matrix.vecMul w (M.map (algebraMap k F)) i = a * w i) :
    a ∈ (algebraMap k F).range := by
  let N := Submodule.span k (Set.range w)
  have hN : N ≠ ⊥ := by
    intro hz
    obtain ⟨i, hi⟩ := hw
    have hm : w i ∈ N := Submodule.subset_span ⟨i, rfl⟩
    rw [hz, Submodule.mem_bot] at hm
    exact hi hm
  have hp : ∀ x ∈ N, a • x ∈ N := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      change a * w i ∈ N
      rw [← he i]
      change (∑ j, w j * algebraMap k F (M j i)) ∈ N
      apply N.sum_mem
      intro j _
      simpa only [Algebra.smul_def, mul_comm] using
        N.smul_mem (M j i) (Submodule.subset_span ⟨j, rfl⟩)
    | zero => simpa only [smul_zero] using N.zero_mem
    | add x y _ _ hx hy => simpa only [smul_add] using N.add_mem hx hy
    | smul b x _ hx =>
      simpa only [Algebra.smul_def, smul_eq_mul, mul_left_comm] using N.smul_mem b hx
  have hi : IsIntegral k a := isIntegral_of_smul_mem_submodule N hN
    (Submodule.fg_span (Set.finite_range w)) a hp
  exact hi.mem_range_algebraMap_of_minpoly_splits (K := k) (IsAlgClosed.splits _)

/-- A constant matrix fixing an independent function row projectively is scalar. -/
theorem matrix_scalar_of_row_eigenvector (w : J → F) (hw : LinearIndependent k w)
    (hn : ∃ i, w i ≠ 0) (M : Matrix J J k) (a : F)
    (he : ∀ i, Matrix.vecMul w (M.map (algebraMap k F)) i = a * w i) :
    ∃ b : k, algebraMap k F b = a ∧ M = Matrix.diagonal (fun _ => b) := by
  obtain ⟨b, hb⟩ := row_eigenvalue_mem_constants w hn M a he
  refine ⟨b, hb, ?_⟩
  ext i j
  have hs : Fintype.linearCombination k w (fun l => M l j) =
      Fintype.linearCombination k w (Pi.single j b) := by
    rw [Fintype.linearCombination_apply_single]
    simpa [Fintype.linearCombination_apply, Matrix.vecMul, dotProduct,
      Algebra.smul_def, mul_comm, ← hb] using he j
  have hc := congrFun (hw.fintypeLinearCombination_injective hs) i
  simpa [Matrix.diagonal, Pi.single_apply, eq_comm] using hc

end Ladic
