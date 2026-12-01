/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.RankOneDualEvaluation
public import Ladic.FaithfullyFlatFiniteProjectiveDescent
public import Mathlib.LinearAlgebra.Dual.BaseChange
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

/-! Rank-one invertibility descends from a faithfully flat trivialization. The
proof uses finite projective descent and the evaluation map defining
`Module.Invertible`. -/

@[expose] public noncomputable section
open TensorProduct Module
namespace Ladic

/-- The elementary rank-one identity over a ring, transported through a
linear equivalence with that ring. -/
theorem dual_smul_comm_of_line_equiv
    {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (e : M ≃ₗ[R] R) (f : Module.Dual R M) (x y : M) :
    f x • y = f y • x := by
  have hf (z : M) : f z = e z * f (e.symm 1) := by
    have hz : z = e z • e.symm 1 := by
      apply e.injective
      simp only [map_smul, e.apply_symm_apply, smul_eq_mul, mul_one]
    calc
      f z = f (e z • e.symm 1) := congrArg f hz
      _ = e z * f (e.symm 1) := f.map_smul _ _
  apply e.injective
  change e (f x • y) = e (f y • x)
  rw [map_smul, map_smul]
  change f x * e y = f y * e x
  rw [hf x, hf y]
  ac_rfl

/-- A module which becomes a free line over a faithful algebra is itself
faithful as a module over the base ring. -/
theorem faithfulSMul_of_baseChange_line
    (R S M : Type*) [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] [FaithfulSMul R S]
    (e : S ⊗[R] M ≃ₗ[S] S) : FaithfulSMul R M where
  eq_of_smul_eq_smul {a b} h := by
    have ht (z : S ⊗[R] M) : a • z = b • z := by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [smul_add, hx, hy]
      | tmul s m =>
        simpa only [TensorProduct.tmul_smul] using congrArg (fun n => s ⊗ₜ[R] n) (h m)
    apply eq_of_smul_eq_smul (α := S)
    intro s
    obtain ⟨z, rfl⟩ := e.surjective s
    exact ((e.restrictScalars R).map_smul a z).symm.trans
      ((congrArg e (ht z)).trans ((e.restrictScalars R).map_smul b z))

/-- The rank-one scalar identity descends by faithful flatness. Only the
canonical base-change map on duals is used, not a dual-basechange equivalence. -/
theorem dual_smul_comm_of_faithfullyFlat_line
    (R S M : Type*) [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] [Module.FaithfullyFlat R S]
    (e : S ⊗[R] M ≃ₗ[S] S) (f : Module.Dual R M) (x y : M) :
    f x • y = f y • x := by
  have h := dual_smul_comm_of_line_equiv e (f.baseChange S) ((1 : S) ⊗ₜ[R] x)
    ((1 : S) ⊗ₜ[R] y)
  have ht : (1 : S) ⊗ₜ[R] (f x • y) = (1 : S) ⊗ₜ[R] (f y • x) := by
    have h' : algebraMap R S (f x) • ((1 : S) ⊗ₜ[R] y) =
        algebraMap R S (f y) • ((1 : S) ⊗ₜ[R] x) := by
      simpa only [Module.Dual.baseChange_apply_tmul, Algebra.smul_def, mul_one] using h
    simpa only [algebraMap_smul, TensorProduct.tmul_smul] using h'
  apply sub_eq_zero.mp
  apply (Module.FaithfullyFlat.one_tmul_eq_zero_iff R M (A := S) _).mp
  rw [TensorProduct.tmul_sub, ht, sub_self]

/-- A faithfully flat free-line trivialization makes the original module
invertible, with no finiteness or projectivity assumptions added. -/
theorem invertible_of_faithfullyFlat_line
    (R S M : Type*) [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] [Module.FaithfullyFlat R S]
    (e : S ⊗[R] M ≃ₗ[S] S) : Module.Invertible R M := by
  obtain ⟨hfin, hproj⟩ := finiteProjective_of_faithfullyFlat_line R S M e
  letI := hfin
  letI := hproj
  letI : FaithfulSMul R M := faithfulSMul_of_baseChange_line R S M e
  exact invertible_of_finiteProjective_rankOne R M
    (dual_smul_comm_of_faithfullyFlat_line R S M e)

end Ladic
