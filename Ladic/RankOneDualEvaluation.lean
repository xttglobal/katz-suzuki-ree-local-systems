/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.Finiteness.Projective

/-! A finite dual family constructs the inverse of evaluation for a faithful
rank-one module. No freeness of the module over the base is required. -/

@[expose] public noncomputable section
open TensorProduct Module
namespace Ladic
variable (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]

/-- A finite projective module has a finite dual family, extracted from a
splitting of a finite free presentation. -/
theorem finiteProjective_exists_dual_family [Module.Finite R M] [Module.Projective R M] :
    ∃ (n : ℕ) (x : Fin n → M) (f : Fin n → Module.Dual R M),
      ∀ m : M, ∑ i, f i m • x i = m := by
  classical
  obtain ⟨n, p, s, _, _, hps⟩ := Module.Finite.exists_comp_eq_id_of_projective R M
  let b := Pi.basisFun R (Fin n)
  refine ⟨n, (fun i => p (b i)), (fun i => (b.coord i).comp s), ?_⟩
  intro m
  have hb := congrArg p (b.sum_repr (s m))
  have hs : p (s m) = m := DFunLike.congr_fun hps m
  have hb' : (∑ i, ((b.coord i).comp s) m • p (b i)) = p (s m) := by
    simpa only [LinearMap.comp_apply, Module.Basis.coord_apply, map_sum, map_smul] using hb
  exact hb'.trans hs

/-- Evaluation is an isomorphism when a finite dual family satisfies the
rank-one scalar identity. The inverse is the dual-family coevaluation tensor. -/
theorem invertible_of_dual_family [FaithfulSMul R M]
    {ι : Type*} [Fintype ι] (x : ι → M) (f : ι → Module.Dual R M)
    (hf : ∀ m : M, ∑ i, f i m • x i = m)
    (hline : ∀ (g : Module.Dual R M) (a b : M), g a • b = g b • a) :
    Module.Invertible R M := by
  classical
  let t : Module.Dual R M ⊗[R] M := ∑ i, f i ⊗ₜ[R] x i
  have ht : contractLeft R M t = 1 := by
    apply eq_of_smul_eq_smul (α := M)
    intro m
    change (contractLeft R M (∑ i, f i ⊗ₜ[R] x i)) • m = (1 : R) • m
    simp only [map_sum, contractLeft_apply, Finset.sum_smul, one_smul]
    exact (Finset.sum_congr rfl (fun i _ => hline (f i) (x i) m)).trans (hf m)
  have hdual (g k : Module.Dual R M) (m : M) : k m • g = g m • k := by
    ext a
    have h := congrArg g (hline k m a)
    simpa only [LinearMap.smul_apply, map_smul, smul_eq_mul, mul_comm] using h
  have hexp (z : Module.Dual R M ⊗[R] M) : z = contractLeft R M z • t := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => rw [map_add, add_smul, ← ha, ← hb]
    | tmul g m =>
      calc
        g ⊗ₜ[R] m = g ⊗ₜ[R] (∑ i, f i m • x i) := congrArg (fun y => g ⊗ₜ[R] y) (hf m).symm
        _ = ∑ i, (g m • f i) ⊗ₜ[R] x i := by
          rw [TensorProduct.tmul_sum]
          apply Finset.sum_congr rfl
          intro i _
          rw [← TensorProduct.smul_tmul, hdual]
        _ = contractLeft R M (g ⊗ₜ[R] m) • t := by
          simp only [contractLeft_apply, t, Finset.smul_sum, TensorProduct.smul_tmul']
  refine ⟨⟨?_, ?_⟩⟩
  · intro a b hab
    exact (hexp a).trans ((congrArg (fun c : R => c • t) hab).trans (hexp b).symm)
  · intro r
    refine ⟨r • t, ?_⟩
    simp only [map_smul, ht, smul_eq_mul, mul_one]

/-- A faithful finite projective module with the rank-one scalar identity
is invertible in the algebraic Picard-group sense. -/
theorem invertible_of_finiteProjective_rankOne [Module.Finite R M]
    [Module.Projective R M] [FaithfulSMul R M]
    (hline : ∀ (g : Module.Dual R M) (a b : M), g a • b = g b • a) :
    Module.Invertible R M := by
  obtain ⟨n, x, f, hf⟩ := finiteProjective_exists_dual_family R M
  exact invertible_of_dual_family R M x f hf hline

end Ladic
