/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

@[expose] public section
open TensorProduct IsLocalRing
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- Both contractions of a maximal ideal in an integral local tensor product
are the specified maximal ideals. No residue-field hypothesis is needed. -/
theorem integral_tensor_maximal_comap (A B C : Type*)
    [CommRing A] [CommRing B] [CommRing C]
    [IsLocalRing A] [IsLocalRing B] [IsLocalRing C]
    [Algebra A B] [Algebra A C] [Algebra.IsIntegral A C]
    [IsLocalHom (algebraMap A B)] [IsLocalHom (algebraMap A C)]
    (M : Ideal (B ⊗[A] C)) [M.IsMaximal] :
    M.comap (Algebra.TensorProduct.includeLeft : B →ₐ[A] B ⊗[A] C) = maximalIdeal B ∧
    M.comap (Algebra.TensorProduct.includeRight : C →ₐ[A] B ⊗[A] C) = maximalIdeal C := by
  have hB : M.comap (algebraMap B (B ⊗[A] C)) = maximalIdeal B :=
    eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal M)
  refine ⟨hB, ?_⟩
  let P := M.comap (Algebra.TensorProduct.includeRight : C →ₐ[A] B ⊗[A] C)
  have hP : P.comap (algebraMap A C) = maximalIdeal A := by
    calc
      P.comap (algebraMap A C) =
          (M.comap (algebraMap B (B ⊗[A] C))).comap (algebraMap A B) := by
        ext a
        simp only [Ideal.mem_comap, P]
        rw [AlgHom.commutes, ← IsScalarTower.algebraMap_apply A B (B ⊗[A] C)]
      _ = maximalIdeal A := by rw [hB, maximalIdeal_comap]
  exact eq_maximalIdeal (Ideal.isMaximal_of_isIntegral_of_isMaximal_comap P
    (hP ▸ maximalIdeal.isMaximal A))

end Ladic
