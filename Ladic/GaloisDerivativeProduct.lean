/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Roots

/-! For a generator of a finite Galois extension, the derivative of its
minimal polynomial is the product of its nonidentity displacements. -/

@[expose] public noncomputable section
namespace Ladic
open Polynomial
open scoped Classical

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
  [FiniteDimensional K L] [IsGalois K L] [Fintype (L ≃ₐ[K] L)]

theorem galois_generator_minpoly_product (x : L)
    (hx : Algebra.adjoin K ({x} : Set L) = ⊤) :
    (minpoly K x).map (algebraMap K L) =
      ∏ σ : L ≃ₐ[K] L, (X - C (σ x)) := by
  have hint : IsIntegral K x := Algebra.IsIntegral.isIntegral x
  have hinj : Function.Injective (fun σ : L ≃ₐ[K] L => σ x) := by
    intro σ τ he
    have hh : σ.toAlgHom = τ.toAlgHom := AlgHom.ext_of_adjoin_eq_top hx (by
      intro y hy
      have hyx := Set.mem_singleton_iff.mp hy
      exact hyx ▸ he)
    apply AlgEquiv.ext
    intro y
    exact congrArg (fun f : L →ₐ[K] L => f y) hh
  have hF : IntermediateField.adjoin K ({x} : Set L) = ⊤ :=
    (IntermediateField.adjoin_eq_top_iff_of_isAlgebraic
      (fun y _ => Algebra.IsAlgebraic.isAlgebraic y)).mpr hx
  have hd : (minpoly K x).natDegree = Module.finrank K L := by
    rw [← IntermediateField.adjoin.finrank hint, hF, IntermediateField.finrank_top']
  apply eq_of_monic_of_dvd_of_natDegree_le
    (monic_prod_X_sub_C _ _) ((minpoly.monic hint).map _)
  · apply Fintype.prod_dvd_of_coprime (pairwise_coprime_X_sub_C hinj)
    intro σ
    apply dvd_iff_isRoot.mpr
    change eval (σ x) ((minpoly K x).map (algebraMap K L)) = 0
    rw [eval_map]
    change aeval (σ x) (minpoly K x) = 0
    rw [aeval_algHom_apply, minpoly.aeval, map_zero]
  · rw [natDegree_map_eq_of_injective (algebraMap K L).injective,
      natDegree_prod_of_monic Finset.univ (fun σ : L ≃ₐ[K] L => X - C (σ x))
        (fun σ _ => monic_X_sub_C (σ x)), hd]
    simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]

theorem galois_generator_derivative_product (x : L)
    (hx : Algebra.adjoin K ({x} : Set L) = ⊤) :
    aeval x (derivative (minpoly K x)) =
      ∏ σ ∈ Finset.univ.erase (1 : L ≃ₐ[K] L), (x - σ x) := by
  classical
  rw [aeval_def, ← eval_map, ← derivative_map,
    galois_generator_minpoly_product x hx, derivative_prod_finset]
  simp only [derivative_X_sub_C, mul_one, eval_finsetSum, eval_prod,
    eval_sub, eval_X, eval_C]
  apply Finset.sum_eq_single (1 : L ≃ₐ[K] L)
  · intro σ _ hσ
    apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hσ, Finset.mem_univ _⟩)
    simp
  · intro h
    exact False.elim (h (Finset.mem_univ _))

end Ladic
