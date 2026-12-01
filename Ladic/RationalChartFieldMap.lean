/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.RationalChartFunctionField

@[expose] public noncomputable section
namespace Ladic
open Polynomial
variable {K : Type*} [Field K]

theorem rationalChartToFunctionField_aeval (ρ : RatFunc K →ₐ[K] RatFunc K) :
    let f := ρ RatFunc.X
    (rationalChartToFunctionField f.denom f.denom_ne_zero).comp
      (aeval (rationalChartCoordinate f.num f.denom)).toRingHom =
      ρ.toRingHom.comp (algebraMap K[X] (RatFunc K)) := by
  dsimp only
  apply Polynomial.ringHom_ext
  · intro c
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, aeval_C]
    change rationalChartToFunctionField _ _ (rationalChartPolynomialMap _ (C c)) =
      ρ (algebraMap K (RatFunc K) c)
    rw [rationalChartToFunctionField_polynomial, ρ.commutes]
    rfl
  · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      aeval_X, RatFunc.algebraMap_X]
    exact rationalChartToFunctionField_num_denom (ρ RatFunc.X)

theorem rationalDenominators_prime_cover (f : RatFunc K) (hf : f ≠ 0)
    (p : PrimeSpectrum K[X]) :
    f.denom ∉ p.asIdeal ∨ f⁻¹.denom ∉ p.asIdeal := by
  by_cases hQ : f.denom ∈ p.asIdeal
  · right
    intro hi
    have hP : f.num ∈ p.asIdeal :=
      (Ideal.mem_iff_of_associated (RatFunc.associated_denom_inv hf)).mp hi
    obtain ⟨a, b, hab⟩ := RatFunc.isCoprime_num_denom f
    have h1 : (1 : K[X]) ∈ p.asIdeal := by
      rw [← hab]
      exact p.asIdeal.add_mem (p.asIdeal.mul_mem_left a hP) (p.asIdeal.mul_mem_left b hQ)
    exact p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem p.asIdeal h1 isUnit_one)
  · exact Or.inl hQ

end Ladic
