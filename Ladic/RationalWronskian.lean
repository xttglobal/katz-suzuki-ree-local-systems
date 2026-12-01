/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.RationalKaehlerDerivative
public import Mathlib.Algebra.Polynomial.Degree.Monomial

/-! Nonvanishing and the sharp degree bound for the differential numerator
of a separable rational map. The cancellation in degree 2d-1 is retained
in arbitrary characteristic. These are classical rational-curve facts. -/

@[expose] public noncomputable section
namespace Ladic
open Polynomial IntermediateField
open scoped algebraAdjoinAdjoin

theorem rationalWronskian_ne_zero {K : Type*} [Field K] (f : RatFunc K)
    (hf : ¬ ∃ c, f = RatFunc.C c)
    [Algebra.IsSeparable K⟮f⟯ (RatFunc K)] : rationalWronskian f ≠ 0 := by
  intro hw
  obtain ⟨hQ, hP⟩ := f.isCoprime_num_denom.symm.wronskian_eq_zero_iff.mp hw
  have hd : derivative (f.minpolyX K⟮f⟯) = 0 := by
    simp only [RatFunc.minpolyX, derivative_sub, derivative_map, derivative_C_mul,
      hP, hQ, Polynomial.map_zero, mul_zero, sub_self]
  have hm := minpoly.eq_of_irreducible (f.irreducible_minpolyX hf) f.minpolyX_aeval_X
  have hz : derivative (minpoly K⟮f⟯ (RatFunc.X : RatFunc K)) = 0 := by
    rw [← hm, derivative_mul, hd, derivative_C]
    simp
  have hn : aeval (RatFunc.X : RatFunc K)
      (derivative (minpoly K⟮f⟯ (RatFunc.X : RatFunc K))) ≠ 0 :=
    (Algebra.IsSeparable.isSeparable K⟮f⟯ (RatFunc.X : RatFunc K)).aeval_derivative_ne_zero
      (minpoly.aeval K⟮f⟯ (RatFunc.X : RatFunc K))
  exact hn (by rw [hz, map_zero])

theorem wronskian_natDegree_le_twice_max_sub_two {K : Type*} [Field K]
    (P Q : K[X]) (hw : wronskian Q P ≠ 0) :
    (wronskian Q P).natDegree ≤ 2 * max P.natDegree Q.natDegree - 2 := by
  have hlt := natDegree_wronskian_lt_add hw
  by_cases he : P.natDegree = Q.natDegree
  · let d := P.natDegree
    have hd : 1 ≤ d := by dsimp [d]; omega
    have hP : P.natDegree ≤ d := le_rfl
    have hQ : Q.natDegree ≤ d := by dsimp [d]; omega
    have hdP : P.derivative.natDegree ≤ d-1 := natDegree_derivative_le P
    have hdQ : Q.derivative.natDegree ≤ d-1 :=
      (natDegree_derivative_le Q).trans (Nat.sub_le_sub_right hQ 1)
    have hc1 := coeff_mul_add_eq_of_natDegree_le hQ hdP
    have hc2 := coeff_mul_add_eq_of_natDegree_le hdQ hP
    rw [show d+(d-1) = 2*d-1 by omega] at hc1
    rw [show d-1+d = 2*d-1 by omega] at hc2
    have hc : (wronskian Q P).coeff (2*d-1) = 0 := by
      rw [wronskian, coeff_sub, hc1, hc2, coeff_derivative, coeff_derivative,
        Nat.sub_add_cancel hd]
      ring
    have hb : (wronskian Q P).natDegree ≤ 2*d-1 := by dsimp [d]; omega
    have hh := natDegree_le_pred hb hc
    dsimp [d] at hh
    omega
  · have hP := le_max_left P.natDegree Q.natDegree
    have hQ := le_max_right P.natDegree Q.natDegree
    omega

theorem rationalDerivative_ne_zero {K : Type*} [Field K] (f : RatFunc K)
    (hf : ¬ ∃ c, f = RatFunc.C c)
    [Algebra.IsSeparable K⟮f⟯ (RatFunc K)] : rationalDerivative K f ≠ 0 := by
  rw [rationalDerivative_eq_wronskian]
  exact div_ne_zero (RatFunc.algebraMap_ne_zero (rationalWronskian_ne_zero f hf))
    (pow_ne_zero _ (RatFunc.algebraMap_ne_zero f.denom_ne_zero))

end Ladic
