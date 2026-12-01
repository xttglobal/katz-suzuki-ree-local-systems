/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.RationalInversionDegree

/-! The regular target coordinate at infinity has a valid denominator in
the inverse source chart. Its Wronskian order is the infinity Jacobian
order, so it computes the local differential length. -/

@[expose] public noncomputable section
namespace Ladic
open Polynomial
variable {K : Type*} [Field K]

theorem rationalInverseChart_denom_eval_zero_ne (f : RatFunc K) (hf : f ≠ 0)
    (hdeg : f.intDegree ≤ 0) :
    ((RationalInversion.coordinateInversion K).symm f).denom.eval 0 ≠ 0 := by
  let g := (RationalInversion.coordinateInversion K).symm f
  have hg : g ≠ 0 := (_root_.map_ne_zero _).mpr hf
  have hd := rationalInversion_intDegree (RationalInversion.coordinateInversion K).toAlgHom
    (RationalInversion.coordinateInversion_X K) g hg
  have hd' : f.intDegree =
      (g.denom.rootMultiplicity 0 : ℤ) - (g.num.rootMultiplicity 0 : ℤ) := by
    change ((RationalInversion.coordinateInversion K)
      ((RationalInversion.coordinateInversion K).symm f)).intDegree = _ at hd
    rwa [AlgEquiv.apply_symm_apply] at hd
  intro hzero
  have hnum : g.num.eval 0 ≠ 0 := by
    intro hn
    obtain ⟨a, b, hab⟩ := g.isCoprime_num_denom
    have he := congrArg (Polynomial.eval 0) hab
    simp only [eval_add, eval_mul, hn, show g.denom.eval 0 = 0 from hzero,
      mul_zero, add_zero, eval_one] at he
    exact zero_ne_one he
  have hn := rootMultiplicity_eq_zero hnum
  have hpos : 0 < g.denom.rootMultiplicity 0 :=
    (rootMultiplicity_pos g.denom_ne_zero).mpr hzero
  omega

theorem rationalInfinityTarget_intDegree_le_zero (f : RatFunc K) :
    (rationalInfinityTarget f).intDegree ≤ 0 := by
  unfold rationalInfinityTarget
  split_ifs with h
  · rw [RatFunc.intDegree]
    omega
  · rw [RatFunc.intDegree_inv, RatFunc.intDegree]
    omega

theorem rationalInfinityTarget_ne_zero (f : RatFunc K) (hf : f ≠ 0) :
    rationalInfinityTarget f ≠ 0 := by
  unfold rationalInfinityTarget
  split <;> simp_all

theorem rationalInfinity_inverseChart_regular (f : RatFunc K) (hf : f ≠ 0) :
    ((RationalInversion.coordinateInversion K).symm (rationalInfinityTarget f)).denom.eval 0 ≠ 0 :=
  rationalInverseChart_denom_eval_zero_ne _ (rationalInfinityTarget_ne_zero f hf)
    (rationalInfinityTarget_intDegree_le_zero f)

theorem rationalInfinity_inverseChart_order (f : RatFunc K) (hf : f ≠ 0)
    (hw : rationalWronskian f ≠ 0) :
    ((rationalWronskian ((RationalInversion.coordinateInversion K).symm
      (rationalInfinityTarget f))).rootMultiplicity 0 : ℤ) =
        2*(max f.num.natDegree f.denom.natDegree : ℕ) -
          (rationalWronskian f).natDegree - 2 := by
  let g := (RationalInversion.coordinateInversion K).symm (rationalInfinityTarget f)
  have hD : rationalDerivative K f ≠ 0 := by
    rw [rationalDerivative_eq_wronskian]
    exact div_ne_zero (RatFunc.algebraMap_ne_zero hw)
      (pow_ne_zero _ (RatFunc.algebraMap_ne_zero f.denom_ne_zero))
  have hj := rationalInfinityJacobian_ne_zero f hf hD
  have hdg : rationalDerivative K g =
      (RationalInversion.coordinateInversion K).symm (rationalInfinityJacobian f) :=
    rationalDerivative_inverseCoordinate (rationalInfinityTarget f)
  have hwg : rationalWronskian g ≠ 0 := by
    intro hz
    have hz' : rationalDerivative K g = 0 := by
      rw [rationalDerivative_eq_wronskian, hz, map_zero, zero_div]
    rw [hdg] at hz'
    exact hj ((_root_.map_eq_zero _).mp hz')
  have hdeg := rationalInversion_derivative_intDegree
    (RationalInversion.coordinateInversion K).toAlgHom
    (RationalInversion.coordinateInversion_X K) g
    (rationalInfinity_inverseChart_regular f hf) hwg
  have he : (rationalInfinityJacobian f).intDegree =
      -((rationalWronskian g).rootMultiplicity 0 : ℤ) := by
    change ((RationalInversion.coordinateInversion K) (rationalDerivative K g)).intDegree = _ at hdeg
    rwa [hdg, AlgEquiv.apply_symm_apply] at hdeg
  rw [rationalInfinityJacobian_intDegree f hf hw] at he
  change ((rationalWronskian g).rootMultiplicity 0 : ℤ) = _
  omega

end Ladic
