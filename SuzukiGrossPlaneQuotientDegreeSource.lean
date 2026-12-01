/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiGrossPlaneInvariantSource
import Mathlib.RingTheory.Coprime.Lemmas

/-! Global degrees in the explicit plane quotient. Computing the
coprime numerator and denominator excludes cancellation in every
characteristic-two geometric fiber. -/
noncomputable section
namespace Suzuki.GrossPlane
open Polynomial GCDMonoid IntermediateField
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
local notation "k" => GeometricConstants
local notation "K₀" => RatFunc GeometricConstants
variable (n : ℕ)

def borelPolynomial : k[X] := (X ^ q n + X) ^ (q n - 1)
def quotientNumerator : k[X] := dicksonNumerator n (borelPolynomial n) ^ e n
def quotientDenominator : k[X] := borelPolynomial n ^ (q n ^ 2)
def rationalQuotient : K₀ := algebraMap k[X] K₀ (quotientNumerator n) /
    algebraMap k[X] K₀ (quotientDenominator n)

theorem dickson_coprime {A : Type*} [CommRing A] (x : A) : IsCoprime (dicksonNumerator n x) x := by
  have hq := q_gt_one n
  let u := x ^ (q n - 1) + x ^ (q n + 2*h n - 1) + x ^ (q n + 2*h n)
  refine ⟨1,-u,?_⟩
  have collapse (m : ℕ) (hm : 0 < m) : x ^ (m-1) * x = x ^ m := by
    rw [←pow_succ, Nat.sub_add_cancel (by omega)]
  simp only [one_mul,neg_mul,u,add_mul,collapse _ (by omega : 0 < q n),
    collapse _ (by omega : 0 < q n + 2*h n),←pow_succ,dicksonNumerator]
  ring

theorem quotient_coprime : IsCoprime (quotientNumerator n) (quotientDenominator n) :=
  (dickson_coprime n (borelPolynomial n)).pow_left.pow_right

theorem borelPolynomial_monic : (borelPolynomial n).Monic := by
  apply Monic.pow
  apply (monic_X_pow _).add_of_left _
  exact degree_lt_degree (by simpa using q_gt_one n)

theorem borelPolynomial_degree : (borelPolynomial n).natDegree = (q n - 1) * q n := by
  have hh : (X : k[X]).natDegree < (X ^ q n : k[X]).natDegree := by simpa using q_gt_one n
  simp [borelPolynomial,natDegree_add_eq_left_of_natDegree_lt hh]

theorem dickson_degree : (dicksonNumerator n (X : k[X])).natDegree = q n + 2*h n + 1 := by
  let x := (X : k[X])
  have hq := q_gt_one n
  have hh := h_pos n
  have h₁ : (1 + x ^ q n).natDegree = q n := by
    rw [natDegree_add_eq_right_of_natDegree_lt]
    · simp [x]
    · simpa [x] using (show 0 < q n by omega)
  have h₂ : (1 + x ^ q n + x ^ (q n + 2*h n)).natDegree = q n + 2*h n := by
    rw [natDegree_add_eq_right_of_natDegree_lt]
    · simp [x]
    · simpa [h₁,x] using (show q n < q n + 2*h n by omega)
  unfold dicksonNumerator
  rw [natDegree_add_eq_right_of_natDegree_lt] <;> simp [←show x = X from rfl,h₂,x]

theorem quotientNumerator_degree :
    (quotientNumerator n).natDegree = (q n ^ 2 + 1) * ((q n - 1) * q n) := by
  have hh : dicksonNumerator n (borelPolynomial n) = (dicksonNumerator n (X : k[X])).comp (borelPolynomial n) := by
    simp [dicksonNumerator]
  rw [quotientNumerator,natDegree_pow,hh,natDegree_comp,dickson_degree,borelPolynomial_degree,←coxeter_product]
  ring

theorem rationalQuotient_degree : Module.finrank (adjoin k {rationalQuotient n}) K₀ =
    (q n ^ 2 + 1) * ((q n - 1) * q n) := by
  classical
  let N := quotientNumerator n
  let D := quotientDenominator n
  have hd : D.Monic := (borelPolynomial_monic n).pow _
  have hg : gcd N D = 1 := by
    rw [←NormalizedGCDMonoid.normalize_gcd,normalize_eq_one]
    exact (quotient_coprime n).isUnit_of_dvd' (gcd_dvd_left N D) (gcd_dvd_right N D)
  rw [RatFunc.finrank_eq_max_natDegree]
  change max ((algebraMap k[X] K₀ N / algebraMap k[X] K₀ D).num.natDegree)
      ((algebraMap k[X] K₀ N / algebraMap k[X] K₀ D).denom.natDegree) = _
  rw [RatFunc.num_div,RatFunc.denom_div _ hd.ne_zero,hg]
  simp only [EuclideanDomain.div_one,hd.leadingCoeff,inv_one,C_1,one_mul]
  change max (quotientNumerator n).natDegree (borelPolynomial n ^ (q n ^ 2)).natDegree = _
  rw [quotientNumerator_degree,natDegree_pow,borelPolynomial_degree,max_eq_left]
  gcongr
  omega

end Suzuki.GrossPlane
