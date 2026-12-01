/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiGrossPlaneEtaleAlgebraSource
import SuzukiGrossPlaneBranchIndicesSource

/-! The first stage of the affine quotient cover over an invertible
value of t. Its degree is q²+1 and its derivative is a unit at the
universal root. The calculation works over a characteristic-two ring. -/
noncomputable section
namespace Suzuki.GrossPlane
open Polynomial
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
variable (n : ℕ) {A : Type*} [CommRing A] [Nontrivial A] [CharP A 2]

def torusEquation (t : Aˣ) : A[X] := dicksonNumerator n X ^ e n - C (t:A) * X ^ (q n ^ 2)

omit [CharP A 2] in
private theorem dickson_monic_degree : (dicksonNumerator n (X : A[X])).Monic ∧
    (dicksonNumerator n (X : A[X])).natDegree = q n + 2*h n + 1 := by
  have hq := q_gt_one n
  have hh := h_pos n
  have h₁ : (1 + (X : A[X]) ^ q n).natDegree = q n := by
    rw [natDegree_add_eq_right_of_natDegree_lt]
    · simp
    · simpa using (show 0 < q n by omega)
  have h₂ : (1 + (X : A[X]) ^ q n + X ^ (q n + 2*h n)).natDegree = q n + 2*h n := by
    rw [natDegree_add_eq_right_of_natDegree_lt]
    · simp
    · simpa [h₁] using (show q n < q n + 2*h n by omega)
  have hlt : (1 + (X : A[X]) ^ q n + X ^ (q n + 2*h n)).natDegree <
      ((X : A[X]) ^ (q n + 2*h n + 1)).natDegree := by simp [h₂]
  exact ⟨(monic_X_pow _).add_of_right (degree_lt_degree hlt),
    (natDegree_add_eq_right_of_natDegree_lt hlt).trans (natDegree_X_pow _)⟩

omit [CharP A 2] in
theorem torusEquation_monic_degree (t : Aˣ) : (torusEquation n t).Monic ∧
    (torusEquation n t).natDegree = q n ^ 2 + 1 := by
  obtain ⟨hm,hd⟩ := dickson_monic_degree (A := A) n
  have hdeg : ((dicksonNumerator n (X : A[X])) ^ e n).natDegree = q n ^ 2 + 1 := by
    rw [hm.natDegree_pow,hd,mul_comm,coxeter_product]
  have hlt : (C (t:A) * X ^ (q n ^ 2)).natDegree <
      ((dicksonNumerator n (X : A[X])) ^ e n).natDegree := by
    rw [hdeg]
    exact (natDegree_C_mul_le _ _).trans_lt (by simp)
  exact ⟨(hm.pow _).sub_of_left (degree_lt_degree hlt),
    (natDegree_sub_eq_left_of_natDegree_lt hlt).trans hdeg⟩

private theorem oddCast {B : Type*} [CommRing B] [CharP B 2] {m : ℕ} (hm : Odd m) : (m : B) = 1 :=
  natCast_eq_one_of_odd_of_two_eq_zero hm (CharTwo.two_eq_zero)

omit [Nontrivial A] in
theorem torusEquation_derivative (t : Aˣ) :
    (torusEquation n t).derivative = dicksonNumerator n X ^ (e n - 1) * X ^ (q n + 2*h n) := by
  have hq : (q n : A) = 0 := by simp [q,CharTwo.two_eq_zero]
  have hd : (dicksonNumerator n (X : A[X])).derivative = X ^ (q n + 2*h n) := by
    have hz : ((q n + 2*h n : ℕ) : A) = 0 := by simp [hq,CharTwo.two_eq_zero]
    simp [dicksonNumerator,Polynomial.derivative_X_pow,hq,hz]
  simp [torusEquation,Polynomial.derivative_pow,hd,
    hq,oddCast (B := A) (e_odd n)]

omit [Nontrivial A] [CharP A 2] in
theorem torusEquation_units (t : Aˣ) : IsUnit (AdjoinRoot.root (torusEquation n t)) ∧
    IsUnit (dicksonNumerator n (AdjoinRoot.root (torusEquation n t))) := by
  let f := torusEquation n t
  let x := AdjoinRoot.root f
  let b := dicksonNumerator n x
  have eqn : b ^ e n = algebraMap A _ (t:A) * x ^ (q n ^ 2) := by
    apply sub_eq_zero.mp
    have hz : aeval x f = 0 := (AdjoinRoot.aeval_eq f).trans AdjoinRoot.mk_self
    simpa [f,torusEquation,b,dicksonNumerator] using hz
  have hq := q_gt_one n
  have hx : IsUnit x := by
    apply ((dickson_coprime n x).pow_left (m := e n)).symm.isUnit_of_dvd
    change x ∣ b ^ e n
    rw [eqn]
    exact dvd_mul_of_dvd_right (dvd_pow_self x (by positivity : q n ^ 2 ≠ 0)) _
  have hb : IsUnit b := (isUnit_pow_iff (e_pos n).ne').mp (eqn ▸ (t.isUnit.map _).mul (hx.pow _))
  exact ⟨hx,hb⟩

theorem torusEquation_etale (t : Aˣ) : Algebra.Etale A (AdjoinRoot (torusEquation n t)) := by
  let f := torusEquation n t
  obtain ⟨hx,hb⟩ := torusEquation_units n t
  apply etale_of_unit_derivative _ (torusEquation_monic_degree n t).1
  rw [torusEquation_derivative]
  change IsUnit (AdjoinRoot.mk f (dicksonNumerator n X ^ (e n - 1) * X ^ (q n + 2*h n)))
  simp only [map_mul,map_pow,dicksonNumerator,map_add,map_one]
  exact (hb.pow (e n - 1)).mul (hx.pow (q n + 2*h n))

end Suzuki.GrossPlane
