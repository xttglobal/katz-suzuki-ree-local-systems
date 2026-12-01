/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiGrossPlaneTorusEquationSource

/-! The R and Z equations above the first quotient equation are finite
étale. Their degrees are q(q−1) and q, respectively. -/
noncomputable section
namespace Suzuki.GrossPlane
open Polynomial
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
variable (n : ℕ) {A : Type*} [CommRing A] [Nontrivial A]

def additivePolynomial : A[X] := X ^ q n + X
def torusREquation (u : A) : A[X] := additivePolynomial n ^ (q n - 1) - C u
def torusZEquation (c : A) : A[X] := additivePolynomial n - C c

private theorem additive_monic_degree : (additivePolynomial (A := A) n).Monic ∧
    (additivePolynomial (A := A) n).natDegree = q n := by
  have hlt : (X : A[X]).natDegree < (X ^ q n : A[X]).natDegree := by simpa using q_gt_one n
  exact ⟨(monic_X_pow _).add_of_left (degree_lt_degree hlt),
    (natDegree_add_eq_left_of_natDegree_lt hlt).trans (natDegree_X_pow _)⟩

theorem torusR_monic_degree (u : A) : (torusREquation n u).Monic ∧
    (torusREquation n u).natDegree = (q n - 1) * q n := by
  obtain ⟨hm,hd⟩ := additive_monic_degree (A := A) n
  have hdeg := (hm.natDegree_pow (q n - 1)).trans (congrArg ((q n - 1) * ·) hd)
  have hq := q_gt_one n
  have hlt : (C u).natDegree < (additivePolynomial n ^ (q n - 1) : A[X]).natDegree := by
    rw [hdeg,natDegree_C]; exact Nat.mul_pos (by omega) (by omega)
  exact ⟨(hm.pow _).sub_of_left (degree_lt_degree hlt),(natDegree_sub_eq_left_of_natDegree_lt hlt).trans hdeg⟩

theorem torusZ_monic_degree (c : A) : (torusZEquation n c).Monic ∧
    (torusZEquation n c).natDegree = q n := by
  obtain ⟨hm,hd⟩ := additive_monic_degree (A := A) n
  have hlt : (C c).natDegree < (additivePolynomial n : A[X]).natDegree := by
    rw [hd,natDegree_C]; exact (q_gt_one n).trans_le' (by decide)
  exact ⟨hm.sub_of_left (degree_lt_degree hlt),(natDegree_sub_eq_left_of_natDegree_lt hlt).trans hd⟩

variable [CharP A 2]

omit [Nontrivial A] in
private theorem additive_derivative : (additivePolynomial (A := A) n).derivative = 1 := by
  have hq : (q n : A) = 0 := by simp [q,CharTwo.two_eq_zero]
  simp [additivePolynomial,Polynomial.derivative_X_pow,hq]

theorem torusR_etale (u : Aˣ) : Algebra.Etale A (AdjoinRoot (torusREquation n (u:A))) := by
  let f := torusREquation n (u:A)
  let a := AdjoinRoot.mk f (additivePolynomial n)
  have hq := q_gt_one n
  have eqn : a ^ (q n - 1) = algebraMap A _ (u:A) := by
    apply sub_eq_zero.mp
    change (AdjoinRoot.mk f (additivePolynomial n)) ^ (q n - 1) - AdjoinRoot.mk f (C (u:A)) = 0
    rw [←map_pow,←map_sub]
    exact AdjoinRoot.mk_self
  have ha : IsUnit a := (isUnit_pow_iff (by omega : q n - 1 ≠ 0)).mp (eqn ▸ u.isUnit.map _)
  have hodd : ((q n - 1 : ℕ) : A) = 1 := by
    have hz : (q n : A) = 0 := by simp [q,CharTwo.two_eq_zero]
    rw [Nat.cast_sub (by omega),Nat.cast_one,hz,zero_sub,CharTwo.neg_eq]
  apply etale_of_unit_derivative _ (torusR_monic_degree n _).1
  have hd : f.derivative = additivePolynomial n ^ (q n - 1 - 1) := by
    simp [f,torusREquation,Polynomial.derivative_pow,additive_derivative,hodd]
  rw [hd,map_pow]
  exact ha.pow _

theorem torusZ_etale (c : A) : Algebra.Etale A (AdjoinRoot (torusZEquation n c)) := by
  apply etale_of_unit_derivative _ (torusZ_monic_degree n c).1
  rw [torusZEquation,derivative_sub,additive_derivative,derivative_C,sub_zero,map_one]
  exact isUnit_one

end Suzuki.GrossPlane
