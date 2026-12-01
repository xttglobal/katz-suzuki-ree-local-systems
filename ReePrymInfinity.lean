/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReePrymAffineCurve
import Ree.ReeQuadraticCurveIntegral
import Ladic.CubicPrimeToDegreeAffineIntegral
import Mathlib.RingTheory.Valuation.IsTrivialOn

/-! At infinity the degree of the polynomial forces total ramification,
and the residue degree is one over any field of definition. -/
noncomputable section
namespace Ree.DefiningField
open Polynomial Ladic Finset
variable {K : Type} [Field K] [CharP K 3]

def prymPhase (n : ℕ) (t : K) : K[X] := katzPoly n + C t * X

theorem prymPhase_degree (n : ℕ) (t : K) : (prymPhase n t).natDegree = D n := by
  have katz : (katzPoly (k := K) n).natDegree = D n := by
    rw [katzPoly, natDegree_comp, phasePoly_natDegree, natDegree_X_pow, D_eq_e_mul_a, Nat.mul_comm]
  have big : 1 < D n := by
    rw [D_sub_one]
    have h := q_gt_one n
    exact Nat.succ_lt_succ (Nat.mul_pos (by omega) (by omega))
  apply (natDegree_add_eq_left_of_natDegree_lt ?_).trans katz
  rw [katz]
  exact ((natDegree_C_mul_le t X).trans natDegree_X_le).trans_lt big

theorem prymPhases_integral (n : ℕ) (t : K) :
    IsDomain (PrimeASAlgebra 3 (prymPhase n t)) ∧
      IsDomain (PrimeASAlgebra 3 ((prymPhase n t).comp (X^2))) := by
  have d := D_mod_three n
  constructor <;> apply cubicPrimeToDegree_affine_isDomain <;>
    simp only [natDegree_comp,natDegree_X_pow,prymPhase_degree, Nat.dvd_iff_mod_eq_zero] <;> omega

/-- At a place over infinity of ramification index e, the logarithmic
valuation of the abscissa is e. The equation forces 3 to divide e. -/
theorem onePole_ramification {F : Type*} [Field F] [Algebra K F] (f : K[X])
    (d : 0 < f.natDegree) (prime : ¬ 3 ∣ f.natDegree) (x y : F)
    (equation : y^3-y = aeval x f)
    (v : Valuation F (WithZero (Multiplicative ℤ))) [v.IsTrivialOn K]
    (e : ℕ) (pos : 0 < e) (pole : v x = WithZero.exp (e : ℤ)) : 3 ∣ e := by
  have vx : 1 < v x := by
    rw [pole, ← WithZero.exp_zero, WithZero.exp_lt_exp]
    exact_mod_cast pos
  have nonzero : f ≠ 0 := fun eq => by simp [eq] at d
  have valf := valuation_aeval_eq_valuation_X_pow_natDegree_of_one_lt_valuation_X x vx nonzero
  have vy : 1 < v y := by
    by_contra! h
    have bound := (v.map_sub (y^3) y).trans (max_le (by rw [map_pow]; exact pow_le_one₀ zero_le h) h)
    rw [equation, valf] at bound
    exact (one_lt_pow₀ vx d.ne').not_ge bound
  have vlt : v y < v (y^3) := by
    rw [map_pow]
    simpa only [pow_one] using (pow_lt_pow_right₀ vy (by decide : 1 < 3))
  have valy : v (y^3-y) = (v y)^3 := by
    rw [sub_eq_add_neg, v.map_add_eq_of_lt_left (by rwa [v.map_neg]), map_pow]
  rw [equation,valf,pole] at valy
  have logeq := congrArg WithZero.log valy
  simp only [WithZero.log_pow, WithZero.log_exp, nsmul_eq_mul, Nat.cast_ofNat] at logeq
  have divides : (3:ℤ) ∣ (f.natDegree : ℤ) * (e : ℤ) := ⟨_, logeq⟩
  have natDivides : 3 ∣ f.natDegree * e := by exact_mod_cast divides
  exact ((by decide : Nat.Prime 3).dvd_mul.mp natDivides).resolve_left prime

/-- The fundamental equality for a separable cubic cover leaves exactly
one place over infinity. Its ramification index is three and its residue
extension is trivial. -/
theorem onePole_unique_degreeOne {ι : Type*} [Fintype ι] (e d : ι → ℕ)
    (epos : ∀ i, 0 < e i) (dpos : ∀ i, 0 < d i)
    (ramified : ∀ i, 3 ∣ e i) (fundamental : ∑ i, e i * d i = 3) :
    ∃ i : ι, (∀ j : ι, j = i) ∧ e i = 3 ∧ d i = 1 := by
  classical
  have lower (i : ι) : 3 ≤ e i * d i :=
    (Nat.le_of_dvd (epos i) (ramified i)).trans (Nat.le_mul_of_pos_right _ (dpos i))
  have card : Fintype.card ι = 1 := by
    have h := sum_le_sum (s := (univ : Finset ι)) (fun i _ => lower i)
    simp only [sum_const, card_univ, nsmul_eq_mul, fundamental] at h
    change Fintype.card ι * 3 ≤ 3 at h
    by_contra hc
    have zero : Fintype.card ι = 0 := by omega
    haveI : IsEmpty ι := Fintype.card_eq_zero_iff.mp zero
    simp at fundamental
  obtain ⟨i, all⟩ := Fintype.card_eq_one_iff.mp card
  haveI : Subsingleton ι := ⟨fun a b => (all a).trans (all b).symm⟩
  have single : (univ : Finset ι) = {i} := by ext j; simp [all j]
  have mult : e i * d i = 3 := by simpa [single] using fundamental
  have lo := Nat.le_of_dvd (epos i) (ramified i)
  have hi := Nat.le_mul_of_pos_right (e i) (dpos i)
  rw [mult] at hi
  have ei : e i = 3 := by omega
  rw [ei] at mult
  exact ⟨i, all, ei, by omega⟩

end Ree.DefiningField
