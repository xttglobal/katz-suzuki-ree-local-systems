/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiGrossPlaneTorusCoordinatesSource
import SuzukiGrossPlaneSeriesSource

/-! A tame branch in the ordinary Kummer parameter λ, with t=λ^e.
A unit V solves B(V^e)=λ V^(q²). Lifting the two remaining monic
equations supplies the coordinates R and Z. -/
noncomputable section
namespace Suzuki.GrossPlane
open Polynomial
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
variable {k : Type} [Field k]
private theorem henselSeries (p : (PowerSeries k)[X]) (a : k)
    (hp : PowerSeries.constantCoeff (p.eval (PowerSeries.C a)) = 0)
    (hd : PowerSeries.constantCoeff (p.derivative.eval (PowerSeries.C a)) ≠ 0) :
    ∃ y : PowerSeries k, p.IsRoot y ∧ PowerSeries.constantCoeff y = a := by
  let I : Ideal (PowerSeries k) := Ideal.span {PowerSeries.X}
  have hpI : p.eval (PowerSeries.C a) ∈ I := Ideal.mem_span_singleton.mpr (PowerSeries.X_dvd_iff.mpr hp)
  have hunit : IsUnit (p.derivative.eval (PowerSeries.C a)) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hd)
  obtain ⟨y,hy,hyI⟩ := adic_hensel I p (PowerSeries.C a) hpI (hunit.map (Ideal.Quotient.mk I))
  exact ⟨y,hy,sub_eq_zero.mp (by simpa only [map_sub,PowerSeries.constantCoeff_C] using
    (PowerSeries.X_dvd_iff.mp (Ideal.mem_span_singleton.mp hyI)))⟩

variable (n : ℕ) [CharP k 2] [IsAlgClosed k]
local notation "P" => PowerSeries k

theorem tameUnitSeries : ∃ v : P, IsUnit v ∧
    dicksonNumerator n (v ^ e n) = PowerSeries.X * v ^ (q n ^ 2) := by
  let B := dicksonNumerator n (X : k[X])
  have hn : B.degree ≠ 0 := ne_of_gt (natDegree_pos_iff_degree_pos.mp (by
    change 0 < (dicksonNumerator n (X : k[X])).natDegree
    have hq := q_gt_one n
    have hθ : (1 + (X : k[X]) ^ q n + X ^ (q n + 2*h n)).natDegree ≤ q n + 2*h n := by
      apply (natDegree_add_le ..).trans
      simp only [max_le_iff,natDegree_X_pow]
      exact ⟨(natDegree_add_le ..).trans (by simp),le_rfl⟩
    unfold dicksonNumerator
    rw [natDegree_add_eq_right_of_natDegree_lt (hθ.trans_lt (by simp)),natDegree_X_pow]
    omega))
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_root B hn
  have hbn : b ≠ 0 := by
    intro h
    have hz := dickson_simple_root n hb
    rw [dickson_derivative,eval_pow,eval_X,h,zero_pow (by have := q_gt_one n; omega)] at hz
    exact hz rfl
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq b (e_pos n)
  have ha₀ : a ≠ 0 := by rintro rfl; rw [zero_pow (e_pos n).ne'] at ha; exact hbn ha.symm
  let D := (dicksonNumerator n (X : P[X])).comp (X ^ e n)
  let p := D - C PowerSeries.X * X ^ (q n ^ 2)
  have hroot : dicksonNumerator n b = 0 := by simpa [B,IsRoot,dicksonNumerator] using hb
  have hp : PowerSeries.constantCoeff (p.eval (PowerSeries.C a)) = 0 := by
    simpa [p,D,dicksonNumerator,ha] using hroot
  have he : (e n : P) = 1 := natCast_eq_one_of_odd_of_two_eq_zero (e_odd n) CharTwo.two_eq_zero
  have hq : (q n : P) = 0 := by simp [q,CharTwo.two_eq_zero]
  have hd₀ : (dicksonNumerator n (X : P[X])).derivative = X ^ (q n + 2*h n) := by
    have hz : ((q n + 2*h n : ℕ) : P) = 0 := by simp [hq,CharTwo.two_eq_zero]
    simp [dicksonNumerator,derivative_X_pow,hq,hz]
  have hd : PowerSeries.constantCoeff (p.derivative.eval (PowerSeries.C a)) ≠ 0 := by
    simp [p,D,derivative_comp,hd₀,derivative_X_pow,he,hq,ha,hbn,ha₀]
  obtain ⟨v,hv,hv₀⟩ := henselSeries p a hp hd
  refine ⟨v,PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [hv₀]; exact isUnit_iff_ne_zero.mpr ha₀),?_⟩
  exact sub_eq_zero.mp (by simpa [p,D,IsRoot,dicksonNumerator] using hv)

theorem liftTameR (u : P) (hu : IsUnit u) : ∃ r : P, (r ^ q n + r) ^ (q n - 1) = u := by
  let p := torusREquation n u
  let c := PowerSeries.constantCoeff u
  have hc : c ≠ 0 := isUnit_iff_ne_zero.mp (PowerSeries.isUnit_iff_constantCoeff.mp hu)
  have hq := q_gt_one n
  have hdeg : 0 < (torusREquation n c).natDegree := (torusR_monic_degree n c).2 ▸ Nat.mul_pos (by omega) (by omega)
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_root (torusREquation n c) (natDegree_pos_iff_degree_pos.mp hdeg).ne'
  have eqn : (a ^ q n + a) ^ (q n - 1) = c := sub_eq_zero.mp (by simpa [IsRoot,torusREquation,additivePolynomial] using ha)
  have hunit : a ^ q n + a ≠ 0 := by intro hz; rw [hz,zero_pow (by omega : q n - 1 ≠ 0)] at eqn; exact hc eqn.symm
  have hzero : (q n : P) = 0 := by simp [q,CharTwo.two_eq_zero]
  have hone : ((q n - 1 : ℕ) : P) = 1 := by rw [Nat.cast_sub (by omega),Nat.cast_one,hzero,zero_sub,CharTwo.neg_eq]
  obtain ⟨r,hr,_⟩ := henselSeries p a (by
    simpa [p,torusREquation,additivePolynomial] using sub_eq_zero.mpr eqn) (by
    simp [p,torusREquation,additivePolynomial,derivative_pow,hzero,hone,hunit])
  exact ⟨r,sub_eq_zero.mp (by simpa [p,IsRoot,torusREquation,additivePolynomial] using hr)⟩

theorem liftTameZ (c : P) : ∃ z : P, z ^ q n + z = c := by
  let p := torusZEquation n c
  let d := PowerSeries.constantCoeff c
  have hdeg : 0 < (torusZEquation n d).natDegree := (torusZ_monic_degree n d).2 ▸ Nat.zero_lt_one.trans (q_gt_one n)
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_root (torusZEquation n d) (natDegree_pos_iff_degree_pos.mp hdeg).ne'
  have hq : (q n : P) = 0 := by simp [q,CharTwo.two_eq_zero]
  obtain ⟨z,hz,_⟩ := henselSeries p a (by
    simpa [p,d,IsRoot,torusZEquation,additivePolynomial] using ha) (by
    simp [p,torusZEquation,additivePolynomial,derivative_X_pow,hq])
  exact ⟨z,sub_eq_zero.mp (by simpa [p,IsRoot,torusZEquation,additivePolynomial] using hz)⟩

end Suzuki.GrossPlane
