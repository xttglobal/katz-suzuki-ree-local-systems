/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiGrossPlaneWeylSource

/-! Restrict the symplectic Frobenius pairings in the standard Suzuki
ovoid representation. If s = R^q+R and d=q+2h+1, the pairings at
q² and q³ are s^d and s^d B(s^(q−1)). -/
noncomputable section
namespace Suzuki.GrossPlane
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
variable (n : ℕ)
local notation "K" => FieldModel n
local notation "x" => R n
local notation "y" => Z n
local notation "a" => auxiliaryA n
local notation "b" => auxiliaryB n
local notation "θ" => (2*h n)
local notation "d" => (q n+θ+1)

def frobStep (z : K) : K := z ^ q n

def lineDifference : K := x ^ q n + x
local notation "s" => lineDifference n

private theorem q_add (z u : K) : frobStep n (z+u) = frobStep n z + frobStep n u := add_pow_q n _ _
private theorem q_mul (z u : K) : frobStep n (z*u) = frobStep n z * frobStep n u := mul_pow .. 
private theorem q_pow (z : K) (j : ℕ) : frobStep n (z^j) = (frobStep n z)^j := pow_right_comm .. 

theorem step_R : frobStep n x = x + s := by
  change x ^ q n = x + (x ^ q n + x)
  ring_nf; simp [CharTwo.two_eq_zero]
theorem step_Z : frobStep n y = y + x ^ h n * s := by
  change y ^ q n = y + x ^ h n * (x ^ q n + x)
  linear_combination (norm := (ring_nf; simp [CharTwo.two_eq_zero])) relation n
theorem step_A : frobStep n a = a + x ^ θ * s := by
  have h := towerAuxiliaryA_equation n x y s rfl (relation n)
  change a ^ q n + a = _ at h
  change a ^ q n = _
  linear_combination (norm := (ring_nf; simp [CharTwo.two_eq_zero])) h
theorem step_B : frobStep n b = b + y ^ θ * s := by
  have h := towerAuxiliaryB_equation n x y s rfl (relation n)
  change b ^ q n + b = _ at h
  change b ^ q n = _
  linear_combination (norm := (ring_nf; simp [CharTwo.two_eq_zero])) h

def twistedPair (j : ℕ) : K :=
  (frobStep n)^[j] b + b + x * (frobStep n)^[j] a + a * (frobStep n)^[j] x

private def pairTerm (j : ℕ) : K :=
  ((frobStep n)^[j] y) ^ θ + x * ((frobStep n)^[j] x) ^ θ + a

private theorem iter_add (j : ℕ) (z u : K) : (frobStep n)^[j] (z+u) =
    (frobStep n)^[j] z + (frobStep n)^[j] u := by
  induction j with
  | zero => rfl
  | succ j hj => simp only [Function.iterate_succ_apply',hj,q_add]
private theorem iter_mul (j : ℕ) (z u : K) : (frobStep n)^[j] (z*u) =
    (frobStep n)^[j] z * (frobStep n)^[j] u := by
  induction j with
  | zero => rfl
  | succ j hj => simp only [Function.iterate_succ_apply',hj,q_mul]
private theorem iter_pow (j : ℕ) (z : K) (i : ℕ) : (frobStep n)^[j] (z^i) =
    ((frobStep n)^[j] z)^i := by
  induction j with
  | zero => rfl
  | succ j hj => simp only [Function.iterate_succ_apply',hj,q_pow]

private theorem pair_succ (j : ℕ) : twistedPair n (j+1) =
    twistedPair n j + ((frobStep n)^[j] s) * pairTerm n j := by
  simp only [twistedPair,pairTerm,Function.iterate_succ_apply,step_B,step_A,step_R,iter_add,iter_mul,iter_pow]
  ring

private theorem term_zero : pairTerm n 0 = 0 := by
  change y^θ + x*x^θ + (x^(θ+1)+y^θ) = 0
  rw [pow_succ]; ring_nf; simp [CharTwo.two_eq_zero]

private theorem term_succ (j : ℕ) : pairTerm n (j+1) = pairTerm n j +
    (((frobStep n)^[j+1] x) + x) * ((frobStep n)^[j] s)^θ := by
  have ht (z : K) : (z ^ h n) ^ θ = frobStep n z := by
    rw [←pow_mul,show h n * (2*h n) = q n from h_mul_suzukiTheta n]; rfl
  unfold pairTerm
  simp only [Function.iterate_succ_apply,step_R,step_Z,iter_add,iter_mul,iter_pow,
    add_pow_twice_h,mul_pow,ht]
  rw [←Function.iterate_succ_apply' (frobStep n) j,Function.iterate_succ_apply,step_R,iter_add]
  ring

private theorem term_one : pairTerm n 1 = s^(θ+1) := by
  rw [term_succ,term_zero,zero_add]
  change (frobStep n x + x)*s^θ = _
  rw [show frobStep n x + x = s from rfl,pow_succ,mul_comm]

private theorem term_two : pairTerm n 2 = s^(θ+1) + (s+s^(q n))*(s^(q n))^θ := by
  rw [term_succ,term_one]
  change _ + (frobStep n (frobStep n x)+x)*(s^(q n))^θ = _
  conv_lhs => rw [step_R,q_add,step_R]
  change _ + (x+s+s^q n+x)*_ = _
  ring_nf; simp [CharTwo.two_eq_zero]

private theorem pair_zero : twistedPair n 0 = 0 := by
  change b+b+x*a+a*x=0
  ring_nf; simp [CharTwo.two_eq_zero]

theorem pair_two : twistedPair n 2 = s^d := by
  rw [pair_succ,pair_succ,pair_zero,term_zero,term_one,mul_zero,add_zero,zero_add]
  change s^q n * s^(θ+1) = _
  rw [←pow_add,Nat.add_assoc]

theorem pair_three : twistedPair n 3 = s^d * dicksonNumerator n (borelCoordinate n) := by
  have hq := q_gt_one n
  have hex₁ : q n ^ 2 + (θ+1) = d + (q n - 1)*q n := by zify [show 1 ≤ q n by omega]; ring
  have hex₂ : q n ^ 2 + 1 + q n*2*h n = d + (q n-1)*(q n+θ) := by zify [show 1 ≤ q n by omega]; ring
  have hex₃ : q n ^ 2 + q n + q n*2*h n = d + (q n-1)*(q n+θ+1) := by zify [show 1 ≤ q n by omega]; ring
  rw [pair_succ,pair_two,term_two]
  change s^d + (s^(q n))^(q n) * (s^(θ+1)+(s+s^q n)*(s^q n)^θ) =
    s^d * dicksonNumerator n (s^(q n-1))
  rw [dicksonNumerator]
  simp only [←pow_mul,mul_add,add_mul,mul_one,←mul_assoc]
  conv_lhs => rw [←pow_two (q n),←pow_add,←pow_succ,←pow_add,←pow_add,←pow_add,hex₁,hex₂,hex₃]
  simp only [←pow_add]
  ring

end Suzuki.GrossPlane
