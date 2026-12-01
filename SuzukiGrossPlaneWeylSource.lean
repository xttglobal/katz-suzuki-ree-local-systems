/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiGrossPlaneMatrixPoleSource
import Suzuki.SecondAuxiliaryAction

/-! The Weyl involution acts on the plane function field by
(R,Z) ↦ (A/B,Z/B) and reverses (1,R,A,B) projectively. -/
noncomputable section
namespace Suzuki.GrossPlane
open WithZero
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
variable (n : ℕ) {E : Type} [Field E] [CharP E 2]
omit [CharP E 2] in
private theorem theta_h (x : E) : (x ^ (2*h n)) ^ h n = x ^ q n := by
  rw [←pow_mul,q_eq]; congr 1; ring

theorem planeRelation_iff_aux (x z : E) :
    z ^ q n + z = x ^ h n * (x ^ q n + x) ↔
      z = x ^ (h n + 1) + (towerAuxiliaryA n x z) ^ h n := by
  have he : towerAuxiliaryA n x z ^ h n = x ^ q n * x ^ h n + z ^ q n := by
    unfold towerAuxiliaryA
    rw [pow_succ,add_pow_h,mul_pow,theta_h,theta_h]
  rw [he,pow_succ]
  constructor <;> intro hz <;> linear_combination (norm := (ring_nf; simp [CharTwo.two_eq_zero])) hz

local notation "k" => GeometricConstants
local notation "K" => FieldModel n
local notation "x" => R n
local notation "y" => Z n
local notation "a" => auxiliaryA n
local notation "b" => auxiliaryB n
local notation "θ" => (2*h n)

theorem recover_Z : y = x ^ (h n + 1) + a ^ h n := (planeRelation_iff_aux n _ _).mp (relation n)

theorem auxiliaryB_quadratic : b = y ^ 2 + x * a := by
  have ha : a ^ θ = (a ^ h n) ^ 2 := by rw [←pow_mul,Nat.mul_comm (h n) 2]
  have hy := recover_Z n
  have hA : a = x ^ (θ + 1) + y ^ θ := rfl
  have hB : b = x * y ^ θ + a ^ θ := rfl
  have hsq := congrArg (· ^ 2) hy
  rw [CharTwo.add_sq,←ha] at hsq
  rw [hB,hA] at *
  linear_combination (norm := (ring_nf; simp [CharTwo.two_eq_zero])) hsq

private theorem weyl_A_num : a ^ (θ + 1) + y ^ θ * b = x * b ^ θ := by
  have hB : b = x * y ^ θ + a ^ θ := rfl
  have hA : a = x ^ (θ + 1) + y ^ θ := rfl
  conv_rhs => rw [auxiliaryB_quadratic,add_pow_twice_h,mul_pow,pow_right_comm y 2 θ]
  rw [hB,pow_succ]
  linear_combination (norm := (ring_nf; simp [CharTwo.two_eq_zero])) a ^ θ * hA

private theorem weyl_B_num : a * y ^ θ + x ^ θ * b = b ^ θ := by
  have hB : b = x * y ^ θ + a ^ θ := rfl
  have hA : a = x ^ (θ + 1) + y ^ θ := rfl
  conv_rhs => rw [auxiliaryB_quadratic,add_pow_twice_h,mul_pow,pow_right_comm y 2 θ]
  rw [hB]
  linear_combination (norm := (ring_nf; simp [CharTwo.two_eq_zero])) y ^ θ * hA

private theorem weyl_Z_num : y * b ^ h n = a ^ (h n + 1) + x ^ h n * b := by
  have hy := recover_Z n
  have ha : a ^ h n = y + x ^ (h n + 1) := by rw [hy,add_comm (x ^ (h n + 1)),CharTwo.add_cancel_right]
  conv_lhs => rw [auxiliaryB_quadratic,add_pow_h,mul_pow,←pow_mul,ha]
  rw [auxiliaryB_quadratic,pow_succ a,ha]
  have hA : a = x ^ (θ + 1) + y ^ θ := rfl
  linear_combination (norm := (ring_nf; simp [CharTwo.two_eq_zero])) -y * hA

theorem auxiliaryB_nonzero : b ≠ 0 := by
  intro hn; have hval := place_B n; rw [hn,map_zero] at hval; exact exp_ne_zero hval.symm

theorem weyl_A : towerAuxiliaryA n (a/b) (y/b) = x/b := by
  have hb := auxiliaryB_nonzero n
  unfold towerAuxiliaryA
  rw [div_pow,div_pow]
  field_simp [pow_succ,hb]
  linear_combination (norm := ring) (b*b^θ) * weyl_A_num n

theorem weyl_B : towerAuxiliaryB n (a/b) (y/b) = 1/b := by
  have hb := auxiliaryB_nonzero n
  rw [towerAuxiliaryB,weyl_A,div_pow,div_pow]
  field_simp [hb]
  linear_combination (norm := ring) weyl_B_num n

theorem weyl_relation : (y/b) ^ q n + y/b = (a/b) ^ h n * ((a/b) ^ q n + a/b) := by
  apply (planeRelation_iff_aux n _ _).mpr
  rw [weyl_A,div_pow,div_pow]
  have hb := auxiliaryB_nonzero n
  field_simp [pow_succ,hb]
  linear_combination (norm := ring) (b*b^(h n)) * weyl_Z_num n

theorem weyl_transcendental : Transcendental k (a/b) := by
  letI := trivialOnConstants (place n)
  have hval : place n (a/b) = exp (-1 : ℤ) := by
    rw [map_div₀,place_A,place_B,←exp_sub]
    congr 1; push_cast; ring
  apply Valuation.transcendental_of_ne_one k (v := place n) _ _ (by rw [hval,←exp_zero]; exact exp_injective.ne (by decide))
  intro hz; rw [hz,map_zero] at hval; exact exp_ne_zero hval.symm

def weylPlaneMap : K →ₐ[k] K := evaluate n (a/b) (y/b) (weyl_transcendental n) (weyl_relation n)
theorem weylPlaneMap_R : weylPlaneMap n x = a/b := evaluate_R ..
theorem weylPlaneMap_Z : weylPlaneMap n y = y/b := evaluate_Z ..
theorem weylPlaneMap_A : weylPlaneMap n a = x/b := by
  change (weylPlaneMap n).toRingHom (towerAuxiliaryA n x y) = _
  rw [map_towerAuxiliaryA,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,weylPlaneMap_R,weylPlaneMap_Z]; exact weyl_A n
theorem weylPlaneMap_B : weylPlaneMap n b = 1/b := by
  change (weylPlaneMap n).toRingHom (towerAuxiliaryB n x y) = _
  rw [map_towerAuxiliaryB,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,weylPlaneMap_R,weylPlaneMap_Z]; exact weyl_B n

end Suzuki.GrossPlane
