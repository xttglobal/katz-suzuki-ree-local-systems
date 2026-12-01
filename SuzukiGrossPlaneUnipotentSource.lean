/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiGrossPlaneProjectiveSource

/-! The matrix S(a,b) induces R ↦ R+a and Z ↦ Z+a^h R+b^h.
The parameter b in the matrix therefore enters the plane coordinate
through the finite-field automorphism b ↦ b^h. -/
noncomputable section
namespace Suzuki.GrossPlane
open WithZero Matrix
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
variable (n : ℕ)
local notation "k" => GeometricConstants
local notation "K" => FieldModel n
local notation "κ" => SuzukiField n
local notation "c" => finiteConstants n
local notation "x" => R n
local notation "y" => Z n
local notation "θ" => (2*h n)

theorem affine_transcendental (η : κˣ) (u : κ) : Transcendental k (c η * x + c u) := by
  letI := trivialOnConstants (place n)
  have hval : 1 < place n (c η * x + c u) := by
    rw [affine_pole,←exp_zero,exp_lt_exp]; exact_mod_cast (zero_lt_one.trans (q_gt_one n))
  apply Valuation.transcendental_of_ne_one k (v := place n) _ _ hval.ne'
  intro he; rw [he,map_zero] at hval; exact (not_lt_of_ge zero_le) hval

theorem const_q (u : κ) : (c u)^q n = c u := by rw [←map_pow,field_pow_q]

private theorem const_h_theta (u : κ) : ((c u)^h n)^θ = c u := by
  rw [←pow_mul,show h n * θ = q n from h_mul_suzukiTheta n,const_q]

private theorem translate_relation (u v : κ) :
    (y+(c u)^h n*x+(c v)^h n)^q n + (y+(c u)^h n*x+(c v)^h n) =
    (x+c u)^h n * ((x+c u)^q n+(x+c u)) := by
  simp only [add_pow_q,add_pow_h,mul_pow,pow_right_comm (c u) (h n) (q n),
    pow_right_comm (c v) (h n) (q n),const_q]
  linear_combination (norm := (ring_nf; simp [CharTwo.two_eq_zero])) relation n

private theorem translate_transcendental (u : κ) : Transcendental k (x+c u) := by
  simpa using affine_transcendental n 1 u

def unipotentPlaneMap (u v : κ) : K →ₐ[k] K := evaluate n (x+c u) (y+(c u)^h n*x+(c v)^h n)
  (translate_transcendental n u) (translate_relation n u v)

theorem unipotentPlaneMap_R (u v : κ) : unipotentPlaneMap n u v x = x+c u := evaluate_R ..
theorem unipotentPlaneMap_Z (u v : κ) : unipotentPlaneMap n u v y = y+(c u)^h n*x+(c v)^h n := evaluate_Z ..

theorem unipotentPlaneMap_A (u v : κ) : unipotentPlaneMap n u v (auxiliaryA n) =
    auxiliaryA n + (c u)^θ*x + ((c u)^(θ+1)+c v) := by
  change (unipotentPlaneMap n u v).toRingHom (towerAuxiliaryA n x y) = _
  rw [map_towerAuxiliaryA,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,unipotentPlaneMap_R,unipotentPlaneMap_Z,
    towerAuxiliaryA_translate n _ _ _ _ (const_q n u),towerShiftA,const_h_theta]
  rfl

theorem unipotentPlaneMap_B (u v : κ) : unipotentPlaneMap n u v (auxiliaryB n) =
    auxiliaryB n + c u * auxiliaryA n + c v*x + ((c u)^(θ+2)+c u*c v+(c v)^θ) := by
  change (unipotentPlaneMap n u v).toRingHom (towerAuxiliaryB n x y) = _
  rw [map_towerAuxiliaryB,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,unipotentPlaneMap_R,unipotentPlaneMap_Z,
    towerAuxiliaryB_translate n _ _ _ _ (const_q n u)]
  have hθ : ((c u)^θ)^θ = (c u)^2 := by
    rw [←pow_mul,show θ*θ = q n * 2 from suzukiTheta_mul_self n,pow_mul,const_q]
  simp only [towerShiftB,towerShiftA,const_h_theta,add_pow_twice_h,pow_succ (c u) θ,mul_pow,hθ]
  unfold auxiliaryA auxiliaryB
  ring

def unipotentLift (u v : κ) : ProjectiveLift n (suzukiUnipotent n u v) where
  hom := unipotentPlaneMap n u v
  scale := 1
  nz := one_ne_zero
  column := by
    funext i
    rw [one_smul,column_row]
    fin_cases i <;>
      simp [planeRow,planeColumn,suzukiUnipotent,suzukiUnipotentMatrix,suzukiTheta,
        unipotentPlaneMap_R,unipotentPlaneMap_A,unipotentPlaneMap_B] <;> ring

theorem unipotent_borel_fixed (u v : κ) : unipotentPlaneMap n u v (borelCoordinate n) = borelCoordinate n := by
  simp only [borelCoordinate,map_pow,map_add,unipotentPlaneMap_R,add_pow_q,const_q]
  congr 1
  ring_nf; simp [CharTwo.two_eq_zero]

end Suzuki.GrossPlane
