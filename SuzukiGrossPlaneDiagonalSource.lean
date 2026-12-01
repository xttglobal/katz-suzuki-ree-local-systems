/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiGrossPlaneUnipotentSource

/-! The diagonal matrix M(t) induces the dilation by η=t⁻¹ on R,
by η^(h+1) on Z, and by weights 2h+1 and 2h+2 on A and B. -/
noncomputable section
namespace Suzuki.GrossPlane
open Matrix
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

private theorem scaled_relation (d : κˣ) :
    ((c (d:κ))^(h n+1)*y)^q n + (c (d:κ))^(h n+1)*y =
    (c (d:κ)*x)^h n * ((c (d:κ)*x)^q n+c (d:κ)*x) := by
  simp only [mul_pow,pow_right_comm (c (d:κ)) (h n+1) (q n),const_q]
  linear_combination (norm := ring) (c (d:κ))^(h n+1) * relation n

private theorem scaled_transcendental (d : κˣ) : Transcendental k (c (d:κ)*x) := by
  simpa using affine_transcendental n d 0

def diagonalPlaneMap (d : κˣ) : K →ₐ[k] K := evaluate n (c (d:κ)*x) ((c (d:κ))^(h n+1)*y)
  (scaled_transcendental n d) (scaled_relation n d)

theorem diagonalPlaneMap_R (d : κˣ) : diagonalPlaneMap n d x = c (d:κ)*x := evaluate_R ..
theorem diagonalPlaneMap_Z (d : κˣ) : diagonalPlaneMap n d y = (c (d:κ))^(h n+1)*y := evaluate_Z ..

theorem diagonalPlaneMap_A (d : κˣ) : diagonalPlaneMap n d (auxiliaryA n) = (c (d:κ))^(θ+1)*auxiliaryA n := by
  have hi : ((c (d:κ))^(h n+1))^θ = (c (d:κ))^(θ+1) := by
    rw [←pow_mul,show (h n+1)*θ = q n + θ by rw [q_eq]; ring,pow_add,const_q,pow_succ,mul_comm]
  simp only [auxiliaryA,towerAuxiliaryA,map_add,map_pow,diagonalPlaneMap_R,diagonalPlaneMap_Z,mul_pow,hi,mul_add]

theorem diagonalPlaneMap_B (d : κˣ) : diagonalPlaneMap n d (auxiliaryB n) = (c (d:κ))^(θ+2)*auxiliaryB n := by
  rw [auxiliaryB_quadratic,map_add,map_pow,map_mul,diagonalPlaneMap_A,diagonalPlaneMap_R,diagonalPlaneMap_Z]
  ring

def diagonalLift (t : κˣ) : ProjectiveLift n (suzukiTorus n t) where
  hom := diagonalPlaneMap n t⁻¹
  scale := (c (t:κ)) ^ (h n+1)
  nz := pow_ne_zero _ ((map_ne_zero _).mpr t.ne_zero)
  column := by
    have ht : c (t:κ) ≠ 0 := (map_ne_zero _).mpr t.ne_zero
    funext i
    rw [column_row]
    fin_cases i <;> simp [planeRow,planeColumn,suzukiTorus,suzukiTorusMatrix,Matrix.diagonal,
      diagonalPlaneMap_R,diagonalPlaneMap_A,diagonalPlaneMap_B,Pi.smul_apply,smul_eq_mul,
      Units.val_inv_eq_inv_val] <;> field_simp [ht,pow_add,pow_mul] <;> ring

theorem diagonal_borel_fixed (d : κˣ) : diagonalPlaneMap n d (borelCoordinate n) = borelCoordinate n := by
  have he := fixed_pow_q_sub_one n (c (d:κ)) ((map_ne_zero _).mpr d.ne_zero) (const_q n _)
  simp only [borelCoordinate,map_pow,map_add,diagonalPlaneMap_R,mul_pow,const_q,←mul_add,mul_pow,he,one_mul]

end Suzuki.GrossPlane
