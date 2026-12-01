/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiGrossPlaneSymplecticSource
import Mathlib.FieldTheory.AlgebraicClosure

/-! The quotient coordinate is fixed by the Weyl involution. Its
(q+2h+1)-st power is the ratio of two homogeneous symplectic
pairings. The possible constant multiplier has square one because
the Weyl element is an involution, so is one in characteristic two. -/
noncomputable section
namespace Suzuki.GrossPlane
open IntermediateField
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
variable (n : ℕ)
local notation "k" => GeometricConstants
local notation "K" => FieldModel n
local notation "x" => R n
local notation "a" => auxiliaryA n
local notation "b" => auxiliaryB n
local notation "s" => lineDifference n
local notation "d" => (q n + 2*h n + 1)
local notation "t" => quotientCoordinate n
local notation "W" => weylPlaneMap n

private theorem iter_step_power (z : K) (j : ℕ) : (frobStep n)^[j] z = z^(q n^j) := by
  induction j with
  | zero => simp
  | succ j hj => rw [Function.iterate_succ_apply',hj,pow_succ,pow_mul]; rfl

theorem weyl_pair (j : ℕ) : W (twistedPair n j) = twistedPair n j / b^(q n^j+1) := by
  have hb := auxiliaryB_nonzero n
  simp only [twistedPair,iter_step_power,map_add,map_mul,map_pow,weylPlaneMap_R,weylPlaneMap_A,weylPlaneMap_B,
    div_pow,one_pow,pow_succ b]
  field_simp [hb]
  ring

private theorem difference_ne_zero : s ≠ 0 := by
  intro hz
  have hq := q_gt_one n
  have h := place_borelCoordinate n
  change place n (s ^ (q n-1)) = _ at h
  rw [hz,zero_pow (by omega),map_zero] at h
  exact WithZero.exp_ne_zero h.symm

theorem quotient_as_pair_ratio : t^d = (twistedPair n 3)^(q n^2+1) / (twistedPair n 2)^(q n^3+1) := by
  have hs := difference_ne_zero n
  rw [pair_two,pair_three]
  change (dicksonNumerator n (borelCoordinate n)^e n / (s^(q n-1))^(q n^2)) ^ d = _
  rw [div_pow,mul_pow,←pow_mul,←pow_mul,←pow_mul,←pow_mul,←pow_mul,
    Nat.mul_comm (e n) d,coxeter_product]
  apply (div_eq_div_iff (pow_ne_zero _ hs) (pow_ne_zero _ hs)).mpr
  rw [mul_assoc]
  have hq := q_gt_one n
  have he : d*(q n^3+1) = d*(q n^2+1) + (q n-1)*(q n^2*d) := by zify [show 1 ≤ q n by omega]; ring
  rw [he,pow_add]
  ring

theorem weyl_quotient_power : W (t^d) = t^d := by
  rw [quotient_as_pair_ratio,map_div₀,map_pow,map_pow,weyl_pair,weyl_pair,div_pow,div_pow,
    pow_right_comm b (q n^3+1) (q n^2+1)]
  exact div_div_div_cancel_right₀ (pow_ne_zero _ (pow_ne_zero _ (auxiliaryB_nonzero n))) _ _

private theorem weyl_square (z : K) : W (W z) = z := by
  have hh : (weylPlaneMap n).comp W = AlgHom.id k K := by
    apply coordinates_ext n
    · change W (W x) = x
      rw [weylPlaneMap_R,map_div₀,weylPlaneMap_A,weylPlaneMap_B]
      field_simp [auxiliaryB_nonzero]
    · change W (W (Z n)) = Z n
      rw [weylPlaneMap_Z,map_div₀,weylPlaneMap_Z,weylPlaneMap_B]
      field_simp [auxiliaryB_nonzero]
  exact DFunLike.congr_fun hh z

theorem weyl_quotient_fixed : W t = t := by
  have ht : t ≠ 0 := by
    intro h; have hv := place_quotientCoordinate n; rw [h,map_zero] at hv; exact WithZero.exp_ne_zero hv.symm
  let z := W t / t
  have hz : z^d = 1 := by
    rw [show z^d = W (t^d) / t^d by rw [map_pow]; exact div_pow ..,weyl_quotient_power,div_self (pow_ne_zero _ ht)]
  have hint : IsIntegral k z := (show IsIntegral k (z^d) by rw [hz]; exact isIntegral_one).of_pow (Nat.succ_pos _)
  have hmem : z ∈ algebraicClosure k K := mem_algebraicClosure_iff'.mpr hint
  have full : algebraicClosure k K = ⊥ := eq_bot_of_isAlgClosed_of_isAlgebraic _
  rw [full,IntermediateField.mem_bot] at hmem
  obtain ⟨c,hc⟩ := hmem
  have fix : W z = z := hc ▸ (weylPlaneMap n).commutes c
  have hmul : z*t = W t := div_mul_cancel₀ _ ht
  have heq : z*(z*t) = t := by
    rw [hmul,←fix,←map_mul,hmul,weyl_square]
  have hs : z^2 = 1 := mul_right_cancel₀ ht (by simpa only [pow_two,mul_assoc,one_mul] using heq)
  have hone : z = 1 := by simpa only [sq_eq_one_iff,CharTwo.neg_eq,or_self] using hs
  exact hmul.symm.trans (by rw [hone,one_mul])

end Suzuki.GrossPlane
