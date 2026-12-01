/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.NormAnisotropy

@[expose] public noncomputable section

namespace Ree

theorem reeNormU_scale (n : ℕ) (t a b c : ReeField n) :
    reeNormU n (t*a) (t*reeTitsTheta n t*b) (t^2*reeTitsTheta n t*c) =
      t^3*reeTitsTheta n t*reeNormU n a b c := by
  simp only [reeNormU, map_mul, reeTitsTheta_twice]
  ring

theorem reeNormV_scale (n : ℕ) (t a b c : ReeField n) :
    reeNormV n (t*a) (t*reeTitsTheta n t*b) (t^2*reeTitsTheta n t*c) =
      t^3*(reeTitsTheta n t)^2*reeNormV n a b c := by
  simp only [reeNormV, map_mul, map_pow, reeTitsTheta_twice]
  ring

private theorem omega_rescale (n : ℕ) (a b c : ReeField n)
    (hw : reeNorm n a b c ≠ 0) :
    let w := reeNorm n a b c
    w * (-reeNormV n a b c / w) = -reeNormV n a b c ∧
    w * reeTitsTheta n w * (-reeNormU n a b c / w) =
      -reeNormU n a b c * reeTitsTheta n w ∧
    w^2 * reeTitsTheta n w * (-c / w) = -c * reeTitsTheta n w * w := by
  dsimp only
  constructor
  · field_simp
  constructor <;> field_simp

theorem reeNorm_inversion (n : ℕ) (a b c : ReeField n)
    (hw : reeNorm n a b c ≠ 0) :
    reeNorm n (-reeNormV n a b c / reeNorm n a b c)
      (-reeNormU n a b c / reeNorm n a b c) (-c / reeNorm n a b c) =
        1 / reeNorm n a b c := by
  obtain ⟨ha, hb, hc⟩ := omega_rescale n a b c hw
  have hs := reeNorm_scale n (reeNorm n a b c)
    (-reeNormV n a b c / reeNorm n a b c)
    (-reeNormU n a b c / reeNorm n a b c) (-c / reeNorm n a b c)
  rw [ha, hb, hc, reeNorm_omega] at hs
  have hW : reeTitsTheta n (reeNorm n a b c) ≠ 0 := (map_ne_zero _).mpr hw
  apply (eq_div_iff hw).mpr
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 3 hw) (pow_ne_zero 2 hW))
  calc
    _ = (reeNorm n a b c)^4 * (reeTitsTheta n (reeNorm n a b c))^2 *
        reeNorm n (-reeNormV n a b c / reeNorm n a b c)
          (-reeNormU n a b c / reeNorm n a b c) (-c / reeNorm n a b c) := by ring
    _ = _ := by rw [← hs]; ring

theorem reeNormU_inversion (n : ℕ) (a b c : ReeField n)
    (hw : reeNorm n a b c ≠ 0) :
    reeNormU n (-reeNormV n a b c / reeNorm n a b c)
      (-reeNormU n a b c / reeNorm n a b c) (-c / reeNorm n a b c) =
        -b / reeNorm n a b c := by
  obtain ⟨ha, hb, hc⟩ := omega_rescale n a b c hw
  have hs := reeNormU_scale n (reeNorm n a b c)
    (-reeNormV n a b c / reeNorm n a b c)
    (-reeNormU n a b c / reeNorm n a b c) (-c / reeNorm n a b c)
  rw [ha, hb, hc, reeNormU_omega] at hs
  have hW : reeTitsTheta n (reeNorm n a b c) ≠ 0 := (map_ne_zero _).mpr hw
  apply (eq_div_iff hw).mpr
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 hw) hW)
  calc
    _ = (reeNorm n a b c)^3 * reeTitsTheta n (reeNorm n a b c) *
        reeNormU n (-reeNormV n a b c / reeNorm n a b c)
          (-reeNormU n a b c / reeNorm n a b c) (-c / reeNorm n a b c) := by ring
    _ = _ := by rw [← hs]; ring

theorem reeNormV_inversion (n : ℕ) (a b c : ReeField n)
    (hw : reeNorm n a b c ≠ 0) :
    reeNormV n (-reeNormV n a b c / reeNorm n a b c)
      (-reeNormU n a b c / reeNorm n a b c) (-c / reeNorm n a b c) =
        -a / reeNorm n a b c := by
  obtain ⟨ha, hb, hc⟩ := omega_rescale n a b c hw
  have hs := reeNormV_scale n (reeNorm n a b c)
    (-reeNormV n a b c / reeNorm n a b c)
    (-reeNormU n a b c / reeNorm n a b c) (-c / reeNorm n a b c)
  rw [ha, hb, hc, reeNormV_omega] at hs
  have hW : reeTitsTheta n (reeNorm n a b c) ≠ 0 := (map_ne_zero _).mpr hw
  apply (eq_div_iff hw).mpr
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 hw) (pow_ne_zero 2 hW))
  calc
    _ = (reeNorm n a b c)^3 * (reeTitsTheta n (reeNorm n a b c))^2 *
        reeNormV n (-reeNormV n a b c / reeNorm n a b c)
          (-reeNormU n a b c / reeNorm n a b c) (-c / reeNorm n a b c) := by ring
    _ = _ := by rw [← hs]; ring

end Ree
