/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.CapPairNormalization

@[expose] public noncomputable section

/-! # Perpendicular counts at arbitrary cap points and pairs -/

namespace Ree

open scoped Classical

theorem reeMatrixLinear_perp_iff (n : ℕ) (g : ReeMatrixGroup n) (a : (ReeField n)ˣ)
    (v w : Fin 7 → ReeField n) (h : reeMatrixLinear n g v = (a : ReeField n) • w)
    (x : Fin 7 → ReeField n) :
    reeBilinear (ReeField n) (reeMatrixLinear n g x) w = 0 ↔ reeBilinear (ReeField n) x v = 0 := by
  have hh := reeMatrixLinear_pairing n g x v
  rw [h,map_smul,smul_eq_mul] at hh
  rw [← hh,mul_eq_zero]
  simp [a.ne_zero]

theorem reeCap_perp_vector_card (n : ℕ) (i : MatrixCosetIndex n) :
    Nat.card {x : Fin 7 → ReeField n // reeQuadric x = 0 ∧
      reeBilinear (ReeField n) x (reeCapVector n i) = 0} = q n^5 := by
  let e := (reeMatrixLinear n (matrixCosetRep n i)⁻¹).toEquiv.subtypeEquiv
    (p := fun x => reeQuadric x = 0 ∧ reeBilinear (ReeField n) x (reeCapVector n i) = 0)
    (q := fun x => reeQuadric x = 0 ∧ reeBilinear (ReeField n) x (reeCapVector n none) = 0)
    (fun x => by
      simp only [LinearEquiv.coe_toEquiv]
      rw [reeMatrixLinear_quadric,reeMatrixLinear_perp_iff n _ _ _ _ (reeMatrixLinear_coset_inv n i)])
  rw [Nat.card_congr e]
  simpa [reeBilinear_apply,reeCapVector] using reeQuadric_first_perp_vector_card n

theorem reeCap_pair_perp_vector_card (n : ℕ) (i j : MatrixCosetIndex n) (hij : i ≠ j) :
    Nat.card {x : Fin 7 → ReeField n // reeQuadric x = 0 ∧
      reeBilinear (ReeField n) x (reeCapVector n i) = 0 ∧
      reeBilinear (ReeField n) x (reeCapVector n j) = 0} = q n^4 := by
  obtain ⟨g,a,b,ha,hb⟩ := reeCap_pair_normalization n i j hij
  let e := (reeMatrixLinear n g).toEquiv.subtypeEquiv
    (p := fun x => reeQuadric x = 0 ∧ reeBilinear (ReeField n) x (reeCapVector n i) = 0 ∧
      reeBilinear (ReeField n) x (reeCapVector n j) = 0)
    (q := fun x => reeQuadric x = 0 ∧ reeBilinear (ReeField n) x (reeCapVector n none) = 0 ∧
      reeBilinear (ReeField n) x (reeCapVector n (some 1)) = 0)
    (fun x => by
      simp only [LinearEquiv.coe_toEquiv]
      rw [reeMatrixLinear_quadric,reeMatrixLinear_perp_iff n g a _ _ ha,
        reeMatrixLinear_perp_iff n g b _ _ hb])
  rw [Nat.card_congr e]
  simpa [reeBilinear_apply,reeCapVector,and_left_comm,and_comm,and_assoc] using reeQuadric_common_perp_vector_card n

theorem reeCap_perp_card_all (n : ℕ) (i : MatrixCosetIndex n) :
    Nat.card {p : QuadricProjective (ReeField n) // reeCapPerpendicular n p i} =
      q n*(q n+1)*(q n^2+1)+1 := by
  have hh := quadricSlice_projective_card_mul (ReeField n)
    (fun x => reeBilinear (ReeField n) x (reeCapVector n i) = 0)
    (fun a x => by simp [map_smul,LinearMap.smul_apply,a.ne_zero]) (by simp)
  rw [reeField_card,reeCap_perp_vector_card] at hh
  have hs := quadricSlice_projective_card_mul (ReeField n) (fun x => x 6 = 0)
    (fun a x => by simp [a.ne_zero]) (by simp)
  rw [reeField_card,reeQuadric_first_perp_vector_card] at hs
  rw [← reeQuadric_first_perp_projective_card n]
  apply mul_right_cancel₀ (show q n-1 ≠ 0 by have := q_gt_one n; omega)
  exact hh.trans hs.symm

theorem reeCap_pair_perp_card_all (n : ℕ) (i j : MatrixCosetIndex n) (hij : i ≠ j) :
    Nat.card {p : QuadricProjective (ReeField n) //
      reeCapPerpendicular n p i ∧ reeCapPerpendicular n p j} =
      (q n+1)*(q n^2+1) := by
  have hh := quadricSlice_projective_card_mul (ReeField n)
    (fun x => reeBilinear (ReeField n) x (reeCapVector n i) = 0 ∧
      reeBilinear (ReeField n) x (reeCapVector n j) = 0)
    (fun a x => by simp [map_smul,LinearMap.smul_apply,a.ne_zero]) (by simp)
  rw [reeField_card,reeCap_pair_perp_vector_card n i j hij] at hh
  have hs := quadricSlice_projective_card_mul (ReeField n) (fun x => x 0 = 0 ∧ x 6 = 0)
    (fun a x => by simp [a.ne_zero]) (by simp)
  rw [reeField_card,reeQuadric_common_perp_vector_card] at hs
  rw [← reeQuadric_common_perp_projective_card n]
  apply mul_right_cancel₀ (show q n-1 ≠ 0 by have := q_gt_one n; omega)
  exact hh.trans hs.symm

end Ree
