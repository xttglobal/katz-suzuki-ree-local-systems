/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.ProjectiveSlice

@[expose] public noncomputable section

/-! # Perpendicular-point counts at the two standard singular points -/

namespace Ree

open scoped BigOperators Classical

variable {F : Type*} [Field F] [Fintype F]

theorem reeQuadric_first_perp_sum :
    (∑ x : Fin 7 → F, if reeQuadric x = 0 ∧ x 6 = 0 then (1 : ℤ) else 0) =
      (Fintype.card F : ℤ)^5 := by
  rw [← _root_.Equiv.sum_comp (reeQuadricCoordinates F).symm]
  have hQ (p : ((F × F × F) × F × F) × F × F) :
      reeQuadric ((reeQuadricCoordinates F).symm p) =
        p.2.1*p.2.2+(p.1.2.1*p.1.2.2+(p.1.1.2.1*p.1.1.2.2+p.1.1.1^2)) := by
    simp [reeQuadricCoordinates,reeQuadric]
    ring
  have hx (p : ((F × F × F) × F × F) × F × F) :
      ((reeQuadricCoordinates F).symm p) 6 = p.2.2 := rfl
  simp_rw [hQ,hx]
  have hs (c a : F) : (∑ b : F, if a*b+c = 0 ∧ b = 0 then (1 : ℤ) else 0) =
      if c = 0 then 1 else 0 := by
    have he (b : F) : (a*b+c = 0 ∧ b = 0) ↔ (c = 0 ∧ b = 0) := by
      constructor <;> rintro ⟨hh,rfl⟩ <;> simpa using hh
    simp_rw [he]
    by_cases hc : c = 0 <;> simp [hc]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, hs, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp_rw [← Finset.mul_sum]
  have hh := finiteZeroCount_quinary (F := F)
  simp only [finiteZeroCount,Fintype.sum_prod_type] at hh
  rw [hh]
  ring

theorem reeQuadric_common_perp_sum :
    (∑ x : Fin 7 → F, if reeQuadric x = 0 ∧ x 0 = 0 ∧ x 6 = 0 then (1 : ℤ) else 0) =
      (Fintype.card F : ℤ)^4 := by
  rw [← _root_.Equiv.sum_comp (reeQuadricCoordinates F).symm]
  have hQ (p : ((F × F × F) × F × F) × F × F) :
      reeQuadric ((reeQuadricCoordinates F).symm p) =
        p.2.1*p.2.2+(p.1.2.1*p.1.2.2+(p.1.1.2.1*p.1.1.2.2+p.1.1.1^2)) := by
    simp [reeQuadricCoordinates,reeQuadric]
    ring
  have h0 (p : ((F × F × F) × F × F) × F × F) :
      ((reeQuadricCoordinates F).symm p) 0 = p.2.1 := rfl
  have h6 (p : ((F × F × F) × F × F) × F × F) :
      ((reeQuadricCoordinates F).symm p) 6 = p.2.2 := rfl
  simp_rw [hQ,h0,h6]
  have he (a b c : F) : (a*b+c = 0 ∧ a = 0 ∧ b = 0) ↔ (c = 0 ∧ a = 0 ∧ b = 0) := by
    constructor <;> rintro ⟨hh,rfl,rfl⟩ <;> simpa using hh
  simp only [Fintype.sum_prod_type]
  simp_rw [he]
  have hs (c : F) : (∑ a : F, ∑ b : F, if c = 0 ∧ a = 0 ∧ b = 0 then (1 : ℤ) else 0) =
      if c = 0 then 1 else 0 := by
    by_cases hc : c = 0
    · simp only [hc, true_and]
      have hi (a : F) : (∑ b : F, if a = 0 ∧ b = 0 then (1 : ℤ) else 0) =
          if a = 0 then 1 else 0 := by
        by_cases ha : a = 0 <;> simp [ha]
      simp only [hi]
      simp
    · simp [hc]
  simp_rw [hs]
  have hh := finiteZeroCount_quinary (F := F)
  simpa only [finiteZeroCount,Fintype.sum_prod_type] using hh

theorem reeQuadric_first_perp_vector_card (n : ℕ) :
    Nat.card {x : Fin 7 → ReeField n // reeQuadric x = 0 ∧ x 6 = 0} = q n^5 := by
  letI := Fintype.ofFinite (ReeField n)
  have hh := reeQuadric_first_perp_sum (F := ReeField n)
  simp only [Finset.sum_boole, ← Fintype.card_subtype] at hh
  rw [← Nat.card_eq_fintype_card (α := ReeField n), reeField_card] at hh
  rw [Nat.card_eq_fintype_card]
  exact_mod_cast hh

theorem reeQuadric_common_perp_vector_card (n : ℕ) :
    Nat.card {x : Fin 7 → ReeField n // reeQuadric x = 0 ∧ x 0 = 0 ∧ x 6 = 0} = q n^4 := by
  letI := Fintype.ofFinite (ReeField n)
  have hh := reeQuadric_common_perp_sum (F := ReeField n)
  simp only [Finset.sum_boole, ← Fintype.card_subtype] at hh
  rw [← Nat.card_eq_fintype_card (α := ReeField n), reeField_card] at hh
  rw [Nat.card_eq_fintype_card]
  exact_mod_cast hh

theorem reeQuadric_first_perp_projective_card (n : ℕ) :
    Nat.card {p : QuadricProjective (ReeField n) // p.1.rep 6 = 0} =
      q n*(q n+1)*(q n^2+1)+1 := by
  have hh := quadricSlice_projective_card_mul (ReeField n) (fun x => x 6 = 0)
    (fun a x => by simp [a.ne_zero]) (by simp)
  rw [reeField_card, reeQuadric_first_perp_vector_card] at hh
  have hq := q_gt_one n
  have hp : 1 ≤ q n^5 := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (q_pos n).ne')
  have hi : (Nat.card {p : QuadricProjective (ReeField n) // p.1.rep 6 = 0} : ℤ)*
      ((q n : ℤ)-1) = (q n : ℤ)^5-1 := by
    have hc := congrArg (fun a : ℕ => (a : ℤ)) hh
    simpa only [Nat.cast_sub hp, Nat.cast_sub (show 1 ≤ q n by omega),
      Nat.cast_mul, Nat.cast_pow, Nat.cast_one] using hc
  apply Nat.cast_injective (R := ℤ)
  push_cast
  apply mul_right_cancel₀ (show (q n : ℤ)-1 ≠ 0 by omega)
  rw [hi]
  ring

theorem reeQuadric_common_perp_projective_card (n : ℕ) :
    Nat.card {p : QuadricProjective (ReeField n) // p.1.rep 0 = 0 ∧ p.1.rep 6 = 0} =
      (q n+1)*(q n^2+1) := by
  have hh := quadricSlice_projective_card_mul (ReeField n) (fun x => x 0 = 0 ∧ x 6 = 0)
    (fun a x => by simp [a.ne_zero]) (by simp)
  rw [reeField_card, reeQuadric_common_perp_vector_card] at hh
  have hq := q_gt_one n
  have hp : 1 ≤ q n^4 := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (q_pos n).ne')
  have hi : (Nat.card {p : QuadricProjective (ReeField n) // p.1.rep 0 = 0 ∧ p.1.rep 6 = 0} : ℤ)*
      ((q n : ℤ)-1) = (q n : ℤ)^4-1 := by
    have hc := congrArg (fun a : ℕ => (a : ℤ)) hh
    simpa only [Nat.cast_sub hp, Nat.cast_sub (show 1 ≤ q n by omega),
      Nat.cast_mul, Nat.cast_pow, Nat.cast_one] using hc
  apply Nat.cast_injective (R := ℤ)
  push_cast
  apply mul_right_cancel₀ (show (q n : ℤ)-1 ≠ 0 by omega)
  rw [hi]
  ring

end Ree
