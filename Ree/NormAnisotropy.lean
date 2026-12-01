/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.NormIdentities
public import Ree.KLMWildEmbedding

@[expose] public noncomputable section

/-! # Anisotropy of the Ree norm

The algebraic argument follows De Medts–Weiss, section 6.
-/

namespace Ree

theorem reeNormV_eq_zero_of_norm_eq_zero (n : ℕ) (a b c : ReeField n)
    (hw : reeNorm n a b c = 0) : reeNormV n a b c = 0 := by
  have hh := reeNorm_omega n a b c
  rw [hw] at hh
  simp only [map_zero, mul_zero] at hh
  simpa [reeNorm] using hh

private theorem norm_zero_first (n : ℕ) (b c : ReeField n)
    (hn : reeNorm n 0 b c = 0) : b = 0 ∧ c = 0 := by
  have hv := reeNormV_eq_zero_of_norm_eq_zero n 0 b c hn
  simp [reeNormV] at hv
  have hv' := congrArg (reeTitsTheta n) hv
  simp only [map_add, map_neg, map_mul, reeTitsTheta_twice, map_zero] at hv'
  simp only [reeNorm, zero_mul, mul_zero,
    map_zero, neg_zero, zero_add, sub_zero] at hn
  have h3 : (3 : ReeField n) = 0 := by
    exact_mod_cast (CharP.cast_eq_zero_iff (ReeField n) 3 3).mpr dvd_rfl
  have hc : c^3 = 0 := by
    linear_combination -c*hn + hv' + reeTitsTheta n b * hv + h3*c^3
  have hc0 : c = 0 := by simpa using hc
  subst c
  simpa using hn

private theorem norm_one_ne_zero (n : ℕ) (b c : ReeField n) : reeNorm n 1 b c ≠ 0 := by
  intro hn
  have hv := reeNormV_eq_zero_of_norm_eq_zero n 1 b c hn
  have hni : reeNorm n (-1) (-b+reeTitsTheta n 1) (-c) = 0 := by
    simpa using (reeNorm_inverse n 1 b c).trans hn
  have hv' := reeNormV_eq_zero_of_norm_eq_zero n (-1) (-b+reeTitsTheta n 1) (-c) hni
  simp [reeNorm] at hn
  simp [reeNormV] at hv
  simp [reeNormV, map_neg, map_add] at hv'
  have h3 : (3 : ReeField n) = 0 := by
    exact_mod_cast (CharP.cast_eq_zero_iff (ReeField n) 3 3).mpr dvd_rfl
  have he : reeTitsTheta n b+b-1+b*c+c = 0 := by
    linear_combination -hv-hv'+h3*(reeTitsTheta n b+b*c+b-1)
  have hc : c*(c-b^2+b) = 0 := by
    linear_combination hn-hv-b*he+h3*(b*c+b^2)
  have hc0 : c ≠ 0 := by
    intro hz
    subst c
    simp only [map_zero] at hv
    have hb : b*(b-1) = 0 := by linear_combination hv-he
    rcases mul_eq_zero.mp hb with hb | hb
    · simp [hb] at he
    · have hb1 : b = 1 := sub_eq_zero.mp hb
      simp [hb1] at he
  have hce : c = b^2-b := by
    have h := (mul_eq_zero.mp hc).resolve_left hc0
    linear_combination h
  have hct : reeTitsTheta n c = (reeTitsTheta n b)^2-reeTitsTheta n b := by
    rw [hce, map_sub, map_pow]
  have hct0 : reeTitsTheta n c = 0 := by
    rw [hce] at hv he
    simp only [map_sub, map_pow] at hv
    rw [hct]
    linear_combination he-hv
  exact hc0 ((reeTitsTheta n).injective (by simpa using hct0))

/-- The norm vanishes only at the zero triple. -/
theorem reeNorm_eq_zero_iff (n : ℕ) (a b c : ReeField n) :
    reeNorm n a b c = 0 ↔ a = 0 ∧ b = 0 ∧ c = 0 := by
  constructor
  · intro hn
    by_cases ha : a = 0
    · subst a
      exact ⟨rfl, norm_zero_first n b c hn⟩
    · have hh := reeNorm_scale n a⁻¹ a b c
      rw [hn, mul_zero, inv_mul_cancel₀ ha] at hh
      exact False.elim (norm_one_ne_zero n _ _ hh)
  · rintro ⟨rfl,rfl,rfl⟩
    simp [reeNorm]

theorem klm_corner_eq_zero_iff (n : ℕ) (t u v : ReeField n) :
    klmMatrix n t u v 0 6 = 0 ↔ t = 0 ∧ u = 0 ∧ v = 0 := by
  have hh := reeNorm_klm_corner n t u v
  constructor
  · intro h0
    rw [h0, map_zero, neg_zero] at hh
    obtain ⟨ht,hu,hv⟩ := (reeNorm_eq_zero_iff n _ _ _).mp hh
    simpa [ht] using And.intro ht (And.intro hu hv)
  · rintro ⟨rfl,rfl,rfl⟩
    simp [klmMatrix]

/-- The wild-group matrix has zero corner exactly at the identity. -/
theorem klmWild_corner_eq_zero_iff (n : ℕ) (p : ThreeGroup n (ReeField n)) :
    klmWildMatrixHom n p 0 6 = 0 ↔ p = 1 := by
  change klmMatrix n (klmCoordinates n p).1 (klmCoordinates n p).2.1
    (klmCoordinates n p).2.2 0 6 = 0 ↔ p = 1
  rw [klm_corner_eq_zero_iff]
  constructor
  · rintro ⟨ht,hu,hv⟩
    apply (klmCoordinates n).injective
    have hone : klmCoordinates n 1 = (0,0,0) := by simp [klmCoordinates]
    rw [hone]
    exact Prod.ext ht (Prod.ext hu hv)
  · rintro rfl
    simp [klmCoordinates]

end Ree
