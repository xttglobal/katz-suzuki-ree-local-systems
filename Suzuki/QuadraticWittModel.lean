/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.WittPhase
import Suzuki.FirstGalois

/-! The retained quadratic residue phase is nontrivial in the polynomial
AS-Witt quotient. Its first coordinate already prevents a polynomial
Artin–Schreier coboundary.
-/

namespace Suzuki

open Polynomial

variable {K : Type*} [Field K] [CharP K 2]

omit [CharP K 2] in
theorem polynomial_linear_not_AS (a : K) (ha : a ≠ 0) :
    ¬ ∃ p : K[X], p ^ 2 + p = C a * X := by
  rintro ⟨p, hp⟩
  by_cases hd : p.natDegree = 0
  · have hle : (p ^ 2 + p).natDegree ≤ 0 :=
      (natDegree_add_le (p ^ 2) p).trans (by rw [natDegree_pow, hd]; norm_num)
    rw [hp, natDegree_C_mul ha, natDegree_X] at hle
    omega
  · have hlt : p.natDegree < (p ^ 2).natDegree := by rw [natDegree_pow]; omega
    have he := natDegree_add_eq_left_of_natDegree_lt hlt
    rw [hp, natDegree_C_mul ha, natDegree_X, natDegree_pow] at he
    omega

theorem quadratic_model_class_ne_zero (n : ℕ) (a : K) (ha : a ≠ 0) :
    W₂.classMap (k := K[X]) (Q n (C a * X)) ≠ 0 := by
  intro hh
  obtain ⟨w, hw⟩ := (QuotientAddGroup.eq_zero_iff (N := (W₂.artinSchreier (k := K[X])).range) _).mp hh
  rw [W₂.eq_pair w, W₂.artinSchreier_pair] at hw
  have h₀ := congrArg (fun x : W₂ K[X] => x.coeff 0) hw
  change w.coeff 0 ^ 2 + w.coeff 0 = C a * X at h₀
  exact polynomial_linear_not_AS a ha ⟨w.coeff 0, h₀⟩

theorem geometric_quadratic_model_class_ne_zero (n : ℕ) (z : (SuzukiField n)ˣ) :
    W₂.classMap (k := GeometricConstants[X])
      (Q n (C (geometricFiniteEmbedding n z ^ (e n - 1)) * X)) ≠ 0 :=
  quadratic_model_class_ne_zero n _ (pow_ne_zero _ ((map_ne_zero (geometricFiniteEmbedding n)).mpr z.ne_zero))

end Suzuki
