/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.LaurentDiscrete
public import Ree.LaurentWildTameAutomorphisms
public import Ree.TowerWildRowAuxiliaries
public import Ree.TowerWildRowHigher
public import Ree.TowerTameRowAuxiliaries

@[expose] public noncomputable section

/-! Laurent uniformizer displacement has order 2, 3h+2 or q+3h+2 according to
the first nonzero wild coordinate; every parameter automorphism with
nontrivial tame coordinate has order 1. These are valuation calculations, not
definitions of the Swan conductor. The central displacement is published in
Hansen–Pedersen (1993), Proposition 2(iv),(ix), printed pp. 102–103. The
auxiliary identities used here are derived from the equation-curve formulas;
that proposition is not a citation for the explicit auxiliary
transformations. Çakçak–Özbudak, Acta Arith. 115.2 (2004), Theorem 3.1, is a
later restatement of the filtration.
-/

namespace Ree.CoordinateChange

variable {K : Type*} [Field K] [CharP K 3]

theorem central_auxiliary_changes (n : ℕ) (S c : K) (x : Coordinates K)
    (hc : c ^ q n = c) (hx : IsSolution n S x) :
    auxiliary₆ n (wild n 0 0 c x) =
      auxiliary₆ n x + c ^ 3 - c ^ (3 * h n) * auxiliary₁ n x ∧
    auxiliary₈ n (wild n 0 0 c x) =
      auxiliary₈ n x + c ^ (3 * h n) * auxiliary₂ n x +
        (c ^ (3 * h n)) ^ 2 - c ^ 3 * x.R := by
  have hz : (0 : K) ^ q n = 0 := zero_pow (q_pos n).ne'
  have h3h : 3 * h n ≠ 0 := (Nat.mul_pos (by decide : 0 < 3) (h_pos n)).ne'
  have hw := wild_solution n S 0 0 c x hz hz hc hx
  have h1 : auxiliary₁ n (wild n 0 0 c x) = auxiliary₁ n x := by
    simpa [auxiliary₁, zero_pow h3h] using
      auxiliary₁_wild n (0 : K) 0 c x hz
  have h2 : auxiliary₂ n (wild n 0 0 c x) =
      auxiliary₂ n x - c ^ (3 * h n) := by
    simpa [auxiliary₂, auxiliary₁, zero_pow h3h, sub_eq_add_neg] using
      auxiliary₂_wild n (0 : K) 0 c x hz
  have h3 : auxiliary₃ n (wild n 0 0 c x) =
      auxiliary₃ n x + c ^ (3 * h n) * x.R := by
    simpa [auxiliary₃, auxiliary₁, zero_pow h3h] using
      auxiliary₃_wild n (0 : K) 0 c x hz
  have h6 : auxiliary₆ n (wild n 0 0 c x) =
      auxiliary₆ n x + c ^ 3 - c ^ (3 * h n) * auxiliary₁ n x := by
    rw [auxiliary₆_polynomial n S _ hw, h1, h2,
      auxiliary₆_polynomial n S x hx]
    simp only [wild, zero_pow (h_pos n).ne',
      zero_pow (Nat.mul_pos (by decide : 0 < 2) (h_pos n)).ne',
      mul_zero, zero_mul, add_zero]
    rw [add_pow_char]
    ring
  refine ⟨h6, ?_⟩
  rw [auxiliary₈_quadratic n S _ hw, h1, h2, h3, h6,
    auxiliary₈_quadratic n S x hx]
  simp only [wild, add_zero]
  have hthree : (3 : K) = 0 := CharP.cast_eq_zero K 3
  linear_combination -(c ^ (3 * h n) * auxiliary₂ n x) * hthree

end Ree.CoordinateChange

namespace Ree.LaurentTower

open scoped Classical

private theorem constant_value_one (n : ℕ) (c : FiniteConstants n) (hc : c ≠ 0) :
    valuation n (constantEmbedding n c) = 1 := by
  have hn : constantEmbedding n c ≠ 0 := (map_ne_zero _).mpr hc
  have hp : (constantEmbedding n c) ^ (q n - 1) = 1 := by
    apply mul_right_cancel₀ hn
    rw [← pow_succ, Nat.sub_add_cancel (q_pos n), one_mul, constant_pow_q]
  apply (pow_eq_one_iff_of_nonneg (n := q n - 1) zero_le
    (by have := q_gt_one n; omega)).mp
  rw [← map_pow, hp, map_one]

private theorem auxiliary₆_map (n : ℕ) (σ : Extension n ≃ₐ[Base n] Extension n) :
    σ (auxiliary₆ n) = CoordinateChange.auxiliary₆ n
      (CoordinateChange.map σ.toRingEquiv.toRingHom (coordinates n)) := by
  simp only [auxiliary₆, CoordinateChange.auxiliary₆,
    CoordinateChange.auxiliary₄, CoordinateChange.auxiliaryV,
    CoordinateChange.auxiliary₃, CoordinateChange.auxiliary₂,
    CoordinateChange.auxiliary₁, CoordinateChange.map, map_add, map_sub, map_mul, map_pow]
  rfl

private theorem auxiliary₈_map (n : ℕ) (σ : Extension n ≃ₐ[Base n] Extension n) :
    σ (auxiliary₈ n) = CoordinateChange.auxiliary₈ n
      (CoordinateChange.map σ.toRingEquiv.toRingHom (coordinates n)) := by
  simp only [auxiliary₈, CoordinateChange.auxiliary₈, CoordinateChange.auxiliary₇,
    CoordinateChange.auxiliary₅, CoordinateChange.auxiliaryV,
    CoordinateChange.auxiliary₃, CoordinateChange.auxiliary₂,
    CoordinateChange.auxiliary₁, CoordinateChange.map, map_add, map_sub, map_mul, map_pow]
  rfl

theorem centralAutomorphism_auxiliary_changes (n : ℕ) (c : FiniteConstants n) :
    wildAutomorphism n 0 0 c (auxiliary₆ n) = auxiliary₆ n +
      constantEmbedding n c ^ 3 - constantEmbedding n c ^ (3 * h n) * auxiliary₁ n ∧
    wildAutomorphism n 0 0 c (auxiliary₈ n) = auxiliary₈ n +
      constantEmbedding n c ^ (3 * h n) * auxiliary₂ n +
      (constantEmbedding n c ^ (3 * h n)) ^ 2 -
      constantEmbedding n c ^ 3 * (coordinates n).R := by
  rw [auxiliary₆_map, auxiliary₈_map]
  simp only [wildAutomorphism_coordinates, map_zero]
  exact CoordinateChange.central_auxiliary_changes n (pole n)
    (constantEmbedding n c) (coordinates n) (constant_pow_q n c) (equations n)

private theorem auxiliary_pole_values (n : ℕ) :
    valuation n (auxiliary₁ n) = valuation n (fullPole n) ^ (q n ^ 2 + 3*h n*q n) ∧
    valuation n (auxiliary₂ n) = valuation n (fullPole n) ^ (q n ^ 2 + 3*h n*q n + q n) ∧
    valuation n (auxiliary₆ n) = valuation n (fullPole n) ^
      (q n ^ 2 + 3*h n*q n + 2*q n + 3*h n) ∧
    valuation n (auxiliary₈ n) = valuation n (fullPole n) ^
      (q n ^ 2 + 3*h n*q n + 2*q n + 3*h n + 1) := by
  have hp := fullPole_value_q_sq n
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply (pow_left_inj₀ zero_le zero_le (q_pos n).ne').mp
    rw [(auxiliary₁_value n).2, ← hp]
    simp only [← pow_mul]
    congr 1 <;> ring
  · apply (pow_left_inj₀ zero_le zero_le (q_pos n).ne').mp
    rw [(auxiliary₂_value n).2, ← hp]
    simp only [← pow_mul]
    congr 1 <;> ring
  · apply (pow_left_inj₀ zero_le zero_le (pow_ne_zero 2 (q_pos n).ne')).mp
    rw [(auxiliary₆_value n).2, ← hp, ← pow_mul, ← pow_mul]
    exact congrArg (fun d : ℕ => valuation n (fullPole n)^d) (Nat.mul_comm _ _)
  · apply (pow_left_inj₀ zero_le zero_le (pow_ne_zero 2 (q_pos n).ne')).mp
    rw [(auxiliary₈_value n).2, ← hp, ← pow_mul, ← pow_mul]
    exact congrArg (fun d : ℕ => valuation n (fullPole n)^d) (Nat.mul_comm _ _)

/-- Exact displacement of the two auxiliary functions, before division. -/
theorem centralAutomorphism_auxiliary_displacement (n : ℕ) (c : FiniteConstants n)
    (hc : c ≠ 0) :
    valuation n (wildAutomorphism n 0 0 c (auxiliary₆ n) - auxiliary₆ n) =
      valuation n (auxiliary₁ n) ∧
    valuation n (wildAutomorphism n 0 0 c (auxiliary₈ n) - auxiliary₈ n) =
      valuation n (auxiliary₂ n) := by
  let z := constantEmbedding n c
  have hz : valuation n z = 1 := constant_value_one n c hc
  have hzpow (m : ℕ) : valuation n (z ^ m) = 1 := by rw [map_pow, hz, one_pow]
  have h6 := (centralAutomorphism_auxiliary_changes n c).1
  have h8 := (centralAutomorphism_auxiliary_changes n c).2
  refine ⟨?_, ?_⟩
  · rw [h6]
    have he : auxiliary₆ n + z^3 - z^(3*h n)*auxiliary₁ n - auxiliary₆ n =
        z^3 - z^(3*h n)*auxiliary₁ n := by ring
    rw [he, (valuation n).map_sub_eq_of_lt_right]
    · rw [map_mul, hzpow, one_mul]
    · rw [hzpow, map_mul, hzpow, one_mul]
      exact (auxiliary₁_value n).1
  · rw [h8]
    have he : auxiliary₈ n + z^(3*h n)*auxiliary₂ n + (z^(3*h n))^2 -
        z^3*(coordinates n).R - auxiliary₈ n =
        (z^(3*h n)*auxiliary₂ n + (z^(3*h n))^2) - z^3*(coordinates n).R := by ring
    rw [he]
    have ha : valuation n (z^(3*h n)*auxiliary₂ n + (z^(3*h n))^2) =
        valuation n (auxiliary₂ n) := by
      rw [(valuation n).map_add_eq_of_lt_left]
      · rw [map_mul, hzpow, one_mul]
      · rw [map_pow, hzpow, one_pow, map_mul, hzpow, one_mul]
        exact (auxiliary₂_value n).1
    rw [(valuation n).map_sub_eq_of_lt_left, ha]
    rw [map_mul, hzpow, one_mul, ha, ← fullPole_value_q_sq n,
      (auxiliary_pole_values n).2.1]
    exact pow_lt_pow_right₀ (fullPole_value_gt_one n) (by have := q_pos n; omega)

/-- A nonidentity central translation has lower ramification displacement
q+3h+2 on the uniformizer w6/w8. -/
theorem centralAutomorphism_uniformizer_displacement (n : ℕ) (c : FiniteConstants n)
    (hc : c ≠ 0) :
    valuation n (wildAutomorphism n 0 0 c (uniformizer n) - uniformizer n) =
      valuation n (uniformizer n) ^ (q n + 3 * h n + 2) := by
  let σ := wildAutomorphism n 0 0 c
  let A := auxiliary₆ n
  let B := auxiliary₈ n
  have hB : B ≠ 0 := by
    intro he
    have hh := (auxiliary₈_value n).1
    rw [show auxiliary₈ n = 0 from he, map_zero] at hh
    exact not_lt_of_ge zero_le hh
  have hσB : σ B ≠ 0 := (map_ne_zero _).mpr hB
  have hπ : uniformizer n = A / B := by
    simp only [uniformizer, fullPole, inv_div, A, B]
  have hΔ := centralAutomorphism_auxiliary_displacement n c hc
  obtain ⟨h1, h2, h6, h8⟩ := auxiliary_pole_values n
  have hdom : valuation n ((σ A - A) * B) < valuation n (A * (σ B - B)) := by
    rw [map_mul, map_mul, hΔ.1, hΔ.2, h1, h2, h6, h8, ← pow_add, ← pow_add]
    exact pow_lt_pow_right₀ (fullPole_value_gt_one n) (by have := q_gt_one n; omega)
  have hnum : valuation n ((σ A - A)*B - A*(σ B - B)) =
      valuation n A * valuation n (auxiliary₂ n) := by
    rw [(valuation n).map_sub_eq_of_lt_right hdom, map_mul, hΔ.2]
  have hid : σ (A / B) - A / B =
      ((σ A - A)*B - A*(σ B - B)) / (σ B * B) := by
    rw [map_div₀]
    field_simp [hσB, hB]
    <;> ring
  rw [hπ, hid, map_div₀, hnum, map_mul, automorphism_preserves_valuation,
    show A = auxiliary₆ n from rfl, show B = auxiliary₈ n from rfl,
    h6, h2, h8]
  have hp0 : valuation n (fullPole n) ≠ 0 :=
    ne_of_gt (zero_lt_one.trans (fullPole_value_gt_one n))
  rw [← hπ, uniformizer_value, inv_pow, ← one_div]
  apply (eq_div_iff (pow_ne_zero _ hp0)).2
  rw [div_mul_eq_mul_div₀]
  apply (div_eq_iff (mul_ne_zero (pow_ne_zero _ hp0) (pow_ne_zero _ hp0))).2
  simp only [one_mul, ← pow_add]
  congr 1 <;> omega

private theorem constant_value_le_one (n : ℕ) (c : FiniteConstants n) :
    valuation n (constantEmbedding n c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (constant_value_one n c hc).le

private theorem constant_mul_lt (n : ℕ) (c : FiniteConstants n) (x : Extension n)
    (T : (valuationRing n).ValueGroup) (hx : valuation n x < T) :
    valuation n (constantEmbedding n c * x) < T := by
  rw [map_mul]
  exact (mul_le_mul_right' (constant_value_le_one n c) _).trans_lt
    (by simpa only [one_mul] using hx)

private theorem integral_linear_tail_lt (n : ℕ) (c₁ c₂ c₃ c₄ : FiniteConstants n)
    (x₁ x₂ x₃ : Extension n) (T : (valuationRing n).ValueGroup)
    (hT : 1 < T) (h₁ : valuation n x₁ < T) (h₂ : valuation n x₂ < T)
    (h₃ : valuation n x₃ < T) :
    valuation n (constantEmbedding n c₁*x₁ + constantEmbedding n c₂*x₂ +
      constantEmbedding n c₃*x₃ + constantEmbedding n c₄) < T := by
  apply (valuation n).map_add_lt
  · apply (valuation n).map_add_lt
    · exact (valuation n).map_add_lt (constant_mul_lt n c₁ x₁ T h₁)
        (constant_mul_lt n c₂ x₂ T h₂)
    · exact constant_mul_lt n c₃ x₃ T h₃
  · exact (constant_value_le_one n c₄).trans_lt hT

private theorem auxiliary₃_pole_value (n : ℕ) :
    valuation n (auxiliary₃ n) =
      valuation n (fullPole n) ^ (q n ^ 2 + 3*h n*q n + 2*q n) := by
  apply (pow_left_inj₀ zero_le zero_le (q_pos n).ne').mp
  rw [(auxiliary₃_value n).2, ← fullPole_value_q_sq n]
  simp only [← pow_mul]
  congr 1 <;> ring

/-- The full wild row identities transported to the Laurent automorphism,
with every coefficient in the embedded finite field. -/
theorem wildAutomorphism_auxiliary_differences (n : ℕ) (a b c : FiniteConstants n) :
    let z := CoordinateChange.Coordinates.mk a b c
    let p₁ := CoordinateChange.auxiliary₁ n z
    let p₂ := CoordinateChange.auxiliary₂ n z
    let p₃ := CoordinateChange.auxiliary₃ n z
    let p₆ := CoordinateChange.auxiliary₆ n z
    let p₈ := CoordinateChange.auxiliary₈ n z
    wildAutomorphism n a b c (auxiliary₆ n) - auxiliary₆ n =
      constantEmbedding n (-a^(3*h n))*auxiliary₃ n +
      constantEmbedding n p₁*auxiliary₂ n +
      constantEmbedding n (p₂-a*p₁)*auxiliary₁ n +
      constantEmbedding n (a^(3*h n)*p₂-p₁*b^(3*h n))*(coordinates n).R +
      constantEmbedding n p₆ ∧
    wildAutomorphism n a b c (auxiliary₈ n) - auxiliary₈ n =
      constantEmbedding n (-a)*auxiliary₆ n +
      constantEmbedding n (b^(3*h n))*auxiliary₃ n +
      constantEmbedding n (-p₂)*auxiliary₂ n +
      constantEmbedding n (a*p₂-p₃)*auxiliary₁ n +
      constantEmbedding n (b^(3*h n)*p₂-p₆-a^(3*h n)*p₃)*(coordinates n).R +
      constantEmbedding n p₈ := by
  have h6 := CoordinateChange.auxiliary₆_wild n (pole n)
    (constantEmbedding n a) (constantEmbedding n b) (constantEmbedding n c)
    (coordinates n) (constant_pow_q n a) (constant_pow_q n b)
    (constant_pow_q n c) (equations n)
  have h8 := CoordinateChange.auxiliary₈_wild n (pole n)
    (constantEmbedding n a) (constantEmbedding n b) (constantEmbedding n c)
    (coordinates n) (constant_pow_q n a) (constant_pow_q n b)
    (constant_pow_q n c) (equations n)
  rw [auxiliary₆_map, wildAutomorphism_coordinates, h6,
    auxiliary₈_map, wildAutomorphism_coordinates, h8]
  dsimp only
  simp only [CoordinateChange.auxiliary₈, CoordinateChange.auxiliary₇,
    CoordinateChange.auxiliary₆, CoordinateChange.auxiliary₅,
    CoordinateChange.auxiliary₄, CoordinateChange.auxiliaryV,
    CoordinateChange.auxiliary₃, CoordinateChange.auxiliary₂,
    CoordinateChange.auxiliary₁, map_add, map_sub, map_mul, map_pow, map_neg]
  constructor <;> ring

/-- For a nonzero first wild coordinate the leading terms are w3 and w6.
All remaining terms have strictly smaller pole order. -/
theorem wildAutomorphism_auxiliary_displacement_of_first_ne_zero
    (n : ℕ) (a b c : FiniteConstants n) (ha : a ≠ 0) :
    valuation n (wildAutomorphism n a b c (auxiliary₆ n) - auxiliary₆ n) =
      valuation n (auxiliary₃ n) ∧
    valuation n (wildAutomorphism n a b c (auxiliary₈ n) - auxiliary₈ n) =
      valuation n (auxiliary₆ n) := by
  let z := CoordinateChange.Coordinates.mk a b c
  let p₁ := CoordinateChange.auxiliary₁ n z
  let p₂ := CoordinateChange.auxiliary₂ n z
  let p₃ := CoordinateChange.auxiliary₃ n z
  let p₆ := CoordinateChange.auxiliary₆ n z
  let p₈ := CoordinateChange.auxiliary₈ n z
  obtain ⟨h1, h2, h6, h8⟩ := auxiliary_pole_values n
  have h3 := auxiliary₃_pole_value n
  have hR2 : valuation n (coordinates n).R < valuation n (auxiliary₂ n) := by
    rw [← fullPole_value_q_sq n, h2]
    exact pow_lt_pow_right₀ (fullPole_value_gt_one n) (by have := q_pos n; omega)
  have h12 : valuation n (auxiliary₁ n) < valuation n (auxiliary₂ n) := by
    rw [h1, h2]
    exact pow_lt_pow_right₀ (fullPole_value_gt_one n) (by have := q_pos n; omega)
  have h23 : valuation n (auxiliary₂ n) < valuation n (auxiliary₃ n) := by
    rw [h2, h3]
    exact pow_lt_pow_right₀ (fullPole_value_gt_one n) (by have := q_pos n; omega)
  have h36 : valuation n (auxiliary₃ n) < valuation n (auxiliary₆ n) := by
    rw [h3, h6]
    exact pow_lt_pow_right₀ (fullPole_value_gt_one n) (by have := h_pos n; omega)
  obtain ⟨hd6, hd8⟩ := wildAutomorphism_auxiliary_differences n a b c
  have hc6 : valuation n (constantEmbedding n (-a^(3*h n))*auxiliary₃ n) =
      valuation n (auxiliary₃ n) := by
    rw [map_mul, constant_value_one n _ (neg_ne_zero.mpr (pow_ne_zero _ ha)), one_mul]
  have hc8 : valuation n (constantEmbedding n (-a)*auxiliary₆ n) =
      valuation n (auxiliary₆ n) := by
    rw [map_mul, constant_value_one n _ (neg_ne_zero.mpr ha), one_mul]
  refine ⟨?_, ?_⟩
  · rw [hd6]
    have ht := integral_linear_tail_lt n p₁ (p₂-a*p₁)
      (a^(3*h n)*p₂-p₁*b^(3*h n)) p₆ (auxiliary₂ n) (auxiliary₁ n)
      (coordinates n).R (valuation n (auxiliary₃ n))
      (auxiliary₃_value n).1 h23 (h12.trans h23) (hR2.trans h23)
    rw [show constantEmbedding n (-a^(3*h n))*auxiliary₃ n +
        constantEmbedding n p₁*auxiliary₂ n + constantEmbedding n (p₂-a*p₁)*auxiliary₁ n +
        constantEmbedding n (a^(3*h n)*p₂-p₁*b^(3*h n))*(coordinates n).R +
        constantEmbedding n p₆ = constantEmbedding n (-a^(3*h n))*auxiliary₃ n +
        (constantEmbedding n p₁*auxiliary₂ n + constantEmbedding n (p₂-a*p₁)*auxiliary₁ n +
        constantEmbedding n (a^(3*h n)*p₂-p₁*b^(3*h n))*(coordinates n).R +
        constantEmbedding n p₆) by ring]
    rw [(valuation n).map_add_eq_of_lt_left (by rwa [hc6]), hc6]
  · rw [hd8]
    have ht := integral_linear_tail_lt n (-p₂) (a*p₂-p₃)
      (b^(3*h n)*p₂-p₆-a^(3*h n)*p₃) p₈ (auxiliary₂ n) (auxiliary₁ n)
      (coordinates n).R (valuation n (auxiliary₆ n))
      (auxiliary₆_value n).1 (h23.trans h36) (h12.trans (h23.trans h36))
      (hR2.trans (h23.trans h36))
    have hlead := constant_mul_lt n (b^(3*h n)) (auxiliary₃ n) _ h36
    have ht' := (valuation n).map_add_lt hlead ht
    rw [show constantEmbedding n (-a)*auxiliary₆ n +
        constantEmbedding n (b^(3*h n))*auxiliary₃ n +
        constantEmbedding n (-p₂)*auxiliary₂ n + constantEmbedding n (a*p₂-p₃)*auxiliary₁ n +
        constantEmbedding n (b^(3*h n)*p₂-p₆-a^(3*h n)*p₃)*(coordinates n).R +
        constantEmbedding n p₈ = constantEmbedding n (-a)*auxiliary₆ n +
        (constantEmbedding n (b^(3*h n))*auxiliary₃ n +
        (constantEmbedding n (-p₂)*auxiliary₂ n + constantEmbedding n (a*p₂-p₃)*auxiliary₁ n +
        constantEmbedding n (b^(3*h n)*p₂-p₆-a^(3*h n)*p₃)*(coordinates n).R +
        constantEmbedding n p₈)) by ring]
    rw [(valuation n).map_add_eq_of_lt_left (by rwa [hc8]), hc8]

theorem wildAutomorphism_auxiliary_displacement_of_second_ne_zero
    (n : ℕ) (b c : FiniteConstants n) (hb : b ≠ 0) :
    valuation n (wildAutomorphism n 0 b c (auxiliary₆ n) - auxiliary₆ n) =
      valuation n (auxiliary₂ n) ∧
    valuation n (wildAutomorphism n 0 b c (auxiliary₈ n) - auxiliary₈ n) =
      valuation n (auxiliary₃ n) := by
  let z := CoordinateChange.Coordinates.mk (0 : FiniteConstants n) b c
  let p₁ := CoordinateChange.auxiliary₁ n z
  let p₂ := CoordinateChange.auxiliary₂ n z
  let p₃ := CoordinateChange.auxiliary₃ n z
  let p₆ := CoordinateChange.auxiliary₆ n z
  let p₈ := CoordinateChange.auxiliary₈ n z
  have hp₁ : p₁ ≠ 0 := by
    change (0^(3*h n)*0-b^(3*h n)) ≠ 0
    simpa only [mul_zero, zero_sub, neg_ne_zero] using pow_ne_zero (3*h n) hb
  obtain ⟨h1, h2, h6, h8⟩ := auxiliary_pole_values n
  have h3 := auxiliary₃_pole_value n
  have hR2 : valuation n (coordinates n).R < valuation n (auxiliary₂ n) := by
    rw [← fullPole_value_q_sq n, h2]
    exact pow_lt_pow_right₀ (fullPole_value_gt_one n) (by have := q_pos n; omega)
  have h12 : valuation n (auxiliary₁ n) < valuation n (auxiliary₂ n) := by
    rw [h1, h2]
    exact pow_lt_pow_right₀ (fullPole_value_gt_one n) (by have := q_pos n; omega)
  have h23 : valuation n (auxiliary₂ n) < valuation n (auxiliary₃ n) := by
    rw [h2, h3]
    exact pow_lt_pow_right₀ (fullPole_value_gt_one n) (by have := q_pos n; omega)
  obtain ⟨hd6, hd8⟩ := wildAutomorphism_auxiliary_differences n 0 b c
  simp only [zero_pow (Nat.mul_pos (by decide : 0 < 3) (h_pos n)).ne',
    neg_zero, map_zero, zero_mul, zero_add, sub_zero, zero_sub] at hd6 hd8
  have hc6 : valuation n (constantEmbedding n p₁*auxiliary₂ n) =
      valuation n (auxiliary₂ n) := by
    rw [map_mul, constant_value_one n _ hp₁, one_mul]
  have hc8 : valuation n (constantEmbedding n (b^(3*h n))*auxiliary₃ n) =
      valuation n (auxiliary₃ n) := by
    rw [map_mul, constant_value_one n _ (pow_ne_zero _ hb), one_mul]
  refine ⟨?_, ?_⟩
  · rw [hd6]
    have ht : valuation n (constantEmbedding n p₂*auxiliary₁ n +
        constantEmbedding n (-(p₁*b^(3*h n)))*(coordinates n).R +
        constantEmbedding n p₆) < valuation n (auxiliary₂ n) := by
      apply (valuation n).map_add_lt
      · exact (valuation n).map_add_lt (constant_mul_lt n p₂ _ _ h12)
          (constant_mul_lt n _ _ _ hR2)
      · exact (constant_value_le_one n p₆).trans_lt (auxiliary₂_value n).1
    rw [show constantEmbedding n p₁*auxiliary₂ n +
        constantEmbedding n p₂*auxiliary₁ n +
        constantEmbedding n (-(p₁*b^(3*h n)))*(coordinates n).R +
        constantEmbedding n p₆ = constantEmbedding n p₁*auxiliary₂ n +
        (constantEmbedding n p₂*auxiliary₁ n +
        constantEmbedding n (-(p₁*b^(3*h n)))*(coordinates n).R +
        constantEmbedding n p₆) by ring]
    rw [(valuation n).map_add_eq_of_lt_left (by rwa [hc6]), hc6]
  · rw [hd8]
    have ht := integral_linear_tail_lt n (-p₂) (-p₃)
      (b^(3*h n)*p₂-p₆) p₈ (auxiliary₂ n) (auxiliary₁ n)
      (coordinates n).R (valuation n (auxiliary₃ n))
      (auxiliary₃_value n).1 h23 (h12.trans h23) (hR2.trans h23)
    rw [show constantEmbedding n (b^(3*h n))*auxiliary₃ n +
        constantEmbedding n (-p₂)*auxiliary₂ n + constantEmbedding n (-p₃)*auxiliary₁ n +
        constantEmbedding n (b^(3*h n)*p₂-p₆)*(coordinates n).R +
        constantEmbedding n p₈ = constantEmbedding n (b^(3*h n))*auxiliary₃ n +
        (constantEmbedding n (-p₂)*auxiliary₂ n + constantEmbedding n (-p₃)*auxiliary₁ n +
        constantEmbedding n (b^(3*h n)*p₂-p₆)*(coordinates n).R +
        constantEmbedding n p₈) by ring]
    rw [(valuation n).map_add_eq_of_lt_left (by rwa [hc8]), hc8]

private theorem uniformizer_displacement_of_auxiliary_displacements (n : ℕ)
    (σ : Extension n ≃ₐ[Base n] Extension n) (i j k : ℕ)
    (hd6 : valuation n (σ (auxiliary₆ n)-auxiliary₆ n) = valuation n (fullPole n)^i)
    (hd8 : valuation n (σ (auxiliary₈ n)-auxiliary₈ n) = valuation n (fullPole n)^j)
    (hi : i + (q n^2+3*h n*q n+2*q n+3*h n+1) <
      (q n^2+3*h n*q n+2*q n+3*h n) + j)
    (hk : q n^2+3*h n*q n+2*q n+3*h n+2 = j+k) :
    valuation n (σ (uniformizer n)-uniformizer n) = valuation n (uniformizer n)^k := by
  let A := auxiliary₆ n
  let B := auxiliary₈ n
  have hB : B ≠ 0 := by
    intro he
    have hh := (auxiliary₈_value n).1
    rw [show auxiliary₈ n = 0 from he, map_zero] at hh
    exact not_lt_of_ge zero_le hh
  have hσB : σ B ≠ 0 := (map_ne_zero _).mpr hB
  have hπ : uniformizer n = A / B := by
    simp only [uniformizer, fullPole, inv_div, A, B]
  obtain ⟨_, _, h6, h8⟩ := auxiliary_pole_values n
  have hdom : valuation n ((σ A-A)*B) < valuation n (A*(σ B-B)) := by
    rw [map_mul, map_mul, hd6, hd8, h6, h8, ← pow_add, ← pow_add]
    exact pow_lt_pow_right₀ (fullPole_value_gt_one n) hi
  have hnum : valuation n ((σ A-A)*B-A*(σ B-B)) =
      valuation n A * valuation n (fullPole n)^j := by
    rw [(valuation n).map_sub_eq_of_lt_right hdom, map_mul, hd8]
  have hid : σ (A/B)-A/B = ((σ A-A)*B-A*(σ B-B))/(σ B*B) := by
    rw [map_div₀]
    field_simp [hσB, hB]
    <;> ring
  rw [hπ, hid, map_div₀, hnum, map_mul, automorphism_preserves_valuation,
    show A = auxiliary₆ n from rfl, show B = auxiliary₈ n from rfl, h6, h8]
  have hp0 : valuation n (fullPole n) ≠ 0 :=
    ne_of_gt (zero_lt_one.trans (fullPole_value_gt_one n))
  rw [← hπ, uniformizer_value, inv_pow, ← one_div]
  apply (eq_div_iff (pow_ne_zero _ hp0)).2
  rw [div_mul_eq_mul_div₀]
  apply (div_eq_iff (mul_ne_zero (pow_ne_zero _ hp0) (pow_ne_zero _ hp0))).2
  simp only [one_mul, ← pow_add]
  congr 1 <;> omega

theorem wildAutomorphism_uniformizer_displacement_of_first_ne_zero
    (n : ℕ) (a b c : FiniteConstants n) (ha : a ≠ 0) :
    valuation n (wildAutomorphism n a b c (uniformizer n)-uniformizer n) =
      valuation n (uniformizer n)^2 := by
  obtain ⟨hd6, hd8⟩ := wildAutomorphism_auxiliary_displacement_of_first_ne_zero n a b c ha
  rw [auxiliary₃_pole_value] at hd6
  rw [(auxiliary_pole_values n).2.2.1] at hd8
  exact uniformizer_displacement_of_auxiliary_displacements n _ _ _ 2 hd6 hd8
    (by have := h_pos n; omega) (by omega)

theorem wildAutomorphism_uniformizer_displacement_of_second_ne_zero
    (n : ℕ) (b c : FiniteConstants n) (hb : b ≠ 0) :
    valuation n (wildAutomorphism n 0 b c (uniformizer n)-uniformizer n) =
      valuation n (uniformizer n)^(3*h n+2) := by
  obtain ⟨hd6, hd8⟩ := wildAutomorphism_auxiliary_displacement_of_second_ne_zero n b c hb
  rw [(auxiliary_pole_values n).2.1] at hd6
  rw [auxiliary₃_pole_value] at hd8
  exact uniformizer_displacement_of_auxiliary_displacements n _ _ _ (3*h n+2) hd6 hd8
    (by have := q_gt_one n; omega) (by omega)

/-- Every nonidentity wild translation has its displacement value
computed; none of the three ramification orders is assigned by definition. -/
theorem wildAutomorphism_uniformizer_displacement (n : ℕ) (a b c : FiniteConstants n)
    (hne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    valuation n (wildAutomorphism n a b c (uniformizer n)-uniformizer n) =
      valuation n (uniformizer n) ^
        (if a ≠ 0 then 2 else if b ≠ 0 then 3*h n+2 else q n+3*h n+2) := by
  classical
  by_cases ha : a = 0
  · subst a
    by_cases hb : b = 0
    · subst b
      have hc : c ≠ 0 := by simpa using hne
      simpa using centralAutomorphism_uniformizer_displacement n c hc
    · simpa [hb] using wildAutomorphism_uniformizer_displacement_of_second_ne_zero n b c hb
  · simpa [ha] using wildAutomorphism_uniformizer_displacement_of_first_ne_zero n a b c ha

/-- Tame scaling acts on the local parameter by its inverse scalar. -/
theorem tameAutomorphism_uniformizer (n : ℕ) (η : (FiniteConstants n)ˣ) :
    tameAutomorphism n η (uniformizer n) =
      constantEmbedding n (η.val⁻¹) * uniformizer n := by
  let z := constantEmbedding n η.val
  have hz : z ≠ 0 := (map_ne_zero _).mpr η.ne_zero
  have h6 : tameAutomorphism n η (auxiliary₆ n) =
      z^(6*h n+3)*auxiliary₆ n := by
    rw [auxiliary₆_map, tameAutomorphism_coordinates]
    exact CoordinateChange.auxiliary₆_tame n (pole n) z (coordinates n)
      (constant_pow_q n η.val) (equations n)
  have h8 : tameAutomorphism n η (auxiliary₈ n) =
      z^(6*h n+4)*auxiliary₈ n := by
    rw [auxiliary₈_map, tameAutomorphism_coordinates]
    exact CoordinateChange.auxiliary₈_tame n (pole n) z (coordinates n)
      (constant_pow_q n η.val) (equations n)
  have hB : auxiliary₈ n ≠ 0 := by
    intro he
    have hh := (auxiliary₈_value n).1
    rw [he, map_zero] at hh
    exact not_lt_of_ge zero_le hh
  have hπ : uniformizer n = auxiliary₆ n / auxiliary₈ n := by
    simp only [uniformizer, fullPole, inv_div]
  rw [hπ, map_div₀, h6, h8, map_inv₀,
    show 6*h n+4 = (6*h n+3)+1 by omega, pow_succ]
  change (z^(6*h n+3)*auxiliary₆ n)/(z^(6*h n+3)*z*auxiliary₈ n) =
    z⁻¹*(auxiliary₆ n/auxiliary₈ n)
  field_simp [hz, hB]
  <;> ring

theorem tameAutomorphism_uniformizer_displacement (n : ℕ)
    (η : (FiniteConstants n)ˣ) (hη : η ≠ 1) :
    valuation n (tameAutomorphism n η (uniformizer n)-uniformizer n) =
      valuation n (uniformizer n) := by
  have hc : η.val⁻¹-1 ≠ 0 := by
    intro he
    apply hη
    exact Units.ext (inv_eq_one.mp (sub_eq_zero.mp he))
  rw [tameAutomorphism_uniformizer]
  have he : constantEmbedding n (η.val⁻¹)*uniformizer n-uniformizer n =
      constantEmbedding n (η.val⁻¹-1)*uniformizer n := by
    rw [map_sub, map_one]
    ring
  rw [he, map_mul, constant_value_one n _ hc, one_mul]

private theorem wildAutomorphism_zero (n : ℕ) : wildAutomorphism n 0 0 0 = 1 := by
  apply automorphism_eq_of_coordinates
  rw [wildAutomorphism_coordinates]
  ext <;> simp [CoordinateChange.map, CoordinateChange.wild,
    zero_pow (h_pos n).ne',
    zero_pow (Nat.mul_pos (by decide : 0 < 2) (h_pos n)).ne']

theorem wildAutomorphism_uniformizer_displacement_lt (n : ℕ)
    (a b c : FiniteConstants n) :
    valuation n (wildAutomorphism n a b c (uniformizer n)-uniformizer n) <
      valuation n (uniformizer n) := by
  have hp : 0 < valuation n (uniformizer n) :=
    lt_of_le_of_ne zero_le (Ne.symm ((map_ne_zero _).mpr (uniformizer_ne_zero n)))
  by_cases hne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0
  · rw [wildAutomorphism_uniformizer_displacement n a b c hne]
    apply pow_lt_self_of_lt_one₀ hp (uniformizer_value_lt_one n)
    split_ifs <;> have := h_pos n <;> omega
  · have ha : a = 0 := by tauto
    have hb : b = 0 := by tauto
    have hc : c = 0 := by tauto
    subst a; subst b; subst c
    simpa [wildAutomorphism_zero] using hp

/-- The parameterized automorphism is tame after wild on functions; the
order reflects contravariance of the coordinate action. -/
theorem coordinateAutomorphism_eq_tame_mul_wild (n : ℕ)
    (η : (FiniteConstants n)ˣ) (a b c : FiniteConstants n) :
    coordinateAutomorphism n (η, a, b, c) =
      tameAutomorphism n η * wildAutomorphism n a b c := by
  apply automorphism_eq_of_coordinates
  rw [coordinateAutomorphism_spec]
  change CoordinateChange.wild n (constantEmbedding n a) (constantEmbedding n b)
      (constantEmbedding n c)
      (CoordinateChange.tame n (constantEmbedding n η.val) (coordinates n)) =
    CoordinateChange.map (tameAutomorphism n η).toRingEquiv.toRingHom
      (CoordinateChange.map (wildAutomorphism n a b c).toRingEquiv.toRingHom (coordinates n))
  rw [wildAutomorphism_coordinates]
  have ht := tameAutomorphism_coordinates n η
  have hc (d : FiniteConstants n) :
      (tameAutomorphism n η).toRingEquiv.toRingHom (constantEmbedding n d) =
        constantEmbedding n d :=
    (tameAutomorphism n η).commutes _
  have hR := congrArg CoordinateChange.Coordinates.R ht
  have hU := congrArg CoordinateChange.Coordinates.U ht
  have hV := congrArg CoordinateChange.Coordinates.V ht
  apply CoordinateChange.Coordinates.ext <;>
    simp only [CoordinateChange.map, CoordinateChange.wild, CoordinateChange.tame,
      map_add, map_mul, map_pow, map_ofNat, hc] at hR hU hV ⊢
  · rw [hR]
  · rw [hR, hU]
  · rw [hR, hU, hV]

/-- Every automorphism with nontrivial tame coordinate has displacement
one, independently of all its wild coordinates. -/
theorem coordinateAutomorphism_uniformizer_displacement_of_tame_ne_one (n : ℕ)
    (η : (FiniteConstants n)ˣ) (a b c : FiniteConstants n) (hη : η ≠ 1) :
    valuation n (coordinateAutomorphism n (η, a, b, c) (uniformizer n)-uniformizer n) =
      valuation n (uniformizer n) := by
  let σ := tameAutomorphism n η
  let τ := wildAutomorphism n a b c
  rw [coordinateAutomorphism_eq_tame_mul_wild]
  have he : (σ*τ) (uniformizer n)-uniformizer n =
      σ (τ (uniformizer n)-uniformizer n) + (σ (uniformizer n)-uniformizer n) := by
    change σ (τ (uniformizer n))-uniformizer n = _
    rw [map_sub]
    ring
  rw [he, (valuation n).map_add_eq_of_lt_right]
  · exact tameAutomorphism_uniformizer_displacement n η hη
  · rw [automorphism_preserves_valuation,
      tameAutomorphism_uniformizer_displacement n η hη]
    exact wildAutomorphism_uniformizer_displacement_lt n a b c

end Ree.LaurentTower
