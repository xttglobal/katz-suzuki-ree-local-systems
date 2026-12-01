/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.TowerCoordinateChange
public import Ladic.ValuedLangUniqueness
public import Mathlib.Algebra.CharP.Frobenius

@[expose] public section

/-! # Equivariance of nearby Ree tower coordinates

The explicit wild and tame formulas preserve the tower equations and positive
closeness. Uniqueness then proves that a given valuation-preserving action on
the original coordinates has exactly the same formulas on corrected coordinates.
This does not construct the completed Gross cover or its group action.
-/

namespace Ree.CoordinateChange

variable {K Γ : Type*} [Field K] [CharP K 3] [LinearOrderedCommGroupWithZero Γ]

@[ext] structure Coordinates (K : Type*) where
  R : K
  U : K
  V : K

def lang (n : ℕ) (x : K) : K := x ^ q n - x

def IsSolution (n : ℕ) (S : K) (x : Coordinates K) : Prop :=
  lang n x.R = S ∧ lang n x.U = x.R ^ h n * S ∧ lang n x.V = x.R ^ (2 * h n) * S

def Close (v : Valuation K Γ) (x y : Coordinates K) : Prop :=
  v (x.R - y.R) < 1 ∧ v (x.U - y.U) < 1 ∧ v (x.V - y.V) < 1

def map (f : K →+* K) (x : Coordinates K) : Coordinates K := ⟨f x.R, f x.U, f x.V⟩

def wild (n : ℕ) (A B C : K) (x : Coordinates K) : Coordinates K :=
  ⟨x.R + A, x.U + A ^ h n * x.R + B,
    x.V + (2 * A ^ h n) * x.U + A ^ (2 * h n) * x.R + C⟩

def tame (n : ℕ) (η : K) (x : Coordinates K) : Coordinates K :=
  ⟨η * x.R, η ^ (h n + 1) * x.U, η ^ (2 * h n + 1) * x.V⟩

theorem lang_add (n : ℕ) (x y : K) : lang n (x + y) = lang n x + lang n y := by
  simp only [lang, q, add_pow_char_pow]
  ring

omit [CharP K 3] in
theorem fixed_pow (n d : ℕ) {a : K} (ha : a ^ q n = a) :
    (a ^ d) ^ q n = a ^ d := by
  rw [← pow_mul, mul_comm, pow_mul, ha]

omit [CharP K 3] in
theorem lang_scalar (n : ℕ) {a : K} (ha : a ^ q n = a) (x : K) :
    lang n (a * x) = a * lang n x := by simp only [lang, mul_pow, ha, mul_sub]

omit [CharP K 3] in
theorem map_solution (n : ℕ) (S : K) (x : Coordinates K) (f : K →+* K)
    (hx : IsSolution n S x) : IsSolution n (f S) (map f x) := by
  rcases hx with ⟨hR, hU, hV⟩
  refine ⟨?_, ?_, ?_⟩
  · simpa only [lang, map, map_sub, map_pow] using congrArg f hR
  · simpa only [lang, map, map_sub, map_pow, map_mul] using congrArg f hU
  · simpa only [lang, map, map_sub, map_pow, map_mul] using congrArg f hV

theorem solution_unique (v : Valuation K Γ) (n : ℕ) (S : K) (x y : Coordinates K)
    (hx : IsSolution n S x) (hy : IsSolution n S y) (hc : Close v x y) : x = y := by
  have hR : x.R = y.R := Ladic.valued_lang_eq_of_close v 3 (2*n+1) (q_gt_one n)
    (hx.1.trans hy.1.symm) hc.1
  have hU : x.U = y.U := Ladic.valued_lang_eq_of_close v 3 (2*n+1) (q_gt_one n)
    (hx.2.1.trans (by rw [hR]; exact hy.2.1.symm)) hc.2.1
  have hV : x.V = y.V := Ladic.valued_lang_eq_of_close v 3 (2*n+1) (q_gt_one n)
    (hx.2.2.trans (by rw [hR]; exact hy.2.2.symm)) hc.2.2
  exact Coordinates.ext hR hU hV

theorem wild_solution (n : ℕ) (S A B C : K) (x : Coordinates K)
    (hA : A ^ q n = A) (hB : B ^ q n = B) (hC : C ^ q n = C)
    (hx : IsSolution n S x) : IsSolution n S (wild n A B C x) := by
  have h2 : (2 : K) ^ q n = 2 := map_ofNat (iterateFrobenius K 3 (2*n+1)) 2
  have hc : (2 * A ^ h n) ^ q n = 2 * A ^ h n := by
    rw [mul_pow, h2, fixed_pow n _ hA]
  have hsum : (x.R + A) ^ h n = x.R ^ h n + A ^ h n :=
    (iterateFrobenius K 3 n).map_add _ _
  refine ⟨?_, ?_, ?_⟩
  · change lang n (x.R + A) = S
    rw [lang_add, hx.1, lang, hA, sub_self, add_zero]
  · change lang n (x.U + A ^ h n * x.R + B) = (x.R + A) ^ h n * S
    rw [lang_add, lang_add, lang_scalar n (fixed_pow n _ hA), hx.2.1, hx.1,
      show lang n B = 0 by simp only [lang, hB, sub_self], hsum]
    ring
  · change lang n (x.V + (2 * A ^ h n) * x.U + A ^ (2 * h n) * x.R + C) =
      (x.R + A) ^ (2 * h n) * S
    rw [lang_add, lang_add, lang_add, lang_scalar n hc,
      lang_scalar n (fixed_pow n _ hA), hx.2.2, hx.2.1, hx.1,
      show lang n C = 0 by simp only [lang, hC, sub_self]]
    simp only [show 2 * h n = h n * 2 by omega, pow_mul, hsum]
    ring

theorem tame_solution (n : ℕ) (S η : K) (x : Coordinates K)
    (hη : η ^ q n = η) (hx : IsSolution n S x) :
    IsSolution n (η * S) (tame n η x) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (lang_scalar n hη x.R).trans (congrArg (η * ·) hx.1)
  · change lang n (η ^ (h n + 1) * x.U) = (η * x.R) ^ h n * (η * S)
    rw [lang_scalar n (fixed_pow n _ hη), hx.2.1, mul_pow, pow_succ]
    ring
  · change lang n (η ^ (2 * h n + 1) * x.V) = (η * x.R) ^ (2 * h n) * (η * S)
    rw [lang_scalar n (fixed_pow n _ hη), hx.2.2, mul_pow, pow_succ]
    ring

omit [CharP K 3] in
theorem mul_lt_one (v : Valuation K Γ) {a b : K} (ha : v a ≤ 1) (hb : v b < 1) :
    v (a * b) < 1 := by
  rw [map_mul]
  exact (mul_le_mul_of_nonneg_right ha zero_le).trans_lt (by simpa only [one_mul] using hb)

omit [CharP K 3] in
theorem close_symm (v : Valuation K Γ) {x y : Coordinates K} (hc : Close v x y) :
    Close v y x := by
  simpa only [Close, v.map_sub_swap] using hc

omit [CharP K 3] in
theorem close_trans (v : Valuation K Γ) {x y z : Coordinates K}
    (hxy : Close v x y) (hyz : Close v y z) : Close v x z := by
  have step {a b c : K} (hab : v (a-b) < 1) (hbc : v (b-c) < 1) : v (a-c) < 1 := by
    simpa only [sub_add_sub_cancel] using v.map_add_lt hab hbc
  exact ⟨step hxy.1 hyz.1, step hxy.2.1 hyz.2.1, step hxy.2.2 hyz.2.2⟩

omit [CharP K 3] in
theorem map_close (v : Valuation K Γ) (f : K →+* K) (hf : ∀ a, v (f a) = v a)
    {x y : Coordinates K} (hc : Close v x y) : Close v (map f x) (map f y) := by
  simpa only [Close, map, ← map_sub, hf] using hc

omit [CharP K 3] in
theorem wild_close (v : Valuation K Γ) (n : ℕ) (A B C : K) (hA : v A ≤ 1)
    {x y : Coordinates K} (hc : Close v x y) : Close v (wild n A B C x) (wild n A B C y) := by
  have hAh : v (A ^ h n) ≤ 1 := by rw [map_pow]; exact pow_le_one₀ zero_le hA
  have hA2h : v (A ^ (2 * h n)) ≤ 1 := by rw [map_pow]; exact pow_le_one₀ zero_le hA
  have h2 : v (2 : K) ≤ 1 := by
    rw [show (2 : K) = 1 + 1 by ring]
    exact v.map_add_le (by simp) (by simp)
  have hc2 : v (2 * A ^ h n) ≤ 1 := by
    rw [map_mul]
    simpa only [one_mul] using mul_le_mul h2 hAh zero_le zero_le
  refine ⟨?_, ?_, ?_⟩
  · simpa only [wild, add_sub_add_right_eq_sub] using hc.1
  · change v ((x.U + A ^ h n * x.R + B) - (y.U + A ^ h n * y.R + B)) < 1
    rw [show (x.U + A ^ h n * x.R + B) - (y.U + A ^ h n * y.R + B) =
      (x.U-y.U) + A ^ h n * (x.R-y.R) by ring]
    exact v.map_add_lt hc.2.1 (mul_lt_one v hAh hc.1)
  · change v ((x.V + (2*A^h n)*x.U + A^(2*h n)*x.R + C) -
      (y.V + (2*A^h n)*y.U + A^(2*h n)*y.R + C)) < 1
    rw [show (x.V + (2*A^h n)*x.U + A^(2*h n)*x.R + C) -
      (y.V + (2*A^h n)*y.U + A^(2*h n)*y.R + C) =
      ((x.V-y.V) + (2*A^h n)*(x.U-y.U)) + A^(2*h n)*(x.R-y.R) by ring]
    exact v.map_add_lt (v.map_add_lt hc.2.2 (mul_lt_one v hc2 hc.2.1))
      (mul_lt_one v hA2h hc.1)

omit [CharP K 3] in
theorem tame_close (v : Valuation K Γ) (n : ℕ) (η : K) (hη : v η ≤ 1)
    {x y : Coordinates K} (hc : Close v x y) : Close v (tame n η x) (tame n η y) := by
  have hp (d : ℕ) : v (η ^ d) ≤ 1 := by rw [map_pow]; exact pow_le_one₀ zero_le hη
  refine ⟨?_, ?_, ?_⟩
  · change v (η*x.R - η*y.R) < 1
    rw [← mul_sub]; exact mul_lt_one v hη hc.1
  · change v (η^(h n+1)*x.U - η^(h n+1)*y.U) < 1
    rw [← mul_sub]; exact mul_lt_one v (hp _) hc.2.1
  · change v (η^(2*h n+1)*x.V - η^(2*h n+1)*y.V) < 1
    rw [← mul_sub]; exact mul_lt_one v (hp _) hc.2.2

omit [CharP K 3] in
theorem fixed_valuation_le_one (v : Valuation K Γ) (n : ℕ) {a : K}
    (ha : a ^ q n = a) : v a ≤ 1 := by
  by_contra hn
  have hv : 1 < v a := lt_of_not_ge hn
  have hp : v a < v a ^ q n := by
    simpa only [pow_one] using pow_lt_pow_right₀ hv (q_gt_one n)
  have he : v a ^ q n = v a := by rw [← map_pow, ha]
  exact hp.ne he.symm

/-- Connect the constructed corrected coordinates to the action API. -/
theorem exists_corrected (v : Valuation K Γ) [HenselianLocalRing v.valuationSubring]
    {n : ℕ} (hn : 1 ≤ n) (S δ : K) (x : Coordinates K) (hx : IsSolution n S x)
    (hS : 1 < v S) (hδ : v δ ≤ (v S ^ (q n - 2))⁻¹) :
    ∃ y : Coordinates K, IsSolution n (S + δ) y ∧ Close v y x ∧ v (y.R-x.R) = v δ := by
  obtain ⟨R', U', V', hR', hU', hV', hα, hβ, hγ⟩ :=
    tower_coordinate_change v hn x.R x.U x.V S δ hx.1 hx.2.1 hx.2.2 hS hδ
  have hc : 0 < q n - 2 := by have := q_ge_twentyseven hn; omega
  have hε : (v S ^ (q n - 2))⁻¹ < 1 :=
    (inv_lt_one₀ (pow_pos (zero_lt_one.trans hS) _)).mpr (one_lt_pow₀ hS hc.ne')
  refine ⟨⟨R', U', V'⟩, ⟨hR', hU', hV'⟩, ⟨?_, hβ, hγ⟩, hα⟩
  change v (R'-x.R) < 1
  rw [hα]
  exact hδ.trans_lt hε

/-- Every isometric wild automorphism retains its explicit formulas. -/
theorem wild_equivariant (v : Valuation K Γ) (n : ℕ) (S A B C : K)
    (f : K →+* K) (hf : ∀ a, v (f a) = v a) (hS : f S = S)
    (hA : A ^ q n = A) (hB : B ^ q n = B) (hC : C ^ q n = C)
    (x y : Coordinates K) (hy : IsSolution n S y) (hc : Close v y x)
    (hx : map f x = wild n A B C x) : map f y = wild n A B C y := by
  apply solution_unique v n S
  · simpa only [hS] using map_solution n S y f hy
  · exact wild_solution n S A B C y hA hB hC hy
  · have h₁ := map_close v f hf hc
    rw [hx] at h₁
    exact close_trans v h₁
      (close_symm v (wild_close v n A B C (fixed_valuation_le_one v n hA) hc))

/-- Every isometric tame automorphism retains its three weights. -/
theorem tame_equivariant (v : Valuation K Γ) (n : ℕ) (S η : K)
    (f : K →+* K) (hf : ∀ a, v (f a) = v a) (hS : f S = η * S)
    (hη : η ^ q n = η)
    (x y : Coordinates K) (hy : IsSolution n S y) (hc : Close v y x)
    (hx : map f x = tame n η x) : map f y = tame n η y := by
  apply solution_unique v n (η * S)
  · simpa only [hS] using map_solution n S y f hy
  · exact tame_solution n S η y hη hy
  · have h₁ := map_close v f hf hc
    rw [hx] at h₁
    exact close_trans v h₁
      (close_symm v (tame_close v n η (fixed_valuation_le_one v n hη) hc))

end Ree.CoordinateChange
