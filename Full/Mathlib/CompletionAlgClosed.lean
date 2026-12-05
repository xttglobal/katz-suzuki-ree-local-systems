/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Normed.Field.Approximation
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.Polynomial

/-!
# The completion of an algebraically closed normed field is algebraically closed

Mathlib's `IsAlgClosed.of_denseRange` (`Mathlib/Analysis/Normed/Field/Dense.lean`) assumes
`CharZero L` and `IsUltrametricDist L`, because it goes through Krasner's lemma and needs
separability. Here we prove the characteristic-free statement by the continuity-of-roots
argument (Bosch–Güntzer–Remmert, *Non-Archimedean Analysis*, 3.4.1/3): approximate
a monic `f` over `L` by monic polynomials `G n` over the dense algebraically closed subfield,
choose roots `b n` of `G n` with `b (n+1)` close to `b n` (continuity of roots), so `b` is Cauchy,
and its limit is a root of `f`. No ultrametric or characteristic hypothesis is needed.
-/

open Polynomial Filter Topology

namespace CompletionAlgClosed

variable {L : Type*} [NormedField L]

/-- Cauchy's bound: a root of a monic polynomial is bounded by `1 + ∑_{i<d} ‖cᵢ‖`. -/
theorem norm_le_of_monic_eval_eq_zero {p : L[X]} (hp : p.Monic) {x : L} (hx : p.eval x = 0) :
    ‖x‖ ≤ 1 + ∑ i ∈ Finset.range p.natDegree, ‖p.coeff i‖ := by
  set d := p.natDegree with hd_def
  have hS : 0 ≤ ∑ i ∈ Finset.range d, ‖p.coeff i‖ :=
    Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  by_cases h1 : ‖x‖ ≤ 1
  · linarith
  push Not at h1
  have hd : d ≠ 0 := by
    intro hd
    rw [hp.natDegree_eq_zero.mp hd] at hx
    simp at hx
  have heval : p.eval x = x ^ d + ∑ i ∈ Finset.range d, p.coeff i * x ^ i := by
    rw [eval_eq_sum_range, Finset.sum_range_succ, ← hd_def, hp.coeff_natDegree, one_mul, add_comm]
  have hxd : x ^ d = -∑ i ∈ Finset.range d, p.coeff i * x ^ i := by
    rw [hx] at heval
    linear_combination -heval
  have key : ‖x‖ ^ d ≤ (∑ i ∈ Finset.range d, ‖p.coeff i‖) * ‖x‖ ^ (d - 1) := by
    calc ‖x‖ ^ d = ‖x ^ d‖ := (norm_pow _ _).symm
    _ = ‖∑ i ∈ Finset.range d, p.coeff i * x ^ i‖ := by rw [hxd, norm_neg]
    _ ≤ ∑ i ∈ Finset.range d, ‖p.coeff i * x ^ i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ Finset.range d, ‖p.coeff i‖ * ‖x‖ ^ (d - 1) := by
        apply Finset.sum_le_sum
        intro i hi
        rw [norm_mul, norm_pow]
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        exact pow_le_pow_right₀ h1.le (by simp at hi; omega)
    _ = _ := (Finset.sum_mul _ _ _).symm
  have hpos : 0 < ‖x‖ ^ (d - 1) := pow_pos (by linarith) _
  have hsplit : ‖x‖ ^ d = ‖x‖ * ‖x‖ ^ (d - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  rw [hsplit] at key
  have := le_of_mul_le_mul_right key hpos
  linarith

/-- A crude bound for the value of a polynomial with small coefficients. -/
theorem norm_eval_le_of_coeff_le {p : L[X]} {N : ℕ} (hp : p.natDegree ≤ N) {x : L} {ε R : ℝ}
    (hc : ∀ i, ‖p.coeff i‖ ≤ ε) (hR : ‖x‖ ≤ R) (hR1 : 1 ≤ R) :
    ‖p.eval x‖ ≤ (N + 1) * (ε * R ^ N) := by
  rw [eval_eq_sum_range' (n := N + 1) (by omega)]
  calc ‖∑ i ∈ Finset.range (N + 1), p.coeff i * x ^ i‖
      ≤ ∑ i ∈ Finset.range (N + 1), ‖p.coeff i * x ^ i‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ Finset.range (N + 1), ε * R ^ N := by
        apply Finset.sum_le_sum
        intro i hi
        rw [norm_mul, norm_pow]
        have hε : 0 ≤ ε := (norm_nonneg _).trans (hc 0)
        apply mul_le_mul (hc i) _ (by positivity) hε
        calc ‖x‖ ^ i ≤ R ^ i := pow_le_pow_left₀ (norm_nonneg _) hR i
          _ ≤ R ^ N := pow_le_pow_right₀ hR1 (by simp at hi; omega)
    _ = (N + 1) * (ε * R ^ N) := by simp

/-- **Characteristic-free completion theorem.** If `K` is an algebraically closed field mapping
densely into a complete normed field `L`, then `L` is algebraically closed. No characteristic,
ultrametric or nontriviality hypothesis is needed. -/
theorem isAlgClosed_of_denseRange {K : Type*} [Field K] [CompleteSpace L] [Algebra K L]
    (hi : DenseRange (algebraMap K L)) [IsAlgClosed K] : IsAlgClosed L := by
  refine IsAlgClosed.of_exists_root _ fun f hfm hfirr => ?_
  have hdpos : 0 < f.natDegree := hfirr.natDegree_pos
  set d := f.natDegree with hd_def
  set M : ℝ := 1 + ∑ i ∈ Finset.range d, (‖f.coeff i‖ + 1) with hM
  have hM1 : 1 ≤ M := by
    have : 0 ≤ ∑ i ∈ Finset.range d, (‖f.coeff i‖ + 1) :=
      Finset.sum_nonneg (fun _ _ => by positivity)
    linarith
  have hM0 : 0 < M := by linarith
  set η : ℕ → ℝ := fun n => ((1 / 2 : ℝ) ^ n / M) ^ d / (2 * (d + 1)) with hη
  have hηpos : ∀ n, 0 < η n := fun n => by positivity
  have hηle : ∀ n, η n ≤ (1 / 2 : ℝ) ^ n := by
    intro n
    have hb0 : 0 ≤ (1 / 2 : ℝ) ^ n / M := by positivity
    have hb1 : (1 / 2 : ℝ) ^ n / M ≤ (1 / 2 : ℝ) ^ n := div_le_self (by positivity) hM1
    have hb2 : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h3 : ((1 / 2 : ℝ) ^ n / M) ^ d ≤ (1 / 2 : ℝ) ^ n / M :=
      pow_le_of_le_one hb0 (hb1.trans hb2) (by omega)
    have h4 : (1 : ℝ) ≤ 2 * (d + 1) := by
      have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      linarith
    calc η n ≤ ((1 / 2 : ℝ) ^ n / M) ^ d := div_le_self (by positivity) h4
      _ ≤ _ := h3.trans hb1
  have hηle1 : ∀ n, η n ≤ 1 := fun n =>
    (hηle n).trans (pow_le_one₀ (by norm_num) (by norm_num))
  have hηanti : ∀ n, η (n + 1) ≤ η n := by
    intro n
    have hpow : (1 / 2 : ℝ) ^ (n + 1) ≤ (1 / 2) ^ n :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ n)
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hpow hM0.le) d) (by positivity)
  choose g hgm hgdeg hgc using fun n =>
    exists_monic_and_natDegree_eq_and_norm_map_algebraMap_coeff_sub_lt hi hfm (hηpos n)
  set G : ℕ → L[X] := fun n => (g n).map (algebraMap K L) with hG
  have hGm : ∀ n, (G n).Monic := fun n => (hgm n).map _
  have hGdeg : ∀ n, (G n).natDegree = d := fun n => by
    simp only [hG, natDegree_map]
    exact (hgdeg n).symm
  have hGs : ∀ n, (G n).Splits := fun n => (IsAlgClosed.splits (g n)).map _
  have hGc : ∀ n i, ‖(G n).coeff i - f.coeff i‖ < η n := hgc
  -- all roots of all `G n` are bounded by `M`
  have hbound : ∀ n x, (G n).eval x = 0 → ‖x‖ ≤ M := by
    intro n x hx
    refine (norm_le_of_monic_eval_eq_zero (hGm n) hx).trans ?_
    rw [hGdeg n, hM]
    gcongr with i hi
    have h1 := hGc n i
    have h2 := norm_sub_norm_le ((G n).coeff i) (f.coeff i)
    linarith [hηle1 n]
  -- one step of the root-chasing
  have step : ∀ n x, (G n).eval x = 0 →
      ∃ y, (G (n + 1)).eval y = 0 ∧ ‖x - y‖ < (1 / 2 : ℝ) ^ n := by
    intro n x hx
    have hε : 0 < 2 * η n := by linarith [hηpos n]
    have hc : ∀ i, ‖(G (n + 1)).coeff i - (G n).coeff i‖ < 2 * η n := by
      intro i
      calc ‖(G (n + 1)).coeff i - (G n).coeff i‖
          = ‖((G (n + 1)).coeff i - f.coeff i) - ((G n).coeff i - f.coeff i)‖ := by
            congr 1; ring
        _ ≤ ‖(G (n + 1)).coeff i - f.coeff i‖ + ‖(G n).coeff i - f.coeff i‖ := norm_sub_le _ _
        _ < η (n + 1) + η n := add_lt_add (hGc _ _) (hGc _ _)
        _ ≤ 2 * η n := by linarith [hηanti n]
    obtain ⟨y, hy, hxy⟩ := exists_roots_norm_sub_lt_of_norm_coeff_sub_lt hε hx (hGm n)
      (hGm (n + 1)) (by rw [hGdeg, hGdeg]) hc (hGs (n + 1))
    refine ⟨y, ((mem_roots (hGm (n + 1)).ne_zero).mp hy), ?_⟩
    rw [hGdeg n] at hxy
    have h1 : ((d : ℝ) + 1) * (2 * η n) = ((1 / 2 : ℝ) ^ n / M) ^ d := by
      simp only [hη]
      field_simp
    rw [h1, Real.pow_rpow_inv_natCast (by positivity) (by omega)] at hxy
    calc ‖x - y‖ < (1 / 2 : ℝ) ^ n / M * max ‖x‖ 1 := hxy
      _ ≤ (1 / 2 : ℝ) ^ n / M * M := by
          gcongr
          exact max_le (hbound n x hx) hM1
      _ = (1 / 2 : ℝ) ^ n := by field_simp
  -- a starting root
  obtain ⟨x0, hx0⟩ := IsAlgClosed.exists_root (g 0)
    (by rw [degree_eq_natDegree (hgm 0).ne_zero, ← hgdeg 0]; exact_mod_cast hdpos.ne')
  have hx0' : (G 0).eval (algebraMap K L x0) = 0 := by
    simp only [hG]
    rw [eval_map, eval₂_hom, hx0.eq_zero, map_zero]
  choose nx hnx using step
  let s : (n : ℕ) → {x : L // (G n).eval x = 0} := fun n =>
    Nat.rec (motive := fun n => {x : L // (G n).eval x = 0}) ⟨_, hx0'⟩
      (fun n p => ⟨nx n p.1 p.2, (hnx n p.1 p.2).1⟩) n
  let b : ℕ → L := fun n => (s n).1
  have hb : ∀ n, (G n).eval (b n) = 0 := fun n => (s n).2
  have hbb : ∀ n, dist (b n) (b (n + 1)) ≤ 2 / 2 / 2 ^ n := by
    intro n
    rw [dist_eq_norm]
    have := (hnx n (s n).1 (s n).2).2
    have e : (2 : ℝ) / 2 / 2 ^ n = (1 / 2) ^ n := by
      rw [div_self two_ne_zero, one_div_pow]
    rw [e]
    exact this.le
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric_two hbb)
  refine ⟨a, ?_⟩
  -- `f (b n) → f a` and `f (b n) → 0`
  have h1 : Tendsto (fun n => f.eval (b n)) atTop (𝓝 (f.eval a)) :=
    (f.continuous.tendsto a).comp ha
  have h2 : Tendsto (fun n => f.eval (b n)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun n => (d + 1) * (M ^ d * (1 / 2 : ℝ) ^ n)) (fun n => ?_) ?_
    · have e : f.eval (b n) = -(G n - f).eval (b n) := by
        rw [eval_sub, hb n]; ring
      rw [e, norm_neg]
      have hdeg' : (G n - f).natDegree ≤ d :=
        (natDegree_sub_le _ _).trans (by rw [hGdeg n]; exact max_le le_rfl hd_def.ge)
      refine (norm_eval_le_of_coeff_le hdeg' (ε := η n) (fun i => ?_)
        (hbound n (b n) (hb n)) hM1).trans ?_
      · rw [coeff_sub]; exact (hGc n i).le
      · exact mul_le_mul_of_nonneg_left (by
          rw [mul_comm (η n)]
          exact mul_le_mul_of_nonneg_left (hηle n) (by positivity)) (by positivity)
    · have := ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
        (by norm_num)).const_mul (M ^ d)).const_mul ((d : ℝ) + 1)
      simpa using this
  exact tendsto_nhds_unique h1 h2

end CompletionAlgClosed

/-! ## Axiom check -/
#print axioms CompletionAlgClosed.isAlgClosed_of_denseRange
