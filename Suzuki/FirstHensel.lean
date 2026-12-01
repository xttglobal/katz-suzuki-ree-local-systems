/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.FirstTopology
import Suzuki.AdicHensel
import Mathlib.RingTheory.AdicCompletion.Topology
import Mathlib.RingTheory.Henselian

/-! Adic completeness and Hensel lifting in the first ramified extension.
No completeness or Henselian hypothesis on this extension is assumed.
-/

namespace Suzuki

open scoped Topology
open IsLocalRing MonoidWithZeroHom

variable (k : Type*) [Field k] [CharP k 2] (n : ℕ)

omit [CharP k 2] in
theorem firstValuation_integers : (firstValuation k n).Integers (firstValuationRing k n) where
  hom_inj := Subtype.val_injective
  map_le_one := (firstValuationRing k n).valuation_le_one
  exists_of_le_one x hr := ⟨⟨x, ((firstValuationRing k n).valuation_le_one_iff x).mp hr⟩, rfl⟩

noncomputable def firstUniformizerIntegral : firstValuationRing k n :=
  ⟨firstUniformizer k n, ((firstValuationRing k n).valuation_le_one_iff _).mp
    (firstValuation_uniformizer_lt_one k n).le⟩

theorem firstMaximalIdeal_eq_span : maximalIdeal (firstValuationRing k n) =
    Ideal.span {firstUniformizerIntegral k n} := by
  ext x
  rw [(firstValuationRing k n).valuation_lt_one_iff, Ideal.mem_span_singleton,
    (firstValuation_integers k n).dvd_iff_le]
  change firstValuation k n x < 1 ↔ firstValuation k n x ≤ firstValuation k n (firstUniformizer k n)
  constructor
  · intro hx
    by_cases hx₀ : (x : FirstExtension k n) = 0
    · simp [hx₀]
    · obtain ⟨m, hm⟩ := firstValuation_exists_R_zpow k n x hx₀
      have hmneg : m < 0 := (zpow_right_strictMono₀ (firstValuation_R_gt_one k n)).lt_iff_lt.mp
        (by simpa only [zpow_zero, ← hm] using hx)
      rw [hm, firstValuation_uniformizer_value, ← zpow_neg_one]
      exact (zpow_right_strictMono₀ (firstValuation_R_gt_one k n)).monotone (by omega)
  · exact fun hx => hx.trans_lt (firstValuation_uniformizer_lt_one k n)

theorem firstMaximalIdeal_pow_mem (m : ℕ) (x : firstValuationRing k n) :
    x ∈ maximalIdeal (firstValuationRing k n) ^ m ↔
      firstValuation k n x ≤ firstValuation k n (firstUniformizer k n) ^ m := by
  rw [firstMaximalIdeal_eq_span, Ideal.span_singleton_pow, Ideal.mem_span_singleton,
    (firstValuation_integers k n).dvd_iff_le]
  change _ ≤ firstValuation k n (firstUniformizer k n ^ m) ↔ _
  rw [map_pow]
  rfl

theorem firstUniformizer_powers_cofinal (γ : (firstValuationRing k n).ValueGroup) (hγ : γ ≠ 0) :
    ∃ m : ℕ, firstValuation k n (firstUniformizer k n) ^ m < γ := by
  obtain ⟨x, hx⟩ := (firstValuationRing k n).valuation_surjective γ
  change firstValuation k n x = γ at hx
  have hx₀ : x ≠ 0 := by intro h; apply hγ; rw [← hx, h, map_zero]
  obtain ⟨m, hm⟩ := firstValuation_exists_R_zpow k n x hx₀
  refine ⟨m.natAbs + 1, ?_⟩
  rw [firstValuation_uniformizer_value, inv_pow, ← zpow_natCast, ← zpow_neg, ← hx, hm]
  apply zpow_right_strictMono₀ (firstValuation_R_gt_one k n)
  have hh := (Int.le_natAbs (a := -m))
  simp only [Int.natAbs_neg] at hh
  omega

theorem firstValuationRing_isAdic : IsAdic (maximalIdeal (firstValuationRing k n)) := by
  rw [isAdic_iff]
  constructor
  · intro m
    have heq : ((maximalIdeal (firstValuationRing k n) ^ m : Ideal (firstValuationRing k n)) : Set (firstValuationRing k n)) =
        (fun x : firstValuationRing k n => (x : FirstExtension k n)) ⁻¹'
          {x | (firstValuation k n).restrict x ≤ (firstValuation k n).restrict (firstUniformizer k n ^ m)} := by
      ext x
      change x ∈ maximalIdeal (firstValuationRing k n) ^ m ↔
        (firstValuation k n).restrict x ≤ (firstValuation k n).restrict (firstUniformizer k n ^ m)
      rw [Valuation.restrict_le_iff, map_pow, firstMaximalIdeal_pow_mem]
    rw [heq]
    exact (Valued.isOpen_closedBall (FirstExtension k n)
      ((firstValuation k n).restrict.ne_zero_iff.mpr (pow_ne_zero _ (firstUniformizer_ne_zero k n)))).preimage
        continuous_subtype_val
  · intro s hs
    have hb := (Valued.hasBasis_nhds_zero (FirstExtension k n) (firstValuationRing k n).ValueGroup).comap
      (fun x : firstValuationRing k n => (x : FirstExtension k n))
    have hn : 𝓝 (0 : firstValuationRing k n) =
        Filter.comap (fun x : firstValuationRing k n => (x : FirstExtension k n)) (𝓝 0) :=
      nhds_subtype_eq_comap
    rw [← hn] at hb
    obtain ⟨γ, _, hγ⟩ := hb.mem_iff.mp hs
    obtain ⟨m, hm⟩ := firstUniformizer_powers_cofinal k n (ValueGroup₀.embedding γ.val) (by simp)
    refine ⟨m, fun x hx => hγ ?_⟩
    change (firstValuation k n).restrict x < γ.val
    rw [Valuation.restrict_lt_iff_lt_embedding]
    exact ((firstMaximalIdeal_pow_mem k n m x).mp hx).trans_lt hm

instance firstValuationRing_adicComplete :
    IsAdicComplete (maximalIdeal (firstValuationRing k n)) (firstValuationRing k n) :=
  (firstValuationRing_isAdic k n).isAdicComplete_iff.mpr ⟨inferInstance, inferInstance⟩

instance firstValuationRing_henselian : HenselianLocalRing (firstValuationRing k n) where
  is_henselian f hf a₀ h₀ hd := HenselianRing.is_henselian f hf a₀ h₀
    (hd.map (Ideal.Quotient.mk (maximalIdeal (firstValuationRing k n))))

theorem first_hensel (f : Polynomial (firstValuationRing k n)) (a₀ : firstValuationRing k n)
    (hf : firstValuation k n ((f.eval a₀ : firstValuationRing k n) : FirstExtension k n) < 1)
    (hd : firstValuation k n ((f.derivative.eval a₀ : firstValuationRing k n) : FirstExtension k n) = 1) :
    ∃ a : firstValuationRing k n, f.IsRoot a ∧ firstValuation k n (a - a₀) < 1 := by
  obtain ⟨a, ha, har⟩ := adic_hensel (maximalIdeal (firstValuationRing k n)) f a₀
    (((firstValuationRing k n).valuation_lt_one_iff _).mpr hf)
    ((((firstValuationRing k n).valuation_eq_one_iff _).mpr hd).map (Ideal.Quotient.mk _))
  exact ⟨a, ha, ((firstValuationRing k n).valuation_lt_one_iff _).mp har⟩

end Suzuki
