/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.LaurentDiscrete
public import Ladic.CompleteValuationHenselian
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Algebra.Valued.NormedValued

@[expose] public section

/-! The Laurent equation field is complete for its constructed
valuation, and its discrete valuation ring is Henselian. -/

namespace Ree.LaurentTower

open MonoidWithZeroHom
open scoped Topology WithZero

noncomputable instance valued (n : ℕ) : Valued (Extension n) (valuationRing n).ValueGroup :=
  Valued.mk' (valuation n)

instance valueGroup_mulArchimedean (n : ℕ) : MulArchimedean (valuationRing n).ValueGroup where
  arch γ δ hδ := by
    by_cases hγ : γ = 0
    · exact ⟨0, by simp [hγ]⟩
    obtain ⟨x, hx⟩ := (valuationRing n).valuation_surjective γ
    obtain ⟨y, hy⟩ := (valuationRing n).valuation_surjective δ
    change valuation n x = γ at hx
    change valuation n y = δ at hy
    have hx₀ : x ≠ 0 := by intro he; apply hγ; rw [← hx, he, map_zero]
    have hy₀ : y ≠ 0 := by
      intro he
      rw [← hy, he, map_zero] at hδ
      exact not_lt_of_ge zero_le hδ
    obtain ⟨k, hk⟩ := valuation_exists_fullPole_zpow n x hx₀
    obtain ⟨l, hl⟩ := valuation_exists_fullPole_zpow n y hy₀
    have hlpos : 0 < l := (zpow_right_strictMono₀ (fullPole_value_gt_one n)).lt_iff_lt.mp
      (by simpa only [zpow_zero, ← hl, hy] using hδ)
    refine ⟨k.natAbs, ?_⟩
    rw [← hx, hk, ← hy, hl, ← zpow_natCast, ← zpow_mul]
    apply (zpow_right_strictMono₀ (fullPole_value_gt_one n)).monotone
    have hkabs := Int.le_natAbs (a := k)
    nlinarith [Int.natCast_nonneg k.natAbs]

theorem parameter_ne_zero (n : ℕ) : parameter n ≠ 0 := by
  rw [← quotient_inverse]
  apply inv_ne_zero
  intro he
  have hh := base_quotient_gt_one n
  rw [he, map_zero] at hh
  exact not_lt_of_ge zero_le hh

theorem valuation_base_cofinal (n : ℕ) (γ : (valuationRing n).ValueGroup) (hγ : γ ≠ 0) :
    ∃ a : Base n, a ≠ 0 ∧ valuation n (algebraMap (Base n) (Extension n) a) < γ := by
  have hd : 0 < q n ^ 3 * (q n - 1) :=
    Nat.mul_pos (pow_pos (q_pos n) _) (Nat.sub_pos_of_lt (q_gt_one n))
  have hp : valuation n (algebraMap (Base n) (Extension n) (parameter n)) < 1 := by
    rw [parameter_uniformizer_power]
    exact pow_lt_one₀ zero_le (uniformizer_value_lt_one n) hd.ne'
  obtain ⟨k, hk⟩ := exists_pow_lt₀ hp (Units.mk0 γ hγ)
  refine ⟨parameter n ^ k, pow_ne_zero _ (parameter_ne_zero n), ?_⟩
  simpa only [map_pow, Units.val_mk0] using hk

theorem algebraMap_continuous (n : ℕ) :
    Continuous (algebraMap (Base n) (Extension n)) := by
  apply continuous_of_continuousAt_zero
  rw [ContinuousAt, map_zero]
  refine ((Valued.hasBasis_nhds_zero (Base n) ℤᵐ⁰).tendsto_iff
    (Valued.hasBasis_nhds_zero (Extension n) (valuationRing n).ValueGroup)).mpr ?_
  intro γ _
  obtain ⟨a, ha, hva⟩ := valuation_base_cofinal n (ValueGroup₀.embedding γ.val) (by simp)
  let δ := Units.mk0 ((baseValuation n).restrict a)
    ((baseValuation n).restrict.ne_zero_iff.mpr ha)
  refine ⟨δ, trivial, ?_⟩
  intro b hb
  change (baseValuation n).restrict b < (baseValuation n).restrict a at hb
  rw [Valuation.restrict_lt_iff] at hb
  change (valuation n).restrict _ < γ.val
  rw [Valuation.restrict_lt_iff_lt_embedding]
  exact ((Valuation.HasExtension.val_map_lt_iff (baseValuation n) (valuation n) b a).mpr hb).trans hva

noncomputable instance extension_continuousSMul (n : ℕ) : ContinuousSMul (Base n) (Extension n) :=
  continuousSMul_of_algebraMap _ _ (algebraMap_continuous n)

@[implicit_reducible] noncomputable def base_rankOne (n : ℕ) : (baseValuation n).RankOne where
  hom' := (WithZeroMulInt.toNNReal (show (2 : NNReal) ≠ 0 by norm_num)).comp ValueGroup₀.embedding
  strictMono' := (WithZeroMulInt.toNNReal_strictMono (by norm_num : (1 : NNReal) < 2)).comp
    ValueGroup₀.embedding_strictMono
  exists_val_nontrivial := ⟨quotient n, ne_of_gt (zero_lt_one.trans (base_quotient_gt_one n)),
    ne_of_gt (base_quotient_gt_one n)⟩

instance extension_complete (n : ℕ) : CompleteSpace (Extension n) := by
  letI : (Valued.v : Valuation (Base n) ℤᵐ⁰).RankOne := base_rankOne n
  letI := Valued.toNontriviallyNormedField (Base n) ℤᵐ⁰
  exact FiniteDimensional.complete (Base n) (Extension n)

instance valuationRing_henselian (n : ℕ) : HenselianLocalRing (valuationRing n) := by
  letI : (Valued.v : Valuation (Extension n) (valuationRing n).ValueGroup).IsRankOneDiscrete :=
    valuation_discrete n
  rw [← valuation_valuationSubring_eq]
  exact Ladic.henselian_valuationSubring_of_complete (Extension n) (valuationRing n).ValueGroup

end Ree.LaurentTower
