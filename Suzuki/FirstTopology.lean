/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.FirstResidue
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.Valued.NormedValued
import Mathlib.RingTheory.Valuation.Discrete.RankOne

/-! Completeness of the first extension for its constructed valuation.
The base inclusion is continuous, so finite-dimensional completeness applies.
-/

namespace Suzuki

open scoped Topology
open MonoidWithZeroHom

variable (k : Type*) [Field k] [CharP k 2] (n : ℕ)

noncomputable instance firstValued : Valued (FirstExtension k n) (firstValuationRing k n).ValueGroup :=
  Valued.mk' (firstValuation k n)

instance firstValuationRing_topological : IsTopologicalRing (firstValuationRing k n) :=
  (firstValuationRing k n).toSubring.instIsTopologicalRing

instance firstValuationRing_uniformAdd : IsUniformAddGroup (firstValuationRing k n) :=
  (firstValuationRing k n).toSubring.toAddSubgroup.isUniformAddGroup

theorem firstValuation_base_cofinal (γ : (firstValuationRing k n).ValueGroup) (hγ : γ ≠ 0) :
    ∃ a : LaurentSeries k, a ≠ 0 ∧
      firstValuation k n (algebraMap (LaurentSeries k) (FirstExtension k n) a) < γ := by
  obtain ⟨x, hx⟩ := (firstValuationRing k n).valuation_surjective γ
  change firstValuation k n x = γ at hx
  have hx₀ : x ≠ 0 := by intro h; apply hγ; rw [← hx, h, map_zero]
  obtain ⟨m, hm⟩ := firstValuation_exists_R_zpow k n x hx₀
  refine ⟨localParameter k ^ (m.natAbs + 1), pow_ne_zero _ (localParameter_ne_zero k), ?_⟩
  rw [map_pow, map_pow, firstValuation_parameter_uniformizer_pow,
    firstValuation_uniformizer_value, inv_pow, inv_pow, ← pow_mul, ← zpow_natCast, ← zpow_neg, ← hx, hm]
  apply zpow_right_strictMono₀ (firstValuation_R_gt_one k n)
  have hq : (1 : ℤ) ≤ q n := by have := q_gt_one n; omega
  have hm' : -(m.natAbs : ℤ) ≤ m := by
    have hh := (Int.le_natAbs (a := -m))
    simp only [Int.natAbs_neg] at hh
    omega
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  nlinarith [Int.natCast_nonneg m.natAbs]

theorem firstAlgebraMap_continuous :
    Continuous (algebraMap (LaurentSeries k) (FirstExtension k n)) := by
  apply continuous_of_continuousAt_zero
  rw [ContinuousAt, map_zero]
  refine ((Valued.hasBasis_nhds_zero (LaurentSeries k) (WithZero (Multiplicative ℤ))).tendsto_iff
    (Valued.hasBasis_nhds_zero (FirstExtension k n) (firstValuationRing k n).ValueGroup)).mpr ?_
  intro γ _
  obtain ⟨a, ha, hva⟩ := firstValuation_base_cofinal k n (ValueGroup₀.embedding γ.val)
    (by simp)
  let δ := Units.mk0
    ((Valued.v : Valuation (LaurentSeries k) (WithZero (Multiplicative ℤ))).restrict a)
    ((Valued.v.restrict.ne_zero_iff).mpr ha)
  refine ⟨δ, trivial, ?_⟩
  intro b hb
  change Valued.v.restrict b < Valued.v.restrict a at hb
  rw [Valuation.restrict_lt_iff] at hb
  change (firstValuation k n).restrict _ < γ.val
  rw [Valuation.restrict_lt_iff_lt_embedding]
  exact lt_trans ((Valuation.HasExtension.val_map_lt_iff Valued.v (firstValuation k n) b a).mpr hb) hva

noncomputable instance firstExtension_continuousSMul : ContinuousSMul (LaurentSeries k) (FirstExtension k n) :=
  continuousSMul_of_algebraMap _ _ (firstAlgebraMap_continuous k n)

omit [CharP k 2] in
@[implicit_reducible]
noncomputable def localValuation_rankOne :
    (Valued.v : Valuation (LaurentSeries k) (WithZero (Multiplicative ℤ))).RankOne where
  hom' := (WithZeroMulInt.toNNReal (show (2 : NNReal) ≠ 0 by norm_num)).comp ValueGroup₀.embedding
  strictMono' := (WithZeroMulInt.toNNReal_strictMono (by norm_num : (1 : NNReal) < 2)).comp
    ValueGroup₀.embedding_strictMono
  exists_val_nontrivial := ⟨localS k, by rw [localS_valuation]; simp,
    by rw [localS_valuation]; simp⟩

instance firstExtension_complete : CompleteSpace (FirstExtension k n) := by
  letI := localValuation_rankOne k
  letI := Valued.toNontriviallyNormedField (LaurentSeries k) (WithZero (Multiplicative ℤ))
  exact FiniteDimensional.complete (LaurentSeries k) (FirstExtension k n)

omit [CharP k 2] in
theorem firstValuationRing_isClosed : IsClosed (firstValuationRing k n : Set (FirstExtension k n)) := by
  have hh := Valued.isClosed_valuationSubring (FirstExtension k n)
  simpa only [show Valued.v = firstValuation k n from rfl, firstValuation_valuationSubring_eq] using hh

instance firstValuationRing_complete : CompleteSpace (firstValuationRing k n) :=
  (firstValuationRing_isClosed k n).isComplete.completeSpace_coe

end Suzuki
