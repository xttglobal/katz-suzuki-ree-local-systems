/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.SecondValueBasis

/-! Discreteness of the second valuation, with an explicit uniformizer
and the full q² ramification of the base parameter.
-/

namespace Suzuki

variable (k : Type*) [Field k] [CharP k 2] (n : ℕ)

noncomputable def secondValueGenerator : (secondValuationRing k n).ValueGroupˣ :=
  Units.mk0 (secondValuation k n (secondUniformizer k n))
    ((map_ne_zero _).mpr (secondUniformizer_ne_zero k n))

theorem secondValueGenerator_lt_one : secondValueGenerator k n < 1 := secondValuation_uniformizer_lt_one k n

theorem secondValueGenerator_zpowers_eq_top (c : SuzukiField n →+* k) :
    Subgroup.zpowers (secondValueGenerator k n) = ⊤ := by
  ext γ
  simp only [Subgroup.mem_top, iff_true]
  obtain ⟨x, hx⟩ := (secondValuationRing k n).valuation_surjective (γ : (secondValuationRing k n).ValueGroup)
  change secondValuation k n x = γ at hx
  have hx₀ : x ≠ 0 := by intro h; exact γ.ne_zero (hx.symm.trans (by rw [h, map_zero]))
  obtain ⟨m, hm⟩ := secondValuation_exists_uniformizer_zpow k n c x hx₀
  refine Subgroup.mem_zpowers_iff.mpr ⟨m, ?_⟩
  apply Units.ext
  rw [Units.val_zpow_eq_zpow_val]
  exact hm.symm.trans hx

omit [CharP k 2] in
theorem secondValuation_valueGroup_eq_top :
    MonoidWithZeroHom.valueGroup (.ofClass (secondValuation k n)) = ⊤ := by
  ext γ
  simp only [Subgroup.mem_top, iff_true]
  apply MonoidWithZeroHom.mem_valueGroup
  exact (secondValuationRing k n).valuation_surjective γ

theorem secondValuation_discrete (c : SuzukiField n →+* k) : (secondValuation k n).IsRankOneDiscrete where
  exists_generator_lt_one' := ⟨secondValueGenerator k n,
    (secondValueGenerator_zpowers_eq_top k n c).trans (secondValuation_valueGroup_eq_top k n).symm,
    secondValueGenerator_lt_one k n⟩

theorem secondUniformizer_isUniformizer [(secondValuation k n).IsRankOneDiscrete] (c : SuzukiField n →+* k) :
    (secondValuation k n).IsUniformizer (secondUniformizer k n) := by
  have hh := LinearOrderedCommGroup.Subgroup.genLTOne_unique_of_zpowers_eq (secondValueGenerator_lt_one k n)
    (Valuation.IsRankOneDiscrete.generator_lt_one (secondValuation k n))
    ((secondValueGenerator_zpowers_eq_top k n c).trans
      ((Valuation.IsRankOneDiscrete.generator_zpowers_eq_valueGroup (secondValuation k n)).trans
        (secondValuation_valueGroup_eq_top k n)).symm)
  exact congrArg Units.val hh

omit [CharP k 2] in
theorem secondValuation_valuationSubring_eq :
    (secondValuation k n).valuationSubring = secondValuationRing k n :=
  (secondValuationRing k n).valuationSubring_valuation

theorem secondValuationRing_discrete (c : SuzukiField n →+* k) : IsDiscreteValuationRing (secondValuationRing k n) := by
  letI := secondValuation_discrete k n c
  rw [← secondValuation_valuationSubring_eq]
  infer_instance

theorem secondValuation_first_uniformizer_pow :
    secondValuation k n (algebraMap (FirstExtension k n) (SecondExtension k n) (firstUniformizer k n)) =
      secondValuation k n (secondUniformizer k n) ^ q n := by
  rw [secondValuation_uniformizer_pow, secondR, firstR, map_inv₀, map_inv₀, inv_inv]

theorem secondValuation_parameter_uniformizer_pow :
    secondValuation k n (algebraMap (LaurentSeries k) (SecondExtension k n) (localParameter k)) =
      secondValuation k n (secondUniformizer k n) ^ (q n ^ 2) := by
  have hu : localParameter k = (localS k)⁻¹ := by rw [localS, inv_inv]
  have hh := congrArg (fun x : LaurentSeries k =>
    secondValuation k n (algebraMap (LaurentSeries k) (SecondExtension k n) x)) hu
  simp only [map_inv₀] at hh
  calc
    _ = (secondValuation k n (secondS k n))⁻¹ := hh
    _ = _ := by
      rw [← secondValuation_R_pow, ← inv_pow, ← secondValuation_uniformizer_pow, ← pow_mul, pow_two]

instance geometricSecondValuation_discrete : (secondValuation GeometricConstants n).IsRankOneDiscrete :=
  secondValuation_discrete GeometricConstants n (geometricFiniteEmbedding n)

instance geometricSecondValuationRing_discrete : IsDiscreteValuationRing (secondValuationRing GeometricConstants n) :=
  secondValuationRing_discrete GeometricConstants n (geometricFiniteEmbedding n)

theorem geometricSecondUniformizer_isUniformizer :
    (secondValuation GeometricConstants n).IsUniformizer (secondUniformizer GeometricConstants n) :=
  secondUniformizer_isUniformizer GeometricConstants n (geometricFiniteEmbedding n)

end Suzuki
