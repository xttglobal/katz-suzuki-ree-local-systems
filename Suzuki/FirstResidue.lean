/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.FirstDiscrete

/-! The residue field of the first extension is the original coefficient
field. Every integral element is congruent to a unique constant.
-/

namespace Suzuki

variable (k : Type*) [Field k] [CharP k 2] (n : ℕ)

def firstBasisZero : Fin (firstPowerBasis k n).dim :=
  ⟨0, (firstPowerBasis_dim k n).symm ▸ lt_trans Nat.zero_lt_one (q_gt_one n)⟩

theorem firstBasisTerm_positive_lt_one (x : FirstExtension k n)
    (hx : firstValuation k n x ≤ 1) (i : Fin (firstPowerBasis k n).dim)
    (hi : i ≠ firstBasisZero k n) :
    firstValuation k n (firstBasisTerm k n x i) < 1 := by
  refine lt_of_le_of_ne ((firstBasisTerm_value_le k n x i).trans hx) ?_
  by_cases hc : firstBasisCoefficient k n x i = 0
  · simp [firstBasisTerm, hc]
  · rw [firstBasisTerm_value k n x i hc]
    intro heq
    have hexp : firstBasisExponent k n x i = 0 :=
      (zpow_right_strictMono₀ (firstValuation_R_gt_one k n)).injective (heq.trans (zpow_zero _).symm)
    have hmod := congrArg (fun z : ℤ => z % (q n : ℤ)) hexp
    simp only [firstBasisExponent, Int.sub_mul_emod_self_left, Int.zero_emod] at hmod
    have hil : i.val < q n := (firstPowerBasis_dim k n) ▸ i.isLt
    rw [Int.emod_eq_of_lt (by omega) (by omega)] at hmod
    exact hi (Fin.ext (by simpa [firstBasisZero] using hmod))

theorem firstValuation_residue_exists (x : FirstExtension k n)
    (hx : firstValuation k n x ≤ 1) :
    ∃ a : k, firstValuation k n (x - firstIntegralMap k n (PowerSeries.C a)) < 1 := by
  classical
  let j := firstBasisZero k n
  have ht : firstBasisTerm k n x j =
      algebraMap (LaurentSeries k) (FirstExtension k n) (firstBasisCoefficient k n x j) := by
    simp [firstBasisTerm, j, firstBasisZero]
  have hc : Valued.v (firstBasisCoefficient k n x j) ≤ (1 : WithZero (Multiplicative ℤ)) := by
    apply (firstValuation_base_le_one_iff k n _).mp
    rw [← ht]
    exact (firstBasisTerm_value_le k n x j).trans hx
  obtain ⟨p, hp⟩ := (LaurentSeries.val_le_one_iff_eq_coe k _).mp hc
  change seriesInclusion k p = firstBasisCoefficient k n x j at hp
  have ht' : firstBasisTerm k n x j = firstIntegralMap k n p := by
    rw [ht, ← hp]
    rfl
  refine ⟨PowerSeries.constantCoeff p, ?_⟩
  have hsmall : firstValuation k n
      (firstBasisTerm k n x j - firstIntegralMap k n (PowerSeries.C (PowerSeries.constantCoeff p))) < 1 := by
    rw [ht', ← map_sub]
    apply firstValuation_integral_nonunit
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp
  have hrest : firstValuation k n (∑ i ∈ Finset.univ.erase j, firstBasisTerm k n x i) < 1 := by
    apply (firstValuation k n).map_sum_lt one_ne_zero
    intro i hi
    exact firstBasisTerm_positive_lt_one k n x hx i (Finset.mem_erase.mp hi).1
  have heq := Finset.sum_erase_add Finset.univ (fun i => firstBasisTerm k n x i) (Finset.mem_univ j)
  rw [firstBasis_sum] at heq
  conv_lhs => rw [← heq]
  rw [add_sub_assoc]
  exact (firstValuation k n).map_add_lt hrest hsmall

noncomputable def firstConstantIntegralMap : k →+* firstValuationRing k n :=
  (firstIntegralLift k n).comp PowerSeries.C

noncomputable def firstResidueMap : k →+* IsLocalRing.ResidueField (firstValuationRing k n) :=
  (IsLocalRing.residue (firstValuationRing k n)).comp (firstConstantIntegralMap k n)

theorem firstResidueMap_surjective : Function.Surjective (firstResidueMap k n) := by
  intro z
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective z
  obtain ⟨a, ha⟩ := firstValuation_residue_exists k n x ((firstValuationRing k n).valuation_le_one x)
  refine ⟨a, ?_⟩
  change IsLocalRing.residue (firstValuationRing k n) (firstConstantIntegralMap k n a) =
    IsLocalRing.residue (firstValuationRing k n) x
  symm
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]
  exact ((firstValuationRing k n).valuation_lt_one_iff _).mpr ha

noncomputable def firstResidueEquiv : k ≃+* IsLocalRing.ResidueField (firstValuationRing k n) :=
  RingEquiv.ofBijective (firstResidueMap k n)
    ⟨(firstResidueMap k n).injective, firstResidueMap_surjective k n⟩

end Suzuki
