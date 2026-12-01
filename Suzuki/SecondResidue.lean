/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.SecondDiscrete
import Suzuki.FirstResidue

/-! The quotient residue field of the second extension is k. The
uniformizer basis shows that every integral element is congruent to an
integral coefficient in the first field, whose residue is already known.
-/

namespace Suzuki

variable (k : Type*) [Field k] [CharP k 2] (n : ℕ)

def secondBasisZero : Fin (q n) := ⟨0, by have := q_gt_one n; omega⟩

theorem secondBasisTerm_positive_lt_one (c : SuzukiField n →+* k) (x : SecondExtension k n)
    (hx : secondValuation k n x ≤ 1) (i : Fin (q n)) (hi : i ≠ secondBasisZero n) :
    secondValuation k n (secondLinearTerm k n (secondBasisCoefficient k n c x) i) < 1 := by
  refine lt_of_le_of_ne ((secondBasisTerm_value_le k n c x i).trans hx) ?_
  by_cases hc : secondBasisCoefficient k n c x i = 0
  · simp [secondLinearTerm, hc]
  · rw [secondLinearTerm_value k n _ i hc]
    intro heq
    have he : secondLinearExponent k n (secondBasisCoefficient k n c x) i = 0 :=
      (zpow_right_strictAnti₀ ((secondValuation k n).pos_iff.mpr (secondUniformizer_ne_zero k n))
        (secondValuation_uniformizer_lt_one k n)).injective (heq.trans (zpow_zero _).symm)
    have hmod := congrArg (fun z : ℤ => z % (q n : ℤ)) he
    simp only [secondLinearExponent, Int.sub_mul_emod_self_left, Int.zero_emod] at hmod
    rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast i.isLt)] at hmod
    exact hi (Fin.ext (by simpa [secondBasisZero] using hmod))

theorem secondValuation_residue_exists (c : SuzukiField n →+* k) (x : SecondExtension k n)
    (hx : secondValuation k n x ≤ 1) :
    ∃ a : k, secondValuation k n (x - algebraMap k (SecondExtension k n) a) < 1 := by
  classical
  let j := secondBasisZero n
  let f := secondBasisCoefficient k n c x
  have ht : secondLinearTerm k n f j = algebraMap (FirstExtension k n) (SecondExtension k n) (f j) := by
    simp [secondLinearTerm, j, secondBasisZero]
  have hc : firstValuation k n (f j) ≤ 1 := by
    apply (Valuation.HasExtension.val_map_le_one_iff (firstValuation k n) (secondValuation k n) _).mp
    rw [← ht]
    exact (secondBasisTerm_value_le k n c x j).trans hx
  obtain ⟨a, ha⟩ := firstValuation_residue_exists k n (f j) hc
  refine ⟨a, ?_⟩
  have hsmall : secondValuation k n (secondLinearTerm k n f j - algebraMap k (SecondExtension k n) a) < 1 := by
    rw [ht]
    change secondValuation k n (algebraMap (FirstExtension k n) (SecondExtension k n) (f j) -
      algebraMap (FirstExtension k n) (SecondExtension k n) (firstIntegralMap k n (PowerSeries.C a))) < 1
    rw [← map_sub]
    exact (Valuation.HasExtension.val_map_lt_one_iff (firstValuation k n) (secondValuation k n) _).mpr ha
  have hrest : secondValuation k n (∑ i ∈ Finset.univ.erase j, secondLinearTerm k n f i) < 1 := by
    apply (secondValuation k n).map_sum_lt one_ne_zero
    intro i hi
    exact secondBasisTerm_positive_lt_one k n c x hx i (Finset.mem_erase.mp hi).1
  have heq := Finset.sum_erase_add Finset.univ (fun i => secondLinearTerm k n f i) (Finset.mem_univ j)
  change _ + _ = ∑ i, secondLinearTerm k n (secondBasisCoefficient k n c x) i at heq
  rw [secondBasis_sum] at heq
  conv_lhs => rw [← heq]
  rw [add_sub_assoc]
  exact (secondValuation k n).map_add_lt hrest hsmall

noncomputable def secondConstantIntegralMap : k →+* secondValuationRing k n :=
  (extensionIntegralLift (firstValuationRing k n) (SecondExtension k n)).comp (firstConstantIntegralMap k n)

noncomputable def secondResidueMap : k →+* IsLocalRing.ResidueField (secondValuationRing k n) :=
  (IsLocalRing.residue (secondValuationRing k n)).comp (secondConstantIntegralMap k n)

theorem secondResidueMap_surjective (c : SuzukiField n →+* k) : Function.Surjective (secondResidueMap k n) := by
  intro z
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective z
  obtain ⟨a, ha⟩ := secondValuation_residue_exists k n c x ((secondValuationRing k n).valuation_le_one x)
  refine ⟨a, ?_⟩
  change IsLocalRing.residue (secondValuationRing k n) (secondConstantIntegralMap k n a) =
    IsLocalRing.residue (secondValuationRing k n) x
  symm
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]
  exact ((secondValuationRing k n).valuation_lt_one_iff _).mpr ha

noncomputable def secondResidueEquiv (c : SuzukiField n →+* k) : k ≃+* IsLocalRing.ResidueField (secondValuationRing k n) :=
  RingEquiv.ofBijective (secondResidueMap k n) ⟨(secondResidueMap k n).injective, secondResidueMap_surjective k n c⟩

end Suzuki
