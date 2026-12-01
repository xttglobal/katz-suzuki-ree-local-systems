/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.AdditivePolynomial
import Suzuki.FirstCenterChart
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.FieldTheory.Galois.Basic

/-! A constructed splitting field for the additive equation, with a chosen
root, finite constants, and the fact that any one root generates the field.
-/

namespace Suzuki

open Polynomial IntermediateField

theorem fixed_q_mem_constants {K : Type*} [Field K] (n : ℕ) (c : SuzukiField n →+* K)
    (x : K) (hx : x ^ q n = x) : ∃ a : SuzukiField n, c a = x := by
  classical
  let f : (SuzukiField n)[X] := X ^ q n - X
  have hf : f.Splits := by
    simpa only [field_card] using (Polynomial.splits_X_pow_nat_card_sub_X (K := SuzukiField n))
  have hne : f ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero _ (q_gt_one n)
  have hm : x ∈ (f.map c).roots := by
    apply (mem_roots ((Polynomial.map_ne_zero_iff c.injective).mpr hne)).mpr
    simpa [f, Polynomial.IsRoot] using sub_eq_zero.mpr hx
  rw [hf.roots_map_of_injective c.injective] at hm
  obtain ⟨a, _, ha⟩ := Multiset.mem_map.mp hm
  exact ⟨a, ha⟩

variable (K : Type*) [Field K] [CharP K 2] (n : ℕ) (b : K)

noncomputable abbrev AdditiveSplittingField := (additiveTowerPolynomial n b).SplittingField

theorem additiveSplitting_exists_root :
    ∃ Z : AdditiveSplittingField K n b,
      Z ^ q n + Z = algebraMap K (AdditiveSplittingField K n b) b := by
  obtain ⟨Z, hZ⟩ := (SplittingField.splits (additiveTowerPolynomial n b)).exists_eval_eq_zero
    (degree_ne_of_natDegree_ne (by rw [natDegree_map, additiveTowerPolynomial_natDegree]; exact (q_gt_one n).ne_zero))
  refine ⟨Z, ?_⟩
  rw [additiveTowerPolynomial_map, additiveTowerPolynomial_eval] at hZ
  exact CharTwo.add_eq_zero.mp hZ

noncomputable def additiveSplittingRoot : AdditiveSplittingField K n b :=
  (additiveSplitting_exists_root K n b).choose

theorem additiveSplittingRoot_equation :
    additiveSplittingRoot K n b ^ q n + additiveSplittingRoot K n b =
      algebraMap K (AdditiveSplittingField K n b) b :=
  (additiveSplitting_exists_root K n b).choose_spec

noncomputable def additiveSplittingConstants (c : SuzukiField n →+* K) :
    SuzukiField n →+* AdditiveSplittingField K n b := (algebraMap K _).comp c

theorem additiveSplitting_root_difference (c : SuzukiField n →+* K)
    (x : AdditiveSplittingField K n b)
    (hx : x ^ q n + x = algebraMap K (AdditiveSplittingField K n b) b) :
    ∃ a : SuzukiField n, x = additiveSplittingRoot K n b + additiveSplittingConstants K n b c a := by
  have he : (x - additiveSplittingRoot K n b) ^ q n = x - additiveSplittingRoot K n b := by
    apply CharTwo.add_eq_zero.mp
    rw [CharTwo.sub_eq_add, add_pow_q]
    have hZ := additiveSplittingRoot_equation K n b
    calc
      _ = (x ^ q n + x) + (additiveSplittingRoot K n b ^ q n + additiveSplittingRoot K n b) := by ring
      _ = 0 := by rw [hx, hZ, CharTwo.add_self_eq_zero]
  obtain ⟨a, ha⟩ := fixed_q_mem_constants n (additiveSplittingConstants K n b c) _ he
  exact ⟨a, by rw [ha]; ring⟩

theorem additiveSplittingRoot_adjoin (c : SuzukiField n →+* K) :
    IntermediateField.adjoin K {additiveSplittingRoot K n b} = ⊤ := by
  have hall : IntermediateField.adjoin K
      ((additiveTowerPolynomial n b).rootSet (AdditiveSplittingField K n b)) = ⊤ :=
    (isSplittingField_iff_intermediateField.mp (inferInstance :
      (additiveTowerPolynomial n b).IsSplittingField K (AdditiveSplittingField K n b))).2
  apply top_unique
  rw [← hall, IntermediateField.adjoin_le_iff]
  intro x hx
  have hx' := Polynomial.aeval_eq_zero_of_mem_rootSet hx
  rw [additiveTowerPolynomial_aeval] at hx'
  obtain ⟨a, rfl⟩ := additiveSplitting_root_difference K n b c x (CharTwo.add_eq_zero.mp hx')
  exact IntermediateField.add_mem _ (IntermediateField.subset_adjoin _ _ (Set.mem_singleton _))
    (IntermediateField.algebraMap_mem _ (c a))

instance additiveSplitting_isGalois : IsGalois K (AdditiveSplittingField K n b) :=
  IsGalois.of_separable_splitting_field (additiveTowerPolynomial_separable n b)

theorem additiveSplitting_automorphism_difference (c : SuzukiField n →+* K)
    (σ : AdditiveSplittingField K n b ≃ₐ[K] AdditiveSplittingField K n b) :
    ∃ a : SuzukiField n, σ (additiveSplittingRoot K n b) =
      additiveSplittingRoot K n b + additiveSplittingConstants K n b c a := by
  apply additiveSplitting_root_difference K n b c
  rw [← map_pow, ← map_add, additiveSplittingRoot_equation, AlgEquiv.commutes]

end Suzuki
