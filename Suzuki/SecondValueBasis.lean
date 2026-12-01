/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.SecondValuation

/-! Powers of the explicit second uniformizer form a basis over the first
extension. Distinct exponent residues modulo q rule out cancellation and
determine every nonzero value in the second field.
-/

namespace Suzuki

variable (k : Type*) [Field k] [CharP k 2] (n : ℕ)

noncomputable def secondBasePoleExponent (x : FirstExtension k n) : ℤ :=
  if hx : x = 0 then 0 else (secondValuation_first_exists_R_zpow k n x hx).choose

theorem secondValuation_base_pole (x : FirstExtension k n) (hx : x ≠ 0) :
    secondValuation k n (algebraMap (FirstExtension k n) (SecondExtension k n) x) =
      secondValuation k n (secondR k n) ^ secondBasePoleExponent k n x := by
  simp only [secondBasePoleExponent, dif_neg hx]
  exact (secondValuation_first_exists_R_zpow k n x hx).choose_spec

theorem secondValuation_base_uniformizer (x : FirstExtension k n) (hx : x ≠ 0) :
    secondValuation k n (algebraMap (FirstExtension k n) (SecondExtension k n) x) =
      secondValuation k n (secondUniformizer k n) ^ (-(q n : ℤ) * secondBasePoleExponent k n x) := by
  have hR : secondValuation k n (secondR k n) = (secondValuation k n (secondUniformizer k n) ^ q n)⁻¹ := by
    rw [secondValuation_uniformizer_pow, inv_inv]
  rw [secondValuation_base_pole k n x hx, hR, ← zpow_natCast, inv_zpow, ← zpow_neg, ← zpow_mul]
  congr 1
  ring

noncomputable def secondLinearTerm (f : Fin (q n) → FirstExtension k n) (i : Fin (q n)) : SecondExtension k n :=
  algebraMap (FirstExtension k n) (SecondExtension k n) (f i) * secondUniformizer k n ^ i.val

noncomputable def secondLinearExponent (f : Fin (q n) → FirstExtension k n) (i : Fin (q n)) : ℤ :=
  (i.val : ℤ) - (q n : ℤ) * secondBasePoleExponent k n (f i)

theorem secondLinearTerm_value (f : Fin (q n) → FirstExtension k n) (i : Fin (q n)) (hi : f i ≠ 0) :
    secondValuation k n (secondLinearTerm k n f i) =
      secondValuation k n (secondUniformizer k n) ^ secondLinearExponent k n f i := by
  rw [secondLinearTerm, map_mul, map_pow, secondValuation_base_uniformizer k n _ hi,
    ← zpow_natCast, ← zpow_add₀ ((map_ne_zero _).mpr (secondUniformizer_ne_zero k n))]
  congr 1
  unfold secondLinearExponent
  ring

theorem secondLinearExponent_injective (f : Fin (q n) → FirstExtension k n) :
    Function.Injective (secondLinearExponent k n f) := by
  intro i j hij
  have hmod := congrArg (fun z : ℤ => z % (q n : ℤ)) hij
  simp only [secondLinearExponent, Int.sub_mul_emod_self_left] at hmod
  rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast i.isLt),
    Int.emod_eq_of_lt (by omega) (by exact_mod_cast j.isLt)] at hmod
  exact Fin.ext (by omega)

theorem secondLinearTerm_ne_zero (f : Fin (q n) → FirstExtension k n) (i : Fin (q n)) (hi : f i ≠ 0) :
    secondLinearTerm k n f i ≠ 0 :=
  mul_ne_zero ((map_ne_zero _).mpr hi) (pow_ne_zero _ (secondUniformizer_ne_zero k n))

theorem secondValuation_dominant_linearTerm (f : Fin (q n) → FirstExtension k n) (hf : ∃ i, f i ≠ 0) :
    ∃ i, f i ≠ 0 ∧
      secondValuation k n (∑ j, secondLinearTerm k n f j) = secondValuation k n (secondLinearTerm k n f i) ∧
      ∀ j, secondValuation k n (secondLinearTerm k n f j) ≤ secondValuation k n (∑ j, secondLinearTerm k n f j) := by
  classical
  obtain ⟨i, hi⟩ := hf
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun i => secondValuation k n (secondLinearTerm k n f i)) ⟨i, Finset.mem_univ _⟩
  have hjpos : 0 < secondValuation k n (secondLinearTerm k n f j) :=
    lt_of_lt_of_le ((secondValuation k n).pos_iff.mpr (secondLinearTerm_ne_zero k n f i hi))
      (hmax i (Finset.mem_univ _))
  have hcj : f j ≠ 0 := by
    intro h
    simp [secondLinearTerm, h] at hjpos
  have hv : secondValuation k n (∑ i, secondLinearTerm k n f i) = secondValuation k n (secondLinearTerm k n f j) := by
    apply (secondValuation k n).map_sum_eq_of_lt hj
    intro l hl
    have hlj : l ≠ j := by simpa using (Finset.mem_sdiff.mp hl).2
    by_cases hcl : f l = 0
    · simpa [secondLinearTerm, hcl] using hjpos
    · refine lt_of_le_of_ne (hmax l (Finset.mem_univ _)) ?_
      intro heq
      rw [secondLinearTerm_value k n f l hcl, secondLinearTerm_value k n f j hcj] at heq
      exact hlj (secondLinearExponent_injective k n f
        ((zpow_right_strictAnti₀ ((secondValuation k n).pos_iff.mpr (secondUniformizer_ne_zero k n))
          (secondValuation_uniformizer_lt_one k n)).injective heq))
  exact ⟨j, hcj, hv, fun l => hv ▸ hmax l (Finset.mem_univ _)⟩

theorem secondUniformizer_powers_linearIndependent :
    LinearIndependent (FirstExtension k n) (fun i : Fin (q n) => secondUniformizer k n ^ i.val) := by
  rw [Fintype.linearIndependent_iff]
  intro f hsum i
  by_contra hi
  obtain ⟨j, hj, hv, _⟩ := secondValuation_dominant_linearTerm k n f ⟨i, hi⟩
  simp only [Algebra.smul_def] at hsum
  change ∑ i, secondLinearTerm k n f i = 0 at hsum
  rw [hsum, map_zero] at hv
  exact (secondLinearTerm_ne_zero k n f j hj) ((secondValuation k n).zero_iff.mp hv.symm)

noncomputable def secondPowerBasis (c : SuzukiField n →+* k) :
    PowerBasis (FirstExtension k n) (SecondExtension k n) where
  gen := secondUniformizer k n
  dim := q n
  basis := basisOfLinearIndependentOfCardEqFinrank' _ (secondUniformizer_powers_linearIndependent k n)
    (by rw [Fintype.card_fin, secondExtension_relative_finrank k n c])
  basis_eq_pow i := by simp

theorem secondPowerBasis_gen (c : SuzukiField n →+* k) : (secondPowerBasis k n c).gen = secondUniformizer k n := rfl

noncomputable def secondBasisCoefficient (c : SuzukiField n →+* k) (x : SecondExtension k n)
    (i : Fin (q n)) : FirstExtension k n := (secondPowerBasis k n c).basis.repr x i

theorem secondBasis_sum (c : SuzukiField n →+* k) (x : SecondExtension k n) :
    ∑ i, secondLinearTerm k n (secondBasisCoefficient k n c x) i = x := by
  have hh := (secondPowerBasis k n c).basis.sum_repr x
  simp only [PowerBasis.basis_eq_pow, secondPowerBasis_gen, Algebra.smul_def] at hh
  convert hh using 1
  rfl

theorem secondValuation_dominant_basisTerm (c : SuzukiField n →+* k) (x : SecondExtension k n) (hx : x ≠ 0) :
    ∃ i, secondBasisCoefficient k n c x i ≠ 0 ∧
      secondValuation k n x = secondValuation k n (secondLinearTerm k n (secondBasisCoefficient k n c x) i) ∧
      ∀ j, secondValuation k n (secondLinearTerm k n (secondBasisCoefficient k n c x) j) ≤ secondValuation k n x := by
  have hf : ∃ i, secondBasisCoefficient k n c x i ≠ 0 := by
    by_contra! hh
    have hs := secondBasis_sum k n c x
    simp [secondLinearTerm, hh] at hs
    exact hx hs.symm
  simpa only [secondBasis_sum] using secondValuation_dominant_linearTerm k n (secondBasisCoefficient k n c x) hf

theorem secondValuation_exists_uniformizer_zpow (c : SuzukiField n →+* k) (x : SecondExtension k n) (hx : x ≠ 0) :
    ∃ m : ℤ, secondValuation k n x = secondValuation k n (secondUniformizer k n) ^ m := by
  obtain ⟨i, hi, hv, _⟩ := secondValuation_dominant_basisTerm k n c x hx
  exact ⟨secondLinearExponent k n (secondBasisCoefficient k n c x) i,
    hv.trans (secondLinearTerm_value k n _ i hi)⟩

theorem secondBasisTerm_value_le (c : SuzukiField n →+* k) (x : SecondExtension k n) (i : Fin (q n)) :
    secondValuation k n (secondLinearTerm k n (secondBasisCoefficient k n c x) i) ≤ secondValuation k n x := by
  by_cases hx : x = 0
  · have hz : secondBasisCoefficient k n c 0 i = 0 := by
      unfold secondBasisCoefficient
      rw [map_zero]
      rfl
    simp [hx, secondLinearTerm, hz]
  · obtain ⟨_, _, _, hh⟩ := secondValuation_dominant_basisTerm k n c x hx
    exact hh i

end Suzuki
