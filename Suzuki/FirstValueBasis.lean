/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.FirstValuation
import Mathlib.RingTheory.Valuation.Discrete.Basic

/-! Values of a power-basis expansion in the first local extension. The
distinct residues of the basis exponents modulo q prevent cancellation.
-/

namespace Suzuki

variable (k : Type*) [Field k] (n : ℕ)

theorem firstValuation_integral_unit (a : PowerSeries k) (ha : IsUnit a) :
    firstValuation k n (firstIntegralMap k n a) = 1 :=
  ((firstValuationRing k n).valuation_eq_one_iff (firstIntegralLift k n a)).mp
    (ha.map (firstIntegralLift k n))

theorem firstValuation_base_value (x : LaurentSeries k) (hx : x ≠ 0) :
    firstValuation k n (algebraMap (LaurentSeries k) (FirstExtension k n) x) =
      firstValuation k n (algebraMap (LaurentSeries k) (FirstExtension k n) (localParameter k)) ^ x.order := by
  have hu : IsUnit x.powerSeriesPart := by
    rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, LaurentSeries.powerSeriesPart_coeff,
      Nat.cast_zero, add_zero]
    exact HahnSeries.coeff_order_eq_zero.not.mpr hx
  conv_lhs => rw [← x.single_order_mul_powerSeriesPart]
  rw [map_mul, map_mul]
  change _ * firstValuation k n (firstIntegralMap k n x.powerSeriesPart) = _
  rw [firstValuation_integral_unit k n _ hu, mul_one, RatFunc.single_zpow,
    ← localParameter_eq_single k, map_zpow₀, map_zpow₀]

variable [CharP k 2]

theorem firstValuation_base_R_value (x : LaurentSeries k) (hx : x ≠ 0) :
    firstValuation k n (algebraMap (LaurentSeries k) (FirstExtension k n) x) =
      firstValuation k n (firstR k n) ^ (-(q n : ℤ) * x.order) := by
  rw [firstValuation_base_value k n x hx]
  have hu : firstValuation k n
      (algebraMap (LaurentSeries k) (FirstExtension k n) (localParameter k)) =
        (firstValuation k n (firstR k n) ^ q n)⁻¹ := by
    rw [firstValuation_R_pow, localS, map_inv₀, map_inv₀, inv_inv]
  rw [hu, ← zpow_natCast, inv_zpow, ← zpow_neg, ← zpow_mul]
  congr 1
  ring

noncomputable def firstBasisCoefficient (x : FirstExtension k n)
    (i : Fin (firstPowerBasis k n).dim) : LaurentSeries k := (firstPowerBasis k n).basis.repr x i

noncomputable def firstBasisTerm (x : FirstExtension k n)
    (i : Fin (firstPowerBasis k n).dim) : FirstExtension k n :=
  algebraMap (LaurentSeries k) (FirstExtension k n) (firstBasisCoefficient k n x i) * firstR k n ^ i.val

omit [CharP k 2] in
theorem firstPowerBasis_dim : (firstPowerBasis k n).dim = q n :=
  (PowerBasis.finrank (firstPowerBasis k n)).symm.trans (firstExtension_finrank k n)

omit [CharP k 2] in
theorem firstBasis_sum (x : FirstExtension k n) : ∑ i, firstBasisTerm k n x i = x := by
  have hh := (firstPowerBasis k n).basis.sum_repr x
  simpa only [firstBasisTerm, firstBasisCoefficient, PowerBasis.basis_eq_pow,
    firstPowerBasis_gen, Algebra.smul_def] using hh

noncomputable def firstBasisExponent (x : FirstExtension k n)
    (i : Fin (firstPowerBasis k n).dim) : ℤ :=
  (i.val : ℤ) - (q n : ℤ) * (firstBasisCoefficient k n x i).order

theorem firstBasisTerm_value (x : FirstExtension k n) (i : Fin (firstPowerBasis k n).dim)
    (hi : firstBasisCoefficient k n x i ≠ 0) :
    firstValuation k n (firstBasisTerm k n x i) =
      firstValuation k n (firstR k n) ^ firstBasisExponent k n x i := by
  rw [firstBasisTerm, map_mul, map_pow, firstValuation_base_R_value k n _ hi,
    ← zpow_natCast, ← zpow_add₀ (ne_of_gt (lt_trans zero_lt_one (firstValuation_R_gt_one k n)))]
  congr 1
  unfold firstBasisExponent
  ring

omit [CharP k 2] in
theorem firstBasisExponent_injective (x : FirstExtension k n) :
    Function.Injective (firstBasisExponent k n x) := by
  intro i j hij
  have hd := firstPowerBasis_dim k n
  have hi : i.val < q n := hd ▸ i.isLt
  have hj : j.val < q n := hd ▸ j.isLt
  have hmod := congrArg (fun z : ℤ => z % (q n : ℤ)) hij
  simp only [firstBasisExponent, Int.sub_mul_emod_self_left] at hmod
  rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at hmod
  exact Fin.ext (by omega)

theorem firstValuation_dominant_basisTerm (x : FirstExtension k n) (hx : x ≠ 0) :
    ∃ i, firstBasisCoefficient k n x i ≠ 0 ∧
      firstValuation k n x = firstValuation k n (firstBasisTerm k n x i) ∧
      ∀ j, firstValuation k n (firstBasisTerm k n x j) ≤ firstValuation k n x := by
  classical
  have hsum : ∑ i, firstBasisTerm k n x i ≠ 0 := by rwa [firstBasis_sum]
  obtain ⟨i, hi, hti⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun i => firstValuation k n (firstBasisTerm k n x i)) ⟨i, hi⟩
  have hjpos : 0 < firstValuation k n (firstBasisTerm k n x j) :=
    lt_of_lt_of_le ((firstValuation k n).pos_iff.mpr hti) (hmax i hi)
  have hcj : firstBasisCoefficient k n x j ≠ 0 := by
    intro h
    simp [firstBasisTerm, h] at hjpos
  have hv : firstValuation k n x = firstValuation k n (firstBasisTerm k n x j) := by
    conv_lhs => rw [← firstBasis_sum k n x]
    apply (firstValuation k n).map_sum_eq_of_lt hj
    intro l hl
    have hlj : l ≠ j := by simpa using (Finset.mem_sdiff.mp hl).2
    by_cases hcl : firstBasisCoefficient k n x l = 0
    · simpa [firstBasisTerm, hcl] using hjpos
    · refine lt_of_le_of_ne (hmax l (Finset.mem_univ _)) ?_
      intro heq
      rw [firstBasisTerm_value k n x l hcl, firstBasisTerm_value k n x j hcj] at heq
      exact hlj (firstBasisExponent_injective k n x
        ((zpow_right_strictMono₀ (firstValuation_R_gt_one k n)).injective heq))
  exact ⟨j, hcj, hv, fun l => hv ▸ hmax l (Finset.mem_univ _)⟩

theorem firstValuation_exists_R_zpow (x : FirstExtension k n) (hx : x ≠ 0) :
    ∃ m : ℤ, firstValuation k n x = firstValuation k n (firstR k n) ^ m := by
  obtain ⟨i, hi, hv, _⟩ := firstValuation_dominant_basisTerm k n x hx
  exact ⟨firstBasisExponent k n x i, hv.trans (firstBasisTerm_value k n x i hi)⟩

theorem firstBasisTerm_value_le (x : FirstExtension k n) (i : Fin (firstPowerBasis k n).dim) :
    firstValuation k n (firstBasisTerm k n x i) ≤ firstValuation k n x := by
  by_cases hx : x = 0
  · simp [hx, firstBasisTerm, firstBasisCoefficient]
  · obtain ⟨_, _, _, hh⟩ := firstValuation_dominant_basisTerm k n x hx
    exact hh i

end Suzuki
