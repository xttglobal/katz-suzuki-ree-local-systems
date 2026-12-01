/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.LocalField

/-! Power substitution on Laurent series, implemented by multiplication
of their integer exponents. Coefficient extraction supplies an explicit
inverse on series supported in the multiples of the substitution degree.
-/

namespace Suzuki

def integerExponentScale (m : ℕ) : ℤ →+ ℤ where
  toFun i := (m : ℤ) * i
  map_zero' := mul_zero _
  map_add' := mul_add _

theorem integerExponentScale_strictMono (m : ℕ) (hm : m ≠ 0) : StrictMono (integerExponentScale m) := by
  intro i j hij
  exact mul_lt_mul_of_pos_left hij (by exact_mod_cast Nat.pos_of_ne_zero hm)

variable (k : Type*) [Field k]

theorem laurent_algebraMap_eq_C (r : k) : algebraMap k (LaurentSeries k) r = HahnSeries.C r :=
  HahnSeries.ofPowerSeries_C r

noncomputable def laurentPower (m : ℕ) (hm : m ≠ 0) : LaurentSeries k →ₐ[k] LaurentSeries k where
  __ := HahnSeries.embDomainRingHom (integerExponentScale m) (integerExponentScale_strictMono m hm).injective
    (fun _ _ => (integerExponentScale_strictMono m hm).le_iff_le)
  commutes' r := by
    change HahnSeries.embDomainRingHom (integerExponentScale m) (integerExponentScale_strictMono m hm).injective
      (fun _ _ => (integerExponentScale_strictMono m hm).le_iff_le) (algebraMap k (LaurentSeries k) r) = _
    rw [laurent_algebraMap_eq_C]
    exact HahnSeries.embDomainRingHom_C

theorem laurentPower_coeff_mul (m : ℕ) (hm : m ≠ 0) (x : LaurentSeries k) (i : ℤ) :
    (laurentPower k m hm x).coeff ((m : ℤ) * i) = x.coeff i := HahnSeries.embDomain_coeff

theorem laurentPower_coeff_of_not_dvd (m : ℕ) (hm : m ≠ 0) (x : LaurentSeries k) (i : ℤ) (hi : ¬ (m : ℤ) ∣ i) :
    (laurentPower k m hm x).coeff i = 0 := by
  apply HahnSeries.embDomain_notin_range
  rintro ⟨j, hj⟩
  exact hi ⟨j, hj.symm⟩

theorem laurentPower_coeff (m : ℕ) (hm : m ≠ 0) (x : LaurentSeries k) (i : ℤ) :
    (laurentPower k m hm x).coeff i = if (m : ℤ) ∣ i then x.coeff (i / m) else 0 := by
  by_cases hi : (m : ℤ) ∣ i
  · rw [if_pos hi]
    obtain ⟨j, rfl⟩ := hi
    rw [laurentPower_coeff_mul, Int.mul_ediv_cancel_left _ (by exact_mod_cast hm)]
  · rw [if_neg hi, laurentPower_coeff_of_not_dvd k m hm x i hi]

theorem laurentPower_injective (m : ℕ) (hm : m ≠ 0) : Function.Injective (laurentPower k m hm) :=
  HahnSeries.embDomain_injective

theorem laurentPower_single (m : ℕ) (hm : m ≠ 0) (i : ℤ) (r : k) :
    laurentPower k m hm (HahnSeries.single i r) = HahnSeries.single ((m : ℤ) * i) r := HahnSeries.embDomain_single

theorem laurentPower_parameter (m : ℕ) (hm : m ≠ 0) : laurentPower k m hm (localParameter k) = localParameter k ^ m := by
  rw [localParameter_eq_single, laurentPower_single, HahnSeries.single_pow]
  simp

theorem laurentPower_S (m : ℕ) (hm : m ≠ 0) : laurentPower k m hm (localS k) = localS k ^ m := by
  rw [localS, map_inv₀, laurentPower_parameter, inv_pow]

noncomputable def laurentPowerExtract (m : ℕ) (hm : m ≠ 0) (x : LaurentSeries k) : LaurentSeries k where
  coeff i := x.coeff ((m : ℤ) * i)
  isPWO_support' := by
    have hmpos : (0 : ℤ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
    apply (x.isPWO_support.image_of_monotone (fun i j hij => Int.ediv_le_ediv hmpos hij)).mono
    intro i hi
    refine ⟨(m : ℤ) * i, hi, ?_⟩
    exact Int.mul_ediv_cancel_left i (by exact_mod_cast hm)

theorem laurentPowerExtract_coeff (m : ℕ) (hm : m ≠ 0) (x : LaurentSeries k) (i : ℤ) :
    (laurentPowerExtract k m hm x).coeff i = x.coeff ((m : ℤ) * i) := rfl

theorem laurentPowerExtract_power (m : ℕ) (hm : m ≠ 0) (x : LaurentSeries k) :
    laurentPowerExtract k m hm (laurentPower k m hm x) = x := by
  ext i
  rw [laurentPowerExtract_coeff, laurentPower_coeff_mul]

theorem laurentPower_extract (m : ℕ) (hm : m ≠ 0) (x : LaurentSeries k)
    (hx : ∀ i : ℤ, ¬ (m : ℤ) ∣ i → x.coeff i = 0) :
    laurentPower k m hm (laurentPowerExtract k m hm x) = x := by
  ext i
  by_cases hi : (m : ℤ) ∣ i
  · obtain ⟨j, rfl⟩ := hi
    rw [laurentPower_coeff_mul, laurentPowerExtract_coeff]
  · rw [laurentPower_coeff_of_not_dvd k m hm _ i hi, hx i hi]

theorem laurentPower_range_iff (m : ℕ) (hm : m ≠ 0) (x : LaurentSeries k) :
    (∃ y, laurentPower k m hm y = x) ↔ ∀ i : ℤ, ¬ (m : ℤ) ∣ i → x.coeff i = 0 := by
  constructor
  · rintro ⟨y, rfl⟩ i hi
    exact laurentPower_coeff_of_not_dvd k m hm y i hi
  · intro hx
    exact ⟨laurentPowerExtract k m hm x, laurentPower_extract k m hm x hx⟩

end Suzuki
