/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.TameBaseField
import Suzuki.LaurentScalingCoefficients
import Suzuki.LaurentPower

/-! Identify the tame fixed subfield with the Laurent-series
power-substitution image. Fixedness forces every nonzero coefficient's
degree to be divisible by q-1; extraction of those coefficients gives
the inverse field isomorphism.
-/

namespace Suzuki

theorem field_units_zpow_all_iff (n : ℕ) (i : ℤ) :
    (∀ η : (SuzukiField n)ˣ, (η : SuzukiField n) ^ i = 1) ↔ ((q n - 1 : ℕ) : ℤ) ∣ i := by
  constructor
  · intro hi
    obtain ⟨η, hη⟩ := IsCyclic.exists_generator (α := (SuzukiField n)ˣ)
    have hc : orderOf η = q n - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hη, Nat.card_units, field_card]
    rw [← hc, orderOf_dvd_iff_zpow_eq_one]
    apply Units.ext
    simpa only [Units.val_zpow_eq_zpow_val, Units.val_one] using hi η
  · rintro ⟨j, rfl⟩ η
    have hp := fixed_pow_q_sub_one n (η : SuzukiField n) (Units.ne_zero η) (field_pow_q n η)
    rw [zpow_mul, zpow_natCast, hp, one_zpow]

variable (k : Type*) [Field k] (n : ℕ) (c : SuzukiField n →+* k)

theorem tameFixedField_coeff_iff (x : LaurentSeries k) :
    x ∈ tameFixedField k n c ↔ ∀ i : ℤ, ¬ ((q n - 1 : ℕ) : ℤ) ∣ i → x.coeff i = 0 := by
  rw [tameFixedField_mem_iff]
  constructor
  · intro hx i hi
    by_contra hxi
    apply hi
    apply (field_units_zpow_all_iff n i).mp
    intro η
    have he := congrArg (fun y : LaurentSeries k => y.coeff i) (hx η⁻¹)
    change (laurentScaling k (Units.map c.toMonoidHom (η⁻¹)⁻¹) x).coeff i = x.coeff i at he
    rw [inv_inv, laurentScaling_coeff] at he
    change c (η : SuzukiField n) ^ i * x.coeff i = x.coeff i at he
    have hh : c (η : SuzukiField n) ^ i = 1 := mul_right_cancel₀ hxi (he.trans (one_mul _).symm)
    apply c.injective
    simpa only [map_zpow₀, map_one] using hh
  · intro hx η
    ext i
    change (laurentScaling k (Units.map c.toMonoidHom η⁻¹) x).coeff i = x.coeff i
    rw [laurentScaling_coeff]
    change c (↑η⁻¹ : SuzukiField n) ^ i * x.coeff i = x.coeff i
    by_cases hi : ((q n - 1 : ℕ) : ℤ) ∣ i
    · rw [← map_zpow₀, (field_units_zpow_all_iff n i).mpr hi η⁻¹, map_one, one_mul]
    · rw [hx i hi, mul_zero]

theorem tameFixedField_eq_power_range (x : LaurentSeries k) :
    x ∈ tameFixedField k n c ↔ ∃ y, laurentPower k (q n - 1) (by have := q_gt_one n; omega) y = x := by
  rw [tameFixedField_coeff_iff, laurentPower_range_iff]

noncomputable def tameLaurentHom : LaurentSeries k →ₐ[k] TameBaseField k n c where
  toFun x := ⟨laurentPower k (q n - 1) (by have := q_gt_one n; omega) x,
    (tameFixedField_eq_power_range k n c _).mpr ⟨x, rfl⟩⟩
  map_one' := Subtype.ext (map_one _)
  map_zero' := Subtype.ext (map_zero _)
  map_add' x y := Subtype.ext (map_add _ x y)
  map_mul' x y := Subtype.ext (map_mul _ x y)
  commutes' r := Subtype.ext ((laurentPower k (q n - 1) (by have := q_gt_one n; omega)).commutes r)

theorem tameLaurentHom_coe (x : LaurentSeries k) :
    (tameLaurentHom k n c x : LaurentSeries k) = laurentPower k (q n - 1) (by have := q_gt_one n; omega) x := rfl

theorem tameLaurentHom_bijective : Function.Bijective (tameLaurentHom k n c) := by
  constructor
  · intro x y hxy
    exact laurentPower_injective k (q n - 1) _ (congrArg (fun z : TameBaseField k n c => (z : LaurentSeries k)) hxy)
  · intro x
    obtain ⟨y, hy⟩ := (tameFixedField_eq_power_range k n c x).mp x.property
    exact ⟨y, Subtype.ext hy⟩

noncomputable def tameLaurentEquiv : LaurentSeries k ≃ₐ[k] TameBaseField k n c :=
  AlgEquiv.ofBijective (tameLaurentHom k n c) (tameLaurentHom_bijective k n c)

theorem tameLaurentEquiv_coe (x : LaurentSeries k) :
    (tameLaurentEquiv k n c x : LaurentSeries k) = laurentPower k (q n - 1) (by have := q_gt_one n; omega) x := rfl

theorem tameLaurentEquiv_parameter : tameLaurentEquiv k n c (localParameter k) = tameQuotientParameter k n c :=
  Subtype.ext (laurentPower_parameter k (q n - 1) _)

theorem tameLaurentEquiv_S : tameLaurentEquiv k n c (localS k) = tameQuotientS k n c := by
  apply Subtype.ext
  rw [tameLaurentEquiv_coe, laurentPower_S, tameQuotientS_coe]

theorem tameLaurentEquiv_symm_coeff (x : TameBaseField k n c) (i : ℤ) :
    ((tameLaurentEquiv k n c).symm x).coeff i = (x : LaurentSeries k).coeff (((q n - 1 : ℕ) : ℤ) * i) := by
  have he := congrArg (fun y : TameBaseField k n c => (y : LaurentSeries k)) ((tameLaurentEquiv k n c).apply_symm_apply x)
  rw [tameLaurentEquiv_coe] at he
  rw [← he, laurentPower_coeff_mul]

end Suzuki
