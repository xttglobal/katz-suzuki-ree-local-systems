/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.FirstTame
import Mathlib.FieldTheory.Galois.Basic

/-! The fixed subfield of Laurent series under the finite tame scalings.
Artin's fixed-field theorem proves its extension degree. The quotient
parameter is a fixed element. Identification with the image of
Laurent-series substitution is a separate assertion.
-/

namespace Suzuki

variable (k : Type*) [Field k] (n : ℕ) (c : SuzukiField n →+* k)

noncomputable def tameBaseHom : (SuzukiField n)ˣ →* (LaurentSeries k ≃ₐ[k] LaurentSeries k) where
  toFun := tameBase k n c
  map_one' := tameBase_one k n c
  map_mul' := tameBase_mul k n c

theorem tameBaseHom_injective : Function.Injective (tameBaseHom k n c) := by
  intro η θ he
  have hs := congrArg (fun f : LaurentSeries k ≃ₐ[k] LaurentSeries k => f (localS k)) he
  change tameBase k n c η (localS k) = tameBase k n c θ (localS k) at hs
  rw [tameBase_S, tameBase_S] at hs
  exact Units.ext (c.injective ((algebraMap k (LaurentSeries k)).injective (mul_right_cancel₀ (localS_ne_zero k) hs)))

instance tameBaseImage_finite : Finite (tameBaseHom k n c).range :=
  Finite.of_equiv (SuzukiField n)ˣ (MonoidHom.ofInjective (tameBaseHom_injective k n c)).toEquiv

theorem tameBaseImage_card : Nat.card (tameBaseHom k n c).range = q n - 1 := by
  rw [← Nat.card_congr (MonoidHom.ofInjective (tameBaseHom_injective k n c)).toEquiv, Nat.card_units, field_card]

noncomputable def tameFixedField : IntermediateField k (LaurentSeries k) := IntermediateField.fixedField (tameBaseHom k n c).range

abbrev TameBaseField := ↥(tameFixedField k n c)

theorem tameFixedField_mem_iff (x : LaurentSeries k) : x ∈ tameFixedField k n c ↔ ∀ η : (SuzukiField n)ˣ, tameBase k n c η x = x := by
  rw [tameFixedField, IntermediateField.mem_fixedField_iff]
  constructor
  · intro hx η
    exact hx _ ⟨η, rfl⟩
  · intro hx f hf
    obtain ⟨η, rfl⟩ := hf
    exact hx η

instance tameBase_finiteDimensional : FiniteDimensional (TameBaseField k n c) (LaurentSeries k) :=
  inferInstanceAs (FiniteDimensional (FixedPoints.subfield (tameBaseHom k n c).range (LaurentSeries k)) (LaurentSeries k))

theorem tameBase_finrank : Module.finrank (TameBaseField k n c) (LaurentSeries k) = q n - 1 := by
  letI := Fintype.ofFinite (tameBaseHom k n c).range
  change Module.finrank (FixedPoints.subfield (tameBaseHom k n c).range (LaurentSeries k)) (LaurentSeries k) = _
  rw [FixedPoints.finrank_eq_card, Fintype.card_eq_nat_card, tameBaseImage_card]

noncomputable def tameBaseGaloisEquiv :
    (SuzukiField n)ˣ ≃* (LaurentSeries k ≃ₐ[TameBaseField k n c] LaurentSeries k) :=
  (MonoidHom.ofInjective (tameBaseHom_injective k n c)).trans
    (FixedPoints.toAlgAutMulEquiv (tameBaseHom k n c).range (LaurentSeries k))

instance tameBase_isGalois : IsGalois (TameBaseField k n c) (LaurentSeries k) := by
  apply IsGalois.of_card_aut_eq_finrank
  rw [← Nat.card_congr (tameBaseGaloisEquiv k n c).toEquiv, Nat.card_units, field_card, tameBase_finrank]

theorem tameFixedField_parameter_pow : localParameter k ^ (q n - 1) ∈ tameFixedField k n c := by
  rw [tameFixedField_mem_iff]
  intro η
  rw [map_pow, tameBase_parameter, mul_pow, ← map_pow, ← map_pow,
    fixed_pow_q_sub_one n (↑η⁻¹ : SuzukiField n) (Units.ne_zero _) (field_pow_q n _), map_one, map_one, one_mul]

noncomputable def tameQuotientParameter : TameBaseField k n c := ⟨localParameter k ^ (q n - 1), tameFixedField_parameter_pow k n c⟩

theorem tameQuotientParameter_coe : (tameQuotientParameter k n c : LaurentSeries k) = localParameter k ^ (q n - 1) := rfl

theorem tameQuotientParameter_ne_zero : tameQuotientParameter k n c ≠ 0 := by
  intro he
  have hh := congrArg (fun x : TameBaseField k n c => (x : LaurentSeries k)) he
  exact pow_ne_zero _ (localParameter_ne_zero k) hh

noncomputable def tameQuotientS : TameBaseField k n c := (tameQuotientParameter k n c)⁻¹

theorem tameQuotientS_coe : (tameQuotientS k n c : LaurentSeries k) = localS k ^ (q n - 1) := by
  change (localParameter k ^ (q n - 1))⁻¹ = (localParameter k)⁻¹ ^ (q n - 1)
  rw [inv_pow]

end Suzuki
