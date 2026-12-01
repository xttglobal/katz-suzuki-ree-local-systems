/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.RingTheory.Valuation.Extension

@[expose] public section

/-! Shared valuation-extension construction, extracted from the
Suzuki.ValuationExtensionConstruction development. Local domination supplies
the valuation ring, and its base restriction is proved equivalent to the
original valuation. No finite-extension or discreteness claim is needed. -/

namespace Ladic

variable {K : Type*} [Field K] (A : ValuationSubring K) (L : Type*) [Field L] [Algebra K L]

noncomputable def extensionIntegralMap : A →+* L := (algebraMap K L).comp A.subtype

noncomputable def extensionValuationRing : ValuationSubring L :=
  Classical.choose (IsLocalRing.exists_factor_valuationRing (extensionIntegralMap A L))

theorem extensionIntegralMap_mem (a : A) : extensionIntegralMap A L a ∈ extensionValuationRing A L :=
  Classical.choose (Classical.choose_spec
    (IsLocalRing.exists_factor_valuationRing (extensionIntegralMap A L))) a

noncomputable def extensionIntegralLift : A →+* extensionValuationRing A L :=
  (extensionIntegralMap A L).codRestrict (extensionValuationRing A L).toSubring (extensionIntegralMap_mem A L)

instance extensionIntegralLift_isLocal : IsLocalHom (extensionIntegralLift A L) :=
  Classical.choose_spec (Classical.choose_spec
    (IsLocalRing.exists_factor_valuationRing (extensionIntegralMap A L)))

noncomputable def extensionValuation : Valuation L (extensionValuationRing A L).ValueGroup :=
  (extensionValuationRing A L).valuation

theorem extensionValuation_integral (a : A) : extensionValuation A L (extensionIntegralMap A L a) ≤ 1 :=
  (extensionValuationRing A L).valuation_le_one (extensionIntegralLift A L a)

theorem extensionValuation_nonunit (a : A) (ha : ¬ IsUnit a) :
    extensionValuation A L (extensionIntegralMap A L a) < 1 := by
  have hnu : ¬ IsUnit (extensionIntegralLift A L a) := fun hh =>
    ha (IsUnit.of_map (extensionIntegralLift A L) a hh)
  exact lt_of_le_of_ne (extensionValuation_integral A L a)
    (mt ((extensionValuationRing A L).valuation_eq_one_iff (extensionIntegralLift A L a)).mpr hnu)

theorem extensionValuation_base_le_one_iff (x : K) :
    extensionValuation A L (algebraMap K L x) ≤ 1 ↔ A.valuation x ≤ 1 := by
  constructor
  · intro hxL
    by_contra! hxK
    have hx : x ≠ 0 := by intro hz; simp [hz] at hxK
    have hinv : A.valuation x⁻¹ < 1 := (A.valuation.one_lt_val_iff hx).mp hxK
    let a : A := ⟨x⁻¹, (A.valuation_le_one_iff _).mp hinv.le⟩
    have hnu : ¬ IsUnit a := fun hh =>
      (ne_of_lt hinv) ((A.valuation_eq_one_iff a).mp hh)
    have hsmall := extensionValuation_nonunit A L a hnu
    change extensionValuation A L (algebraMap K L x⁻¹) < 1 at hsmall
    rw [map_inv₀] at hsmall
    exact not_lt_of_ge (((extensionValuation A L).val_le_one_iff ((map_ne_zero _).mpr hx)).mp hxL) hsmall
  · intro hx
    exact extensionValuation_integral A L ⟨x, (A.valuation_le_one_iff _).mp hx⟩

instance extensionValuation_hasExtension : A.valuation.HasExtension (extensionValuation A L) where
  val_isEquiv_comap := by
    rw [Valuation.isEquiv_iff_val_le_one]
    intro x
    exact (extensionValuation_base_le_one_iff A L x).symm

end Ladic
