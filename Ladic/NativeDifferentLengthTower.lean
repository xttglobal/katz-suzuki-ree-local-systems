/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.LocalizedIdealLengthBaseChange
public import Ladic.MonogenicLocalizedDifferent

/-! Transitivity of different quotient lengths at a nonzero prime of a finite
Dedekind normalization tower. The ramification multiplier is Mathlib's index. -/
@[expose] public noncomputable section
namespace Ladic
set_option backward.isDefEq.respectTransparency false
attribute [local instance 10] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra

variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
  [IsDedekindDomain A] [IsDedekindDomain B] [IsDedekindDomain C]
  [Algebra A B] [Algebra A C] [Algebra B C] [IsScalarTower A B C]
  [Module.Finite A B] [Module.Finite A C] [Module.Finite B C]
  [Module.IsTorsionFree A B] [Module.IsTorsionFree A C] [Module.IsTorsionFree B C]
  [Algebra.IsSeparable (FractionRing A) (FractionRing C)]

theorem localizedDifferentLength_tower (Q : Ideal C) [Q.IsPrime] (hQ : Q ≠ ⊥) :
    localizedDifferentLength A C Q = localizedDifferentLength B C Q +
      (Q.ramificationIdx B : ℕ∞) * localizedDifferentLength A B (Q.under B) := by
  let Cq := Localization.AtPrime Q
  letI : IsDiscreteValuationRing Cq :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain C hQ Cq
  letI : Algebra.IsSeparable (FractionRing A) (FractionRing B) :=
    Algebra.isSeparable_tower_bot_of_isSeparable (FractionRing A) (FractionRing B) (FractionRing C)
  letI : Algebra.IsSeparable (FractionRing B) (FractionRing C) :=
    Algebra.isSeparable_tower_top_of_isSeparable (FractionRing A) (FractionRing B) (FractionRing C)
  letI : Module.Flat B Cq := Module.Flat.trans B C Cq
  let I := (differentIdeal B C).map (algebraMap C Cq)
  let J := (differentIdeal A B).map (algebraMap B Cq)
  have hI : I ≠ ⊥ := Ideal.map_ne_bot_of_ne_bot (differentIdeal_ne_bot (A := B) (B := C))
  have hJ : J ≠ ⊥ := Ideal.map_ne_bot_of_ne_bot (differentIdeal_ne_bot (A := A) (B := B))
  have hprod : localizedDifferentLength A C Q = Module.length Cq (Cq ⧸ I * J) := by
    unfold localizedDifferentLength
    rw [differentIdeal_eq_differentIdeal_mul_differentIdeal A B C, Ideal.map_mul,
      Ideal.map_map, ← IsScalarTower.algebraMap_eq]
  rw [hprod, dvr_ideal_product_quotient_length I J hI hJ]
  have hJlen : Module.length Cq (Cq ⧸ J) =
      localizedIdealQuotientLength ((differentIdeal A B).map (algebraMap B C)) Q := by
    unfold localizedIdealQuotientLength
    rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq]
  rw [hJlen]
  rw [localizedIdealQuotientLength_baseChange (differentIdeal A B) Q hQ]
  rw [mul_comm]
  rfl

end Ladic
