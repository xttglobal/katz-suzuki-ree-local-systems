/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.DvrIdealLengthArithmetic
public import Mathlib.RingTheory.RamificationInertia.Ramification
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.Flat.TorsionFree

/-! Localized ideal quotient lengths scale by the ramification index. -/
@[expose] public noncomputable section
namespace Ladic
set_option backward.isDefEq.respectTransparency false

def localizedIdealQuotientLength {B : Type*} [CommRing B]
    (I P : Ideal B) [P.IsPrime] : ℕ∞ :=
  Module.length (Localization.AtPrime P)
    (Localization.AtPrime P ⧸ I.map (algebraMap B (Localization.AtPrime P)))

variable {B C : Type*} [CommRing B] [CommRing C] [Algebra B C]
  [IsDedekindDomain B] [IsDedekindDomain C] [Module.IsTorsionFree B C]
  [Module.Finite B C]

theorem localizedIdealQuotientLength_baseChange (I : Ideal B) (Q : Ideal C) [Q.IsPrime]
    (hQ : Q ≠ ⊥) :
    localizedIdealQuotientLength (I.map (algebraMap B C)) Q =
      localizedIdealQuotientLength I (Q.under B) * (Q.ramificationIdx B : ℕ∞) := by
  let P := Q.under B
  let Bp := Localization.AtPrime P
  let Cq := Localization.AtPrime Q
  letI := Localization.AtPrime.algebraOfLiesOver P Q
  letI : IsDiscreteValuationRing Cq :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain C hQ Cq
  letI : Module.Flat B Cq := Module.Flat.trans B C Cq
  have hP : P ≠ ⊥ := Ideal.under_ne_bot B hQ
  have hmap : P.map (algebraMap B Cq) ≠ ⊥ := Ideal.map_ne_bot_of_ne_bot hP
  have hfinite : Module.length Cq (Cq ⧸ P.map (algebraMap B Cq)) ≠ ⊤ :=
    dvr_ideal_quotient_length_ne_top _ hmap
  have he : Module.length Cq (Cq ⧸ P.map (algebraMap B Cq)) =
      (Q.ramificationIdx B : ℕ∞) := by
    rw [Ideal.ramificationIdx_def]
    exact (ENat.coe_toNat hfinite).symm
  let e := (Ideal.quotientEquivAlgOfEq Cq
    (show (I.map (algebraMap B Bp)).map (algebraMap Bp Cq) = I.map (algebraMap B Cq) by
      rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq])).symm.trans
        (Algebra.TensorProduct.quotIdealMapEquivTensorQuot Cq (I.map (algebraMap B Bp)))
  unfold localizedIdealQuotientLength
  rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq, e.toLinearEquiv.length_eq,
    IsLocalRing.length_baseChange, ← IsLocalization.AtPrime.map_eq_maximalIdeal P Bp,
    Ideal.map_map, ← IsScalarTower.algebraMap_eq, he]

end Ladic
