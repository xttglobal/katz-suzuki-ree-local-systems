/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.NativeDifferentLengthTower
public import Ladic.DedekindDifferentSupport
public import Ladic.LocalizedCyclicKaehler
public import Mathlib.RingTheory.Smooth.Fiber

/-! A monogenic lower finite Dedekind extension and an index-one upper
localization identify the full trace-dual different ideal with the exact
localized differential annihilator. Full monogenicity and finiteness of
individual prime localizations are. -/
@[expose] public noncomputable section
namespace Ladic
set_option backward.isDefEq.respectTransparency false
attribute [local instance 10] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
  [IsDedekindDomain A] [IsDedekindDomain B] [IsDedekindDomain C]
  [Algebra A B] [Algebra A C] [Algebra B C] [IsScalarTower A B C]
  [Module.Finite A B] [Module.Finite A C] [Module.Finite B C]
  [Module.IsTorsionFree A B] [Module.IsTorsionFree A C] [Module.IsTorsionFree B C]
  [Algebra.IsSeparable (FractionRing A) (FractionRing C)]

theorem localizedFullDifferentIdeal_eq_lower_of_upper_index_one
    (Q : Ideal C) [Q.IsPrime] [PerfectField (Q.under B).ResidueField]
    (he : Q.ramificationIdx B = 1) :
    (differentIdeal A C).map (algebraMap C (Localization.AtPrime Q)) =
      (differentIdeal A B).map (algebraMap B (Localization.AtPrime Q)) := by
  letI : Algebra.IsSeparable (FractionRing B) (FractionRing C) :=
    Algebra.isSeparable_tower_top_of_isSeparable (FractionRing A) (FractionRing B) (FractionRing C)
  have ht := (closedPrime_localized_different_top_iff_index_one (Q.under B) Q).mpr he
  rw [differentIdeal_eq_differentIdeal_mul_differentIdeal A B C,
    Ideal.map_mul, ht, Ideal.top_mul, Ideal.map_map, ← IsScalarTower.algebraMap_eq]

variable [Algebra.FinitePresentation B C] [Module.Flat B C]

theorem localizedFullDifferent_kaehler_of_upper_index_one
    (hgen : ∃ x : B, Algebra.adjoin A ({x} : Set B) = ⊤)
    (Q : Ideal C) [Q.IsPrime] [PerfectField (Q.under B).ResidueField]
    (he : Q.ramificationIdx B = 1) :
    Nonempty (Ω[Localization.AtPrime Q⁄A] ≃ₗ[Localization.AtPrime Q]
      Localization.AtPrime Q ⧸
        (differentIdeal A C).map (algebraMap C (Localization.AtPrime Q))) := by
  letI : Algebra.IsSeparable (FractionRing A) (FractionRing B) :=
    Algebra.isSeparable_tower_bot_of_isSeparable (FractionRing A) (FractionRing B) (FractionRing C)
  haveI : Algebra.IsUnramifiedAt B Q :=
    (Ideal.ramificationIdx_eq_one_iff (q := Q) (R := B)).mp he
  haveI : Algebra.IsEtaleAt B Q := Algebra.IsEtaleAt.of_isUnramifiedAt_of_flat Q
  obtain ⟨x, hx⟩ := hgen
  have e : Ω[B⁄A] ≃ₗ[B] B ⧸ differentIdeal A B := by
    rw [differentIdeal_of_adjoin (K := FractionRing A) (L := FractionRing B) x hx]
    exact integralMonogenicKaehlerEquiv x (Algebra.IsIntegral.isIntegral x) hx
  rw [localizedFullDifferentIdeal_eq_lower_of_upper_index_one Q he]
  exact ⟨localizedCyclicKaehlerEquiv A B (Localization.AtPrime Q) (differentIdeal A B) e⟩

theorem localizedFullDifferent_length_eq_kaehler_of_upper_index_one
    (hgen : ∃ x : B, Algebra.adjoin A ({x} : Set B) = ⊤)
    (Q : Ideal C) [Q.IsPrime] [PerfectField (Q.under B).ResidueField]
    (he : Q.ramificationIdx B = 1) :
    localizedDifferentLength A C Q =
      Module.length (Localization.AtPrime Q) Ω[Localization.AtPrime Q⁄A] := by
  obtain ⟨e⟩ := localizedFullDifferent_kaehler_of_upper_index_one hgen Q he
  exact e.symm.length_eq

theorem localizedFullDifferent_eq_kaehler_annihilator_of_upper_index_one
    (hgen : ∃ x : B, Algebra.adjoin A ({x} : Set B) = ⊤)
    (Q : Ideal C) [Q.IsPrime] [PerfectField (Q.under B).ResidueField]
    (he : Q.ramificationIdx B = 1) :
    (differentIdeal A C).map (algebraMap C (Localization.AtPrime Q)) =
      Module.annihilator (Localization.AtPrime Q) Ω[Localization.AtPrime Q⁄A] := by
  obtain ⟨e⟩ := localizedFullDifferent_kaehler_of_upper_index_one hgen Q he
  rw [e.annihilator_eq, Ideal.annihilator_quotient]

end Ladic
