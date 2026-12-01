/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.MonogenicDifferentKaehler
public import Ladic.LocalizedCyclicKaehler
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.Localization.AtPrime.Basic

/-! Localizing a monogenic different presents the relative Kaehler
module as the quotient by that localized different. -/

@[expose] public noncomputable section
namespace Ladic
set_option backward.isDefEq.respectTransparency false
attribute [local instance 10] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra

section Length
variable (A B : Type*) [CommRing A] [CommRing B] [Algebra A B]
  [IsDomain A] [IsIntegrallyClosed A] [IsDedekindDomain B] [Module.IsTorsionFree A B]

def localizedDifferentLength (Q : Ideal B) [Q.IsPrime] : ℕ∞ :=
  Module.length (Localization.AtPrime Q)
    (Localization.AtPrime Q ⧸ (differentIdeal A B).map (algebraMap B (Localization.AtPrime Q)))

end Length

variable {A K B L : Type*} [CommRing A] [Field K] [CommRing B] [Field L]
  [Algebra A K] [Algebra A B] [Algebra B L] [Algebra K L] [Algebra A L]
  [IsScalarTower A K L] [IsScalarTower A B L] [IsFractionRing B L]
  [FiniteDimensional K L] [IsDomain A] [IsFractionRing A K]
  [Algebra.IsSeparable K L] [IsIntegralClosure B A L]
  [IsIntegrallyClosed A] [IsDedekindDomain B] [Module.IsTorsionFree A B]

local instance (Q : Ideal B) [Q.IsPrime] : Algebra A (Localization.AtPrime Q) :=
  OreLocalization.instAlgebra
local instance (Q : Ideal B) [Q.IsPrime] : SMul A (Localization.AtPrime Q) := Algebra.toSMul

include K L in
theorem monogenicLocalizedDifferent_kaehler (x : B)
    (hx : Algebra.adjoin A ({x} : Set B) = ⊤) (Q : Ideal B) [Q.IsPrime] :
    Nonempty (Ω[Localization.AtPrime Q⁄A] ≃ₗ[Localization.AtPrime Q]
      Localization.AtPrime Q ⧸ (differentIdeal A B).map (algebraMap B (Localization.AtPrime Q))) := by
  letI : Algebra.FormallyEtale B (Localization.AtPrime Q) :=
    Algebra.FormallyEtale.of_isLocalization (Rₘ := Localization.AtPrime Q) Q.primeCompl
  have hi : IsIntegral A x := IsIntegralClosure.isIntegral A L x
  rw [differentIdeal_of_adjoin (K := K) (L := L) x hx]
  exact ⟨localizedCyclicKaehlerEquiv A B (Localization.AtPrime Q) _
    (integralMonogenicKaehlerEquiv x hi hx)⟩

include K L in
theorem monogenicLocalizedDifferent_length (hgen : ∃ x : B, Algebra.adjoin A ({x} : Set B) = ⊤)
    (Q : Ideal B) [Q.IsPrime] :
    Module.length (Localization.AtPrime Q) Ω[Localization.AtPrime Q⁄A] =
      localizedDifferentLength A B Q := by
  obtain ⟨x, hx⟩ := hgen
  obtain ⟨e⟩ := monogenicLocalizedDifferent_kaehler (K := K) (L := L) x hx Q
  exact e.length_eq

end Ladic
