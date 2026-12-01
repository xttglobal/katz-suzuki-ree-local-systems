/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.NativeDifferentBaseLocalization
public import Ladic.LocalizedIdealLengthLocalization
public import Ladic.MonogenicLocalizedDifferent

/-! Different lengths commute with simultaneous base localization of a
finite integral-closure model, at every prime of that localized model. -/
@[expose] public noncomputable section
namespace Ladic
variable {A A' B B' K L : Type*}
  [CommRing A] [CommRing A'] [CommRing B] [CommRing B'] [Field K] [Field L]
  [IsDomain A] [IsDomain A'] [IsDedekindDomain B] [IsDedekindDomain B']
  [IsIntegrallyClosed A] [IsIntegrallyClosed A']
  [Algebra A A'] [Algebra A B] [Algebra A B'] [Algebra B B'] [Algebra A' B']
  [IsScalarTower A B B'] [IsScalarTower A A' B']
  [Algebra A K] [Algebra A' K] [IsScalarTower A A' K]
  [Algebra A L] [Algebra A' L] [Algebra B L] [Algebra B' L] [Algebra K L]
  [IsScalarTower A B L] [IsScalarTower A K L] [IsScalarTower A A' L]
  [IsScalarTower A' B' L] [IsScalarTower A' K L] [IsScalarTower B B' L]
  [IsFractionRing A K] [IsFractionRing A' K] [IsFractionRing B L] [IsFractionRing B' L]
  [FiniteDimensional K L] [Algebra.IsSeparable K L]
  [IsIntegralClosure B A L] [IsIntegralClosure B' A' L]
  [Module.Finite A B] [Module.IsTorsionFree A B] [Module.IsTorsionFree A' B']
  [Module.IsTorsionFree B B'] (M : Submonoid A) [IsLocalization M A']
  [IsLocalization (Algebra.algebraMapSubmonoid B M) B']

include M K L in
theorem localizedDifferentLength_baseLocalization (Q : Ideal B') [Q.IsPrime] :
    localizedDifferentLength A B (Q.under B) =
      localizedDifferentLength A' B' Q := by
  change localizedIdealQuotientLength (differentIdeal A B) (Q.under B) =
    localizedIdealQuotientLength (differentIdeal A' B') Q
  rw [localizedIdealQuotientLength_localization
    (Algebra.algebraMapSubmonoid B M),
    differentIdeal_baseLocalization (A := A) (A' := A') (B := B) (B' := B')
      (K := K) (L := L) M]

end Ladic
