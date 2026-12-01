/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.RingTheory.Localization.LocalizationLocalization

/-! The localization at a prime retains the original specified fraction
field through the canonical fraction-ring equivalence. -/
@[expose] public noncomputable section
namespace Ladic
variable (R K : Type*) [CommRing R] [IsDomain R] [Field K]
  [Algebra R K] [IsFractionRing R K] (p : Ideal R) [p.IsPrime]

def primeLocalFractionMap : Localization.AtPrime p →+* K :=
  (FractionRing.algEquiv R K).toRingHom.comp
    (algebraMap (Localization.AtPrime p) (FractionRing R))

abbrev primeLocalFractionAlgebra : Algebra (Localization.AtPrime p) K :=
  (primeLocalFractionMap R K p).toAlgebra

theorem primeLocalFraction_algebraMap (r : R) :
    primeLocalFractionMap R K p (algebraMap R (Localization.AtPrime p) r) =
      algebraMap R K r := by
  change FractionRing.algEquiv R K
    (algebraMap (Localization.AtPrime p) (FractionRing R)
      (algebraMap R (Localization.AtPrime p) r)) = _
  rw [← IsScalarTower.algebraMap_apply R (Localization.AtPrime p) (FractionRing R)]
  exact (FractionRing.algEquiv R K).commutes r

theorem primeLocalFraction_scalarTower :
    letI := primeLocalFractionAlgebra R K p
    IsScalarTower R (Localization.AtPrime p) K := by
  letI := primeLocalFractionAlgebra R K p
  exact IsScalarTower.of_algebraMap_eq fun r => (primeLocalFraction_algebraMap R K p r).symm

theorem primeLocalFraction_isFractionRing :
    letI := primeLocalFractionAlgebra R K p
    IsFractionRing (Localization.AtPrime p) K := by
  letI := primeLocalFractionAlgebra R K p
  letI := primeLocalFraction_scalarTower R K p
  exact IsFractionRing.isFractionRing_of_isDomain_of_isLocalization p.primeCompl
    (Localization.AtPrime p) K

end Ladic
