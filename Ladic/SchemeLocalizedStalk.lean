/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.LocalLocalizationAtPrime
public import Mathlib.AlgebraicGeometry.Stalk

@[expose] public noncomputable section

namespace Ladic

open CategoryTheory AlgebraicGeometry

universe u

-- State the structure-sheaf instances at the scheme stalk type.
local instance specStalkAlgebra (R : CommRingCat.{u}) (x : Spec R) :
    Algebra R ((Spec R).presheaf.stalk x) := StructureSheaf.stalkAlgebra R x

local instance specStalkLocalization (R : CommRingCat.{u}) (x : Spec R) :
    IsLocalization.AtPrime ((Spec R).presheaf.stalk x) x.asIdeal :=
  StructureSheaf.IsLocalization.to_stalk R x

/-- The point of an affine scheme selected by a local algebra. -/
def localizationPoint (R A : CommRingCat.{u}) [Algebra R A] [IsLocalRing A] :
    PrimeSpectrum R :=
  PrimeSpectrum.comap (algebraMap R A) (IsLocalRing.closedPoint A)

/-- A local localization is the affine stalk at its contracted maximal ideal. -/
def localizedStalkEquiv (R A : CommRingCat.{u}) [Algebra R A] [IsLocalRing A]
    (M : Submonoid R) [IsLocalization M A] :
    (Spec R).presheaf.stalk (localizationPoint R A) ≃+* A := by
  letI : IsLocalization (localizationPoint R A).asIdeal.primeCompl A :=
    localLocalization_at_comap M
  exact (IsLocalization.algEquiv (localizationPoint R A).asIdeal.primeCompl
    ((Spec R).presheaf.stalk (localizationPoint R A)) A).toRingEquiv

theorem localizedStalkEquiv_toStalk (R A : CommRingCat.{u})
    [Algebra R A] [IsLocalRing A] (M : Submonoid R) [IsLocalization M A] (r : R) :
    localizedStalkEquiv R A M (StructureSheaf.toStalk R (localizationPoint R A) r) =
      algebraMap R A r := by
  letI : IsLocalization (localizationPoint R A).asIdeal.primeCompl A :=
    localLocalization_at_comap M
  exact (IsLocalization.algEquiv (localizationPoint R A).asIdeal.primeCompl
    ((Spec R).presheaf.stalk (localizationPoint R A)) A).commutes r

end Ladic
