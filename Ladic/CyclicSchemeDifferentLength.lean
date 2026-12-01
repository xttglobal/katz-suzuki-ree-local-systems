/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.SchemeStalkDifferentialLength
public import Ladic.KaehlerUnramifiedBase
public import Ladic.MonogenicLocalizedDifferent

/-! A cyclic relative differential presentation compares directly with
the induced affine scheme stalk map. -/
@[expose] public noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry
universe u
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
  [IsDomain A] [IsDedekindDomain B] [Module.IsTorsionFree A B]

local instance cyclicSchemeAtPrime_algebra (Q : Ideal B) [Q.IsPrime] : Algebra A (Localization.AtPrime Q) :=
  OreLocalization.instAlgebra
local instance cyclicSchemeAtPrime_smul (Q : Ideal B) [Q.IsPrime] : SMul A (Localization.AtPrime Q) := Algebra.toSMul

theorem cyclicSchemeStalkDifferentLength (Q : PrimeSpectrum B)
    (h : Module.length (Localization.AtPrime Q.asIdeal) Ω[Localization.AtPrime Q.asIdeal⁄A] =
      localizedDifferentLength A B Q.asIdeal) :
    schemeStalkDifferentialLength
      (Spec.map (CommRingCat.ofHom (algebraMap A B))) Q =
        localizedDifferentLength A B Q.asIdeal := by
  rw [schemeStalkDifferentialLength_Spec]
  let p := Q.comap (algebraMap A B)
  let α := Localization.localRingHom p.asIdeal Q.asIdeal (algebraMap A B) rfl
  letI : Algebra (Localization.AtPrime p.asIdeal) (Localization.AtPrime Q.asIdeal) := α.toAlgebra
  letI : Module (Localization.AtPrime p.asIdeal) (Localization.AtPrime Q.asIdeal) := Algebra.toModule
  letI : SMul (Localization.AtPrime p.asIdeal) (Localization.AtPrime Q.asIdeal) := Algebra.toSMul
  letI : IsScalarTower A (Localization.AtPrime p.asIdeal) (Localization.AtPrime Q.asIdeal) :=
    IsScalarTower.of_algebraMap_eq (fun a => by
      change algebraMap A (Localization.AtPrime Q.asIdeal) a =
        α (algebraMap A (Localization.AtPrime p.asIdeal) a)
      rw [Localization.localRingHom_to_map]
      exact IsScalarTower.algebraMap_apply A B (Localization.AtPrime Q.asIdeal) a)
  letI : Algebra.FormallyEtale A (Localization.AtPrime p.asIdeal) :=
    Algebra.FormallyEtale.of_isLocalization (Rₘ := Localization.AtPrime p.asIdeal) p.asIdeal.primeCompl
  change Module.length (Localization.AtPrime Q.asIdeal)
    Ω[Localization.AtPrime Q.asIdeal⁄Localization.AtPrime p.asIdeal] = _
  exact (kaehlerUnramifiedBaseEquiv A (Localization.AtPrime p.asIdeal)
    (Localization.AtPrime Q.asIdeal)).length_eq.symm.trans h

end Ladic
