/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.MonogenicLocalizedDifferent
public import Ladic.KaehlerUnramifiedBase
public import Ladic.SchemeStalkDifferentialLength

/-! The differential length of the affine scheme stalk map equals the
length of the quotient by the localized trace-dual different. The target
localization uses its induced local-ring map. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry
universe u
set_option backward.isDefEq.respectTransparency false
attribute [local instance 10] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra

variable {A B : Type u} {K L : Type*} [CommRing A] [Field K] [CommRing B] [Field L]
  [Algebra A K] [Algebra A B] [Algebra B L] [Algebra K L] [Algebra A L]
  [IsScalarTower A K L] [IsScalarTower A B L] [IsFractionRing B L]
  [FiniteDimensional K L] [IsDomain A] [IsFractionRing A K]
  [Algebra.IsSeparable K L] [IsIntegralClosure B A L]
  [IsIntegrallyClosed A] [IsDedekindDomain B] [Module.IsTorsionFree A B]

local instance (Q : Ideal B) [Q.IsPrime] : Algebra A (Localization.AtPrime Q) :=
  OreLocalization.instAlgebra
local instance (Q : Ideal B) [Q.IsPrime] : SMul A (Localization.AtPrime Q) := Algebra.toSMul

include K L in
theorem monogenicSchemeStalkDifferentLength
    (hgen : ∃ x : B, Algebra.adjoin A ({x} : Set B) = ⊤) (Q : PrimeSpectrum B) :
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
  have he := kaehlerUnramifiedBaseEquiv A (Localization.AtPrime p.asIdeal)
    (Localization.AtPrime Q.asIdeal)
  exact he.length_eq.symm.trans (monogenicLocalizedDifferent_length (K := K) (L := L) hgen Q.asIdeal)

end Ladic
