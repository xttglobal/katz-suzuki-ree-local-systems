/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.MonogenicLocalizedDifferent
public import Ladic.KaehlerUnramifiedBase
public import Ladic.SchemeStalkKaehlerAnnihilator

/-! The intrinsic annihilator of the localized ring-map differential module
is precisely the localized trace-dual different. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry
universe u
set_option backward.isDefEq.respectTransparency false
attribute [local instance 10] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra

def openAffineStalkEquiv {B : CommRingCat.{u}} {X : Scheme.{u}}
    (i : Spec B ⟶ X) [IsOpenImmersion i] (Q : PrimeSpectrum B) :
    (X.presheaf.stalk (i Q)) ≃+* Localization.AtPrime Q.asIdeal := by
  haveI : IsIso (i.stalkMap Q) :=
    (IsOpenImmersion.iff_isIso_stalkMap.mp ‹IsOpenImmersion i›).2 Q
  exact (asIso (i.stalkMap Q) ≪≫ Spec.stalkIso B Q).commRingCatIsoToRingEquiv

def nativeSchemeChartStalkIdeal (A B : Type u) [CommRing A] [CommRing B]
    [Algebra A B] [IsDomain A] [IsIntegrallyClosed A] [IsDedekindDomain B]
    [Module.IsTorsionFree A B] {X : Scheme.{u}}
    (i : Spec (.of B) ⟶ X) [IsOpenImmersion i] (Q : PrimeSpectrum B) :
    Ideal (X.presheaf.stalk (i Q)) :=
  ((differentIdeal A B).map (algebraMap B (Localization.AtPrime Q.asIdeal))).comap
    (openAffineStalkEquiv i Q)

theorem nativeSchemeChartStalkIdeal_length (A B : Type u) [CommRing A] [CommRing B]
    [Algebra A B] [IsDomain A] [IsIntegrallyClosed A] [IsDedekindDomain B]
    [Module.IsTorsionFree A B] {X : Scheme.{u}}
    (i : Spec (.of B) ⟶ X) [IsOpenImmersion i] (Q : PrimeSpectrum B) :
    Module.length (X.presheaf.stalk (i Q))
      (X.presheaf.stalk (i Q) ⧸ nativeSchemeChartStalkIdeal A B i Q) =
        localizedDifferentLength A B Q.asIdeal := by
  unfold localizedDifferentLength
  rw [Module.length_quotient, Module.length_quotient]
  exact Order.coheight_orderIso (openAffineStalkEquiv i Q).idealComapOrderIso
    ((differentIdeal A B).map (algebraMap B (Localization.AtPrime Q.asIdeal)))

def schemeStalkKaehlerAnnihilatorLength {X Y : Scheme.{u}} (f : X ⟶ Y) (z : X) : ℕ∞ :=
  Module.length (X.presheaf.stalk z) (X.presheaf.stalk z ⧸ schemeStalkKaehlerAnnihilator f z)

theorem schemeChartStalkIdealLength_eq_native (A B : Type u) [CommRing A] [CommRing B]
    [Algebra A B] [IsDomain A] [IsIntegrallyClosed A] [IsDedekindDomain B]
    [Module.IsTorsionFree A B] {X Y : Scheme.{u}} (f : X ⟶ Y)
    (i : Spec (.of B) ⟶ X) [IsOpenImmersion i] (Q : PrimeSpectrum B)
    (h : nativeSchemeChartStalkIdeal A B i Q = schemeStalkKaehlerAnnihilator f (i Q)) :
    schemeStalkKaehlerAnnihilatorLength f (i Q) = localizedDifferentLength A B Q.asIdeal := by
  unfold schemeStalkKaehlerAnnihilatorLength
  rw [← h]
  exact nativeSchemeChartStalkIdeal_length A B i Q

variable {A B : Type u} {K L : Type*} [CommRing A] [Field K] [CommRing B] [Field L]
  [Algebra A K] [Algebra A B] [Algebra B L] [Algebra K L] [Algebra A L]
  [IsScalarTower A K L] [IsScalarTower A B L] [IsFractionRing B L]
  [FiniteDimensional K L] [IsDomain A] [IsFractionRing A K]
  [Algebra.IsSeparable K L] [IsIntegralClosure B A L]
  [IsIntegrallyClosed A] [IsDedekindDomain B] [Module.IsTorsionFree A B]

local instance monogenicStalkAnnAlgebraAtPrime (Q : Ideal B) [Q.IsPrime] :
    Algebra A (Localization.AtPrime Q) :=
  OreLocalization.instAlgebra
local instance monogenicStalkAnnSMulAtPrime (Q : Ideal B) [Q.IsPrime] :
    SMul A (Localization.AtPrime Q) := Algebra.toSMul

include K L in
theorem monogenicLocalRingKaehlerAnnihilator
    (hgen : ∃ x : B, Algebra.adjoin A ({x} : Set B) = ⊤) (Q : PrimeSpectrum B) :
    arrowKaehlerAnnihilator (CommRingCat.ofHom
      (Localization.localRingHom (Q.comap (algebraMap A B)).asIdeal Q.asIdeal
        (algebraMap A B) rfl)) =
      (differentIdeal A B).map (algebraMap B (Localization.AtPrime Q.asIdeal)) := by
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
  change Module.annihilator (Localization.AtPrime Q.asIdeal)
    Ω[Localization.AtPrime Q.asIdeal⁄Localization.AtPrime p.asIdeal] = _
  have he := kaehlerUnramifiedBaseEquiv A (Localization.AtPrime p.asIdeal)
    (Localization.AtPrime Q.asIdeal)
  obtain ⟨x, hx⟩ := hgen
  obtain ⟨e⟩ := monogenicLocalizedDifferent_kaehler (K := K) (L := L) x hx Q.asIdeal
  rw [he.symm.annihilator_eq, e.annihilator_eq, Ideal.annihilator_quotient]

include K L in
theorem monogenicSchemeStalkKaehlerAnnihilator
    (hgen : ∃ x : B, Algebra.adjoin A ({x} : Set B) = ⊤) (Q : PrimeSpectrum B) :
    (schemeStalkKaehlerAnnihilator
      (Spec.map (CommRingCat.ofHom (algebraMap A B))) Q).map
        (Spec.stalkIso (CommRingCat.of B) Q).hom.hom =
      (differentIdeal A B).map (algebraMap B (Localization.AtPrime Q.asIdeal)) := by
  rw [schemeStalkKaehlerAnnihilator_Spec]
  exact monogenicLocalRingKaehlerAnnihilator (K := K) (L := L) hgen Q

include K L in
theorem monogenicSchemeChartStalkIdeal {X Y : Scheme.{u}}
    (f : X ⟶ Y) (i : Spec (.of B) ⟶ X)
    (j : Spec (.of A) ⟶ Y) [IsOpenImmersion i] [IsOpenImmersion j]
    (hchart : i ≫ f = Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ j)
    (hgen : ∃ x : B, Algebra.adjoin A ({x} : Set B) = ⊤) (Q : PrimeSpectrum B) :
    nativeSchemeChartStalkIdeal A B i Q = schemeStalkKaehlerAnnihilator f (i Q) := by
  have hm : (schemeStalkKaehlerAnnihilator f (i Q)).map (openAffineStalkEquiv i Q) =
      (differentIdeal A B).map (algebraMap B (Localization.AtPrime Q.asIdeal)) := by
    change (schemeStalkKaehlerAnnihilator f (i Q)).map
      ((Spec.stalkIso (.of B) Q).hom.hom.comp (i.stalkMap Q).hom) = _
    rw [← Ideal.map_map, schemeStalkKaehlerAnnihilator_chart f _ i j hchart Q]
    exact monogenicSchemeStalkKaehlerAnnihilator (K := K) (L := L) hgen Q
  unfold nativeSchemeChartStalkIdeal
  rw [← hm, Ideal.comap_map_of_bijective _ (openAffineStalkEquiv i Q).bijective]

end Ladic
