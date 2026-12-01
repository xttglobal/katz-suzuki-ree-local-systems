/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.MonogenicDifferentIdealSheaf
public import Ladic.DvrIdealQuotientLength

/-! Transport exact localized different annihilator comparisons to
original affine and scheme stalks, without full monogenicity. -/
@[expose] public noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry
universe u
set_option backward.isDefEq.respectTransparency false

theorem specKaehlerAnnihilator_eq_globalBase {A B : Type u}
    [CommRing A] [CommRing B] [Algebra A B] (Q : PrimeSpectrum B) :
    (schemeStalkKaehlerAnnihilator (Spec.map (CommRingCat.ofHom (algebraMap A B))) Q).map
      (Spec.stalkIso (.of B) Q).hom.hom =
        Module.annihilator (Localization.AtPrime Q.asIdeal) Ω[Localization.AtPrime Q.asIdeal⁄A] := by
  rw [schemeStalkKaehlerAnnihilator_Spec]
  let p := Q.comap (algebraMap A B)
  let α := Localization.localRingHom p.asIdeal Q.asIdeal (algebraMap A B) rfl
  letI : Algebra (Localization.AtPrime p.asIdeal) (Localization.AtPrime Q.asIdeal) := α.toAlgebra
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
  exact (kaehlerUnramifiedBaseEquiv A (Localization.AtPrime p.asIdeal)
    (Localization.AtPrime Q.asIdeal)).symm.annihilator_eq

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
  [IsDomain A] [IsIntegrallyClosed A] [IsDedekindDomain B] [Module.IsTorsionFree A B]

theorem nativeSchemeChartStalkIdeal_eq_of_localized_annihilator {X Y : Scheme.{u}}
    (f : X ⟶ Y) (i : Spec (.of B) ⟶ X) (j : Spec (.of A) ⟶ Y)
    [IsOpenImmersion i] [IsOpenImmersion j]
    (hchart : i ≫ f = Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ j)
    (Q : PrimeSpectrum B)
    (hann : (differentIdeal A B).map (algebraMap B (Localization.AtPrime Q.asIdeal)) =
      Module.annihilator (Localization.AtPrime Q.asIdeal) Ω[Localization.AtPrime Q.asIdeal⁄A]) :
    nativeSchemeChartStalkIdeal A B i Q = schemeStalkKaehlerAnnihilator f (i Q) := by
  have hm : (schemeStalkKaehlerAnnihilator f (i Q)).map (openAffineStalkEquiv i Q) =
      (differentIdeal A B).map (algebraMap B (Localization.AtPrime Q.asIdeal)) := by
    change (schemeStalkKaehlerAnnihilator f (i Q)).map
      ((Spec.stalkIso (.of B) Q).hom.hom.comp (i.stalkMap Q).hom) = _
    rw [← Ideal.map_map, schemeStalkKaehlerAnnihilator_chart f _ i j hchart Q]
    exact (specKaehlerAnnihilator_eq_globalBase Q).trans hann.symm
  unfold nativeSchemeChartStalkIdeal
  rw [← hm, Ideal.comap_map_of_bijective _ (openAffineStalkEquiv i Q).bijective]

theorem nativeDifferentAffineIdealSheaf_stalk_of_localized_annihilator (Q : PrimeSpectrum B)
    (hann : (differentIdeal A B).map (algebraMap B (Localization.AtPrime Q.asIdeal)) =
      Module.annihilator (Localization.AtPrime Q.asIdeal) Ω[Localization.AtPrime Q.asIdeal⁄A]) :
    idealSheafStalk (nativeDifferentAffineIdealSheaf A B) Q =
      schemeStalkKaehlerAnnihilator (Spec.map (CommRingCat.ofHom (algebraMap A B))) Q := by
  let e := (Spec.stalkIso (.of B) Q).commRingCatIsoToRingEquiv
  apply e.idealComapOrderIso.symm.injective
  change (idealSheafStalk (affineIdealSheaf (.of B) (differentIdeal A B)) Q).map
      (Spec.stalkIso (.of B) Q).hom.hom = _
  rw [affineIdealSheaf_stalk]
  exact hann.trans (specKaehlerAnnihilator_eq_globalBase Q).symm

theorem arrowKaehler_annihilator_comp_of_middle_zero {R S T : CommRingCat.{u}}
    (f : R ⟶ S) (g : S ⟶ T)
    (h : Module.length S (CommRingCat.KaehlerDifferential f) = 0) :
    arrowKaehlerAnnihilator (f ≫ g) = arrowKaehlerAnnihilator g := by
  letI := f.hom.toAlgebra
  letI := g.hom.toAlgebra
  letI := (f ≫ g).hom.toAlgebra
  letI : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq' rfl
  letI : Algebra.FormallyUnramified R S := ⟨Module.length_eq_zero_iff.mp h⟩
  exact (kaehlerUnramifiedBaseEquiv R S T).annihilator_eq

theorem schemeStalkKaehlerAnnihilator_comp_of_middle_zero {X Y Z : Scheme.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Z) (x : X)
    (h : schemeStalkDifferentialLength g (f x) = 0) :
    schemeStalkKaehlerAnnihilator (f ≫ g) x = schemeStalkKaehlerAnnihilator f x := by
  unfold schemeStalkDifferentialLength at h
  unfold schemeStalkKaehlerAnnihilator
  rw [Scheme.Hom.stalkMap_comp]
  exact arrowKaehler_annihilator_comp_of_middle_zero (g.stalkMap (f x)) (f.stalkMap x) h

theorem schemeStalkKaehlerAnnihilatorLength_precomp_open {X Y U : Scheme.{u}}
    (i : U ⟶ X) [IsOpenImmersion i] (f : X ⟶ Y) (x : U) :
    schemeStalkKaehlerAnnihilatorLength f (i x) =
      schemeStalkKaehlerAnnihilatorLength (i ≫ f) x := by
  haveI : IsIso (i.stalkMap x) :=
    (IsOpenImmersion.iff_isIso_stalkMap.mp ‹IsOpenImmersion i›).2 x
  let e := (asIso (i.stalkMap x)).commRingCatIsoToRingEquiv
  unfold schemeStalkKaehlerAnnihilatorLength
  rw [← ringEquiv_ideal_quotient_length e]
  change Module.length (U.presheaf.stalk x)
    ((U.presheaf.stalk x) ⧸ (schemeStalkKaehlerAnnihilator f (i x)).map (i.stalkMap x).hom) = _
  rw [schemeStalkKaehlerAnnihilator_precomp_open]

end Ladic
