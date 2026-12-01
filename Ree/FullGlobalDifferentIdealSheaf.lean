/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.FullNativeDifferentStalk
public import Ladic.OpenKaehlerIdealSheaf

/-! The original full trace-dual differents glue on the original source
curve. Every stalk ideal equals the full differential annihilator. No
overlap, chart, or full monogenicity input remains. -/
@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

private theorem affineNativeDifferent_stalk_from_chart_ideal
    {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
    [IsDomain A] [IsIntegrallyClosed A] [IsDedekindDomain B] [Module.IsTorsionFree A B]
    {X Y : Scheme} (f : X ⟶ Y) (i : Spec (.of B) ⟶ X) (j : Spec (.of A) ⟶ Y)
    [IsOpenImmersion i] [IsOpenImmersion j]
    (hs : i ≫ f = Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ j)
    (Q : PrimeSpectrum B)
    (hi : Ladic.nativeSchemeChartStalkIdeal A B i Q =
      Ladic.schemeStalkKaehlerAnnihilator f (i Q)) :
    Ladic.idealSheafStalk (Ladic.nativeDifferentAffineIdealSheaf A B) Q =
      Ladic.schemeStalkKaehlerAnnihilator (i ≫ f) Q := by
  have hm : (Ladic.schemeStalkKaehlerAnnihilator f (i Q)).map (Ladic.openAffineStalkEquiv i Q) =
      (differentIdeal A B).map (algebraMap B (Localization.AtPrime Q.asIdeal)) := by
    rw [← hi]
    unfold Ladic.nativeSchemeChartStalkIdeal
    exact Ideal.map_comap_of_surjective _ (Ladic.openAffineStalkEquiv i Q).surjective _
  have ht : (Ladic.schemeStalkKaehlerAnnihilator f (i Q)).map (Ladic.openAffineStalkEquiv i Q) =
      Module.annihilator (Localization.AtPrime Q.asIdeal) Ω[Localization.AtPrime Q.asIdeal⁄A] := by
    change (Ladic.schemeStalkKaehlerAnnihilator f (i Q)).map
      ((Spec.stalkIso (.of B) Q).hom.hom.comp (i.stalkMap Q).hom) = _
    rw [← Ideal.map_map, Ladic.schemeStalkKaehlerAnnihilator_chart f _ i j hs Q]
    exact Ladic.specKaehlerAnnihilator_eq_globalBase Q
  rw [hs, Ladic.schemeStalkKaehlerAnnihilator_postcomp_open]
  exact Ladic.nativeDifferentAffineIdealSheaf_stalk_of_localized_annihilator Q (hm.symm.trans ht)

private theorem dedekindChart_quasiCompact (B : Type*) [CommRing B] [IsDedekindDomain B]
    {X : Scheme} (i : Spec (.of B) ⟶ X) : QuasiCompact i := by
  infer_instance

instance reeFullNormalizationChart_quasiCompact (n : ℕ) :
    QuasiCompact (reeQuotientNormalizationChart n) :=
  dedekindChart_quasiCompact (reeQuotientNormalization n) _

instance reeFullInverseNormalizationChart_quasiCompact (n : ℕ) :
    QuasiCompact (reeQuotientInverseNormalizationChart n) :=
  dedekindChart_quasiCompact (reeQuotientInverseNormalization n) _

def reeFullNormalizationDifferentSheaf (n : ℕ) :=
  Ladic.nativeDifferentAffineIdealSheaf (reeQuotientPolynomialRing n) (reeQuotientNormalization n)

def reeFullInverseNormalizationDifferentSheaf (n : ℕ) :=
  Ladic.nativeDifferentAffineIdealSheaf
    (reeQuotientInversePolynomialRing n) (reeQuotientInverseNormalization n)

theorem reeFullNormalizationDifferentSheaf_stalk (n : ℕ)
    (Q : PrimeSpectrum (reeQuotientNormalization n)) :
    Ladic.idealSheafStalk (reeFullNormalizationDifferentSheaf n) Q =
      Ladic.schemeStalkKaehlerAnnihilator
        (reeQuotientNormalizationChart n ≫ reeQuotientCurve n) Q  :=
  affineNativeDifferent_stalk_from_chart_ideal
    (reeQuotientCurve n) (reeQuotientNormalizationChart n) (reeQuotientAffineBaseChart n)
    (reeQuotientNormalizationChart_over n) Q (reeOrdinaryFull_native_stalk_comparison n Q).1

theorem reeFullInverseNormalizationDifferentSheaf_stalk (n : ℕ)
    (Q : PrimeSpectrum (reeQuotientInverseNormalization n)) :
    Ladic.idealSheafStalk (reeFullInverseNormalizationDifferentSheaf n) Q =
      Ladic.schemeStalkKaehlerAnnihilator
        (reeQuotientInverseNormalizationChart n ≫ reeQuotientCurve n) Q  :=
  affineNativeDifferent_stalk_from_chart_ideal
    (reeQuotientCurve n) (reeQuotientInverseNormalizationChart n) (reeQuotientInverseAffineBaseChart n)
    (reeQuotientInverseNormalizationChart_over n) Q (reeInverseFull_native_stalk_comparison n Q).1

def reeFullDifferentIdealSheaf (n : ℕ) : (gluedScheme n).IdealSheafData :=
  Ladic.glueOpenIdealSheaves (reeFullNormalizationDifferentSheaf n)
    (reeFullInverseNormalizationDifferentSheaf n)
    (reeQuotientNormalizationChart n) (reeQuotientInverseNormalizationChart n)

theorem reeFullDifferentIdealSheaf_ordinary (n : ℕ) :
    (reeFullDifferentIdealSheaf n).comap (reeQuotientNormalizationChart n) =
      reeFullNormalizationDifferentSheaf n :=
  Ladic.glueOpenKaehlerIdealSheaves_left (reeQuotientCurve n)
    (reeQuotientNormalizationChart n) (reeQuotientInverseNormalizationChart n)
    (reeFullNormalizationDifferentSheaf n) (reeFullInverseNormalizationDifferentSheaf n)
    (reeFullNormalizationDifferentSheaf_stalk n)
    (reeFullInverseNormalizationDifferentSheaf_stalk n)

theorem reeFullDifferentIdealSheaf_inverse (n : ℕ) :
    (reeFullDifferentIdealSheaf n).comap (reeQuotientInverseNormalizationChart n) =
      reeFullInverseNormalizationDifferentSheaf n :=
  Ladic.glueOpenKaehlerIdealSheaves_right (reeQuotientCurve n)
    (reeQuotientNormalizationChart n) (reeQuotientInverseNormalizationChart n)
    (reeFullNormalizationDifferentSheaf n) (reeFullInverseNormalizationDifferentSheaf n)
    (reeFullNormalizationDifferentSheaf_stalk n)
    (reeFullInverseNormalizationDifferentSheaf_stalk n)

theorem reeFullDifferentIdealSheaf_stalk (n : ℕ) (z : gluedScheme n) :
    Ladic.idealSheafStalk (reeFullDifferentIdealSheaf n) z =
      Ladic.schemeStalkKaehlerAnnihilator (reeQuotientCurve n) z :=
  Ladic.glueOpenKaehlerIdealSheaves_stalk (reeQuotientCurve n)
    (reeQuotientNormalizationChart n) (reeQuotientInverseNormalizationChart n)
    (reeFullNormalizationDifferentSheaf n) (reeFullInverseNormalizationDifferentSheaf n)
    (reeFullNormalizationDifferentSheaf_stalk n)
    (reeFullInverseNormalizationDifferentSheaf_stalk n)
    (reeQuotientNormalizationCharts_covered n) z

theorem reeFullDifferentIdealSheaf_unique (n : ℕ) (D : (gluedScheme n).IdealSheafData)
    (hD : ∀ z, Ladic.idealSheafStalk D z = Ladic.schemeStalkKaehlerAnnihilator (reeQuotientCurve n) z) :
    D = reeFullDifferentIdealSheaf n :=
  Ladic.idealSheafData_eq_of_stalks D _
    (fun z => (hD z).trans (reeFullDifferentIdealSheaf_stalk n z).symm)

end Ree.RationalEquationField
