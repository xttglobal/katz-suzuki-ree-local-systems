/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.MonogenicDifferentIdealSheaf
public import Ladic.OpenKaehlerIdealSheaf
public import Ree.IntermediateNormalizationDifferentKaehler
public import Ree.NormalizationBothChartsCover
public import Ree.IntermediateGlobalStalkDifferentIdeal

/-! The intermediate trace-dual differents glue to a global
quasi-coherent ideal sheaf on the original intermediate curve. Its stalk
ideal is the intrinsic annihilator of the differential stalk map. No
chart compatibility or ReeData hypothesis remains in the construction. -/

@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

private theorem dedekindChart_quasiCompact (B : Type*) [CommRing B] [IsDedekindDomain B]
    {X : Scheme} (i : Spec (.of B) ⟶ X) : QuasiCompact i := by
  infer_instance

instance reeIntermediateNormalizationChart_quasiCompact (n : ℕ) :
    QuasiCompact (reeIntermediateNormalizationChart n) :=
  dedekindChart_quasiCompact (reeIntermediateNormalization n) _

instance reeIntermediateInverseNormalizationChart_quasiCompact (n : ℕ) :
    QuasiCompact (reeIntermediateInverseNormalizationChart n) :=
  dedekindChart_quasiCompact (reeIntermediateInverseNormalization n) _

def reeIntermediateNormalizationDifferentSheaf (n : ℕ) :=
  Ladic.nativeDifferentAffineIdealSheaf (reeQuotientPolynomialRing n) (reeIntermediateNormalization n)

def reeIntermediateInverseNormalizationDifferentSheaf (n : ℕ) :=
  Ladic.nativeDifferentAffineIdealSheaf
    (reeQuotientInversePolynomialRing n) (reeIntermediateInverseNormalization n)

theorem reeIntermediateNormalizationDifferentSheaf_stalk (n : ℕ)
    (Q : PrimeSpectrum (reeIntermediateNormalization n)) :
    Ladic.idealSheafStalk (reeIntermediateNormalizationDifferentSheaf n) Q =
      Ladic.schemeStalkKaehlerAnnihilator
        (reeIntermediateNormalizationChart n ≫ reeIntermediateCurve n) Q :=
  Ladic.monogenicDifferentAffineIdealSheaf_chart (K := reeInvariantInBase n) (L := Base n)
    (reeIntermediateCurve n) (reeIntermediateNormalizationChart n) (reeQuotientAffineBaseChart n)
    (reeIntermediateNormalizationChart_over n) (reeIntermediateNormalization_monogenic n) Q

theorem reeIntermediateInverseNormalizationDifferentSheaf_stalk (n : ℕ)
    (Q : PrimeSpectrum (reeIntermediateInverseNormalization n)) :
    Ladic.idealSheafStalk (reeIntermediateInverseNormalizationDifferentSheaf n) Q =
      Ladic.schemeStalkKaehlerAnnihilator
        (reeIntermediateInverseNormalizationChart n ≫ reeIntermediateCurve n) Q :=
  Ladic.monogenicDifferentAffineIdealSheaf_chart (K := reeInvariantInBase n) (L := Base n)
    (reeIntermediateCurve n) (reeIntermediateInverseNormalizationChart n)
    (reeQuotientInverseAffineBaseChart n) (reeIntermediateInverseNormalizationChart_over n)
    (reeIntermediateInverseNormalization_monogenic n) Q

def reeIntermediateDifferentIdealSheaf (n : ℕ) : (gluedBaseScheme n).IdealSheafData :=
  Ladic.glueOpenIdealSheaves (reeIntermediateNormalizationDifferentSheaf n)
    (reeIntermediateInverseNormalizationDifferentSheaf n)
    (reeIntermediateNormalizationChart n) (reeIntermediateInverseNormalizationChart n)

theorem reeIntermediateDifferentIdealSheaf_ordinary (n : ℕ) :
    (reeIntermediateDifferentIdealSheaf n).comap (reeIntermediateNormalizationChart n) =
      reeIntermediateNormalizationDifferentSheaf n :=
  Ladic.glueOpenKaehlerIdealSheaves_left (reeIntermediateCurve n)
    (reeIntermediateNormalizationChart n) (reeIntermediateInverseNormalizationChart n)
    (reeIntermediateNormalizationDifferentSheaf n) (reeIntermediateInverseNormalizationDifferentSheaf n)
    (reeIntermediateNormalizationDifferentSheaf_stalk n)
    (reeIntermediateInverseNormalizationDifferentSheaf_stalk n)

theorem reeIntermediateDifferentIdealSheaf_inverse (n : ℕ) :
    (reeIntermediateDifferentIdealSheaf n).comap (reeIntermediateInverseNormalizationChart n) =
      reeIntermediateInverseNormalizationDifferentSheaf n :=
  Ladic.glueOpenKaehlerIdealSheaves_right (reeIntermediateCurve n)
    (reeIntermediateNormalizationChart n) (reeIntermediateInverseNormalizationChart n)
    (reeIntermediateNormalizationDifferentSheaf n) (reeIntermediateInverseNormalizationDifferentSheaf n)
    (reeIntermediateNormalizationDifferentSheaf_stalk n)
    (reeIntermediateInverseNormalizationDifferentSheaf_stalk n)

theorem reeIntermediateDifferentIdealSheaf_stalk (n : ℕ) (z : gluedBaseScheme n) :
    Ladic.idealSheafStalk (reeIntermediateDifferentIdealSheaf n) z =
      reeIntermediateDifferentialStalkIdeal n z :=
  Ladic.glueOpenKaehlerIdealSheaves_stalk (reeIntermediateCurve n)
    (reeIntermediateNormalizationChart n) (reeIntermediateInverseNormalizationChart n)
    (reeIntermediateNormalizationDifferentSheaf n) (reeIntermediateInverseNormalizationDifferentSheaf n)
    (reeIntermediateNormalizationDifferentSheaf_stalk n)
    (reeIntermediateInverseNormalizationDifferentSheaf_stalk n)
    (reeIntermediateNormalizationCharts_covered n) z

theorem reeIntermediateDifferentIdealSheaf_unique (n : ℕ) (D : (gluedBaseScheme n).IdealSheafData)
    (hD : ∀ z, Ladic.idealSheafStalk D z = reeIntermediateDifferentialStalkIdeal n z) :
    D = reeIntermediateDifferentIdealSheaf n :=
  Ladic.idealSheafData_eq_of_stalks D _
    (fun z => (hD z).trans (reeIntermediateDifferentIdealSheaf_stalk n z).symm)

end Ree.RationalEquationField
