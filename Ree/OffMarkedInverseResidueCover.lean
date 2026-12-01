/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.OffMarkedInverseResiduePrime
public import Ree.NormalizationTowerChart
public import Ree.InverseNormalizationTowerChart
public import Ree.IntermediateGeometricRamification
public import Ree.OffMarkedInverseGeometricRamification

/-! Residue-field lifts of intermediate normalization points. The auxiliary
full prime, field-valued point and contracted maximal base prime are
constructed from the given intermediate point. -/
@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

theorem reeInverseResidueLift_cover_point (n : ℕ) (Q : PrimeSpectrum (reeIntermediateInverseNormalization n)) :
    gluedCoverMap n ((Spec.map (CommRingCat.ofHom (reeInverseResidueLiftMap n Q)) ≫ reeQuotientInverseNormalizationChart n)
      (IsLocalRing.closedPoint (reeInverseResidueLiftPrime n Q).asIdeal.ResidueField)) = reeIntermediateInverseNormalizationChart n Q :=
  Ladic.integralPrimeLift_chart_point (reeIntermediateInverseNormalization n) (reeQuotientInverseNormalization n) Q.asIdeal
    (reeQuotientInverseNormalizationChart n) (reeIntermediateInverseNormalizationChart n) (gluedCoverMap n) (reeInverseNormalizationTowerChart_factor n)

end Ree.RationalEquationField
