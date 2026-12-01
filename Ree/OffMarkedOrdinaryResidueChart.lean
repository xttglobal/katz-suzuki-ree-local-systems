/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.OffMarkedOrdinaryResidueCover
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

theorem reeOrdinaryResidueLift_quotient_point (n : ℕ) (Q : PrimeSpectrum (reeIntermediateNormalization n)) :
    reeQuotientCurve n ((Spec.map (CommRingCat.ofHom (reeOrdinaryResidueLiftMap n Q)) ≫ reeQuotientNormalizationChart n)
      (IsLocalRing.closedPoint (reeOrdinaryResidueLiftPrime n Q).asIdeal.ResidueField)) =
        reeIntermediateCurve n (reeIntermediateNormalizationChart n Q) := by
  have ht := congrArg (fun f => f
    ((Spec.map (CommRingCat.ofHom (reeOrdinaryResidueLiftMap n Q)) ≫ reeQuotientNormalizationChart n)
      (IsLocalRing.closedPoint (reeOrdinaryResidueLiftPrime n Q).asIdeal.ResidueField)))
        (reeIntermediateCurve_factor n)
  exact ht.symm.trans (congrArg (fun y => reeIntermediateCurve n y) (reeOrdinaryResidueLift_cover_point n Q))

end Ree.RationalEquationField
