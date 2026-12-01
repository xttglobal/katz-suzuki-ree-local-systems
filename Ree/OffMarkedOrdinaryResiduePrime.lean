/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.IntegralPrimeLiftCharts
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

instance reeOrdinaryResidueLift_integral (n : ℕ) :
    Algebra.IsIntegral (reeIntermediateNormalization n) (reeQuotientNormalization n) := by
  letI : Module.Finite (reeIntermediateNormalization n) (reeQuotientNormalization n) := reeNormalizationTower_finite n
  exact Algebra.IsIntegral.of_finite _ _

instance reeOrdinaryResidueLift_faithful (n : ℕ) : FaithfulSMul (reeIntermediateNormalization n) (reeQuotientNormalization n) :=
  (faithfulSMul_iff_algebraMap_injective _ _).mpr (reeIntermediateNormalizationToFull_injective n)

def reeOrdinaryResidueLiftPrime (n : ℕ) (Q : PrimeSpectrum (reeIntermediateNormalization n)) : PrimeSpectrum (reeQuotientNormalization n) :=
  Ladic.integralPrimeLiftSpectrum (reeIntermediateNormalization n) (reeQuotientNormalization n) Q.asIdeal

def reeOrdinaryResidueLiftMap (n : ℕ) (Q : PrimeSpectrum (reeIntermediateNormalization n)) :
    reeQuotientNormalization n →+* (reeOrdinaryResidueLiftPrime n Q).asIdeal.ResidueField :=
  Ladic.integralPrimeLiftResidueMap (reeIntermediateNormalization n) (reeQuotientNormalization n) Q.asIdeal

theorem reeOrdinaryResidueLift_kernel_liesOver (n : ℕ) (Q : PrimeSpectrum (reeIntermediateNormalization n)) :
    (RingHom.ker (reeOrdinaryResidueLiftMap n Q)).LiesOver Q.asIdeal :=
  Ladic.integralPrimeLiftResidueMap_liesOver (reeIntermediateNormalization n) (reeQuotientNormalization n) Q.asIdeal

theorem reeOrdinaryResidueLift_tower_point (n : ℕ) (Q : PrimeSpectrum (reeIntermediateNormalization n)) :
    reeNormalizationTowerMap n (reeOrdinaryResidueLiftPrime n Q) = Q := by
  apply PrimeSpectrum.ext
  exact Ladic.integralPrimeLift_comap (reeIntermediateNormalization n) (reeQuotientNormalization n) Q.asIdeal

end Ree.RationalEquationField
