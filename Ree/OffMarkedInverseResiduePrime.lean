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

instance reeInverseResidueLift_integral (n : ℕ) :
    Algebra.IsIntegral (reeIntermediateInverseNormalization n) (reeQuotientInverseNormalization n) := by
  letI : Module.Finite (reeIntermediateInverseNormalization n) (reeQuotientInverseNormalization n) := reeInverseNormalizationTower_finite n
  exact Algebra.IsIntegral.of_finite _ _

instance reeInverseResidueLift_faithful (n : ℕ) : FaithfulSMul (reeIntermediateInverseNormalization n) (reeQuotientInverseNormalization n) :=
  (faithfulSMul_iff_algebraMap_injective _ _).mpr (reeIntermediateInverseNormalizationToFull_injective n)

def reeInverseResidueLiftPrime (n : ℕ) (Q : PrimeSpectrum (reeIntermediateInverseNormalization n)) : PrimeSpectrum (reeQuotientInverseNormalization n) :=
  Ladic.integralPrimeLiftSpectrum (reeIntermediateInverseNormalization n) (reeQuotientInverseNormalization n) Q.asIdeal

def reeInverseResidueLiftMap (n : ℕ) (Q : PrimeSpectrum (reeIntermediateInverseNormalization n)) :
    reeQuotientInverseNormalization n →+* (reeInverseResidueLiftPrime n Q).asIdeal.ResidueField :=
  Ladic.integralPrimeLiftResidueMap (reeIntermediateInverseNormalization n) (reeQuotientInverseNormalization n) Q.asIdeal

theorem reeInverseResidueLift_kernel_liesOver (n : ℕ) (Q : PrimeSpectrum (reeIntermediateInverseNormalization n)) :
    (RingHom.ker (reeInverseResidueLiftMap n Q)).LiesOver Q.asIdeal :=
  Ladic.integralPrimeLiftResidueMap_liesOver (reeIntermediateInverseNormalization n) (reeQuotientInverseNormalization n) Q.asIdeal

theorem reeInverseResidueLift_tower_point (n : ℕ) (Q : PrimeSpectrum (reeIntermediateInverseNormalization n)) :
    reeInverseNormalizationTowerMap n (reeInverseResidueLiftPrime n Q) = Q := by
  apply PrimeSpectrum.ext
  exact Ladic.integralPrimeLift_comap (reeIntermediateInverseNormalization n) (reeQuotientInverseNormalization n) Q.asIdeal

end Ree.RationalEquationField
