/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.IntermediateInverseNormalization
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.RamificationInertia.Ramification

/-! Inverse-target normalization specialization.
 The tower A ⊂ C ⊂ B inside the Ree equation field:
A is the quotient polynomial ring, C its normalization in the Borel function
field, and B its normalization in the full equation field. The upper ring is
finite flat over C, so ramification indices multiply. These assertions
concern finite rings, not one-prime localizations. -/

@[expose] public noncomputable section
namespace Ree.RationalEquationField

def reeIntermediateInverseNormalizationToFull (n : ℕ) :
    reeIntermediateInverseNormalization n →ₐ[reeQuotientInversePolynomialRing n] reeQuotientInverseNormalization n :=
  (IsScalarTower.toAlgHom (reeQuotientInversePolynomialRing n) (Base n) (embeddedField n)).mapIntegralClosure

theorem reeIntermediateInverseNormalizationToFull_injective (n : ℕ) :
    Function.Injective (reeIntermediateInverseNormalizationToFull n) := by
  intro x y h
  apply Subtype.ext
  exact (algebraMap (Base n) (embeddedField n)).injective (congrArg Subtype.val h)

instance reeInverseNormalizationTower_algebra (n : ℕ) :
    Algebra (reeIntermediateInverseNormalization n) (reeQuotientInverseNormalization n) :=
  (reeIntermediateInverseNormalizationToFull n).toRingHom.toAlgebra

instance reeInverseNormalizationTower_module (n : ℕ) :
    Module (reeIntermediateInverseNormalization n) (reeQuotientInverseNormalization n) := Algebra.toModule

instance reeInverseNormalizationTower_smul (n : ℕ) :
    SMul (reeIntermediateInverseNormalization n) (reeQuotientInverseNormalization n) := Algebra.toSMul

instance reeInverseNormalizationTower_scalars (n : ℕ) :
    IsScalarTower (reeQuotientInversePolynomialRing n) (reeIntermediateInverseNormalization n)
      (reeQuotientInverseNormalization n) :=
  IsScalarTower.of_algebraMap_eq (fun a => (reeIntermediateInverseNormalizationToFull n).commutes a |>.symm)

instance reeInverseNormalizationTower_torsionFree (n : ℕ) :
    Module.IsTorsionFree (reeIntermediateInverseNormalization n) (reeQuotientInverseNormalization n) :=
  Module.isTorsionFree_iff_algebraMap_injective.mpr (reeIntermediateInverseNormalizationToFull_injective n)

instance reeInverseNormalizationTower_finite (n : ℕ) :
    Module.Finite (reeIntermediateInverseNormalization n) (reeQuotientInverseNormalization n) :=
  Module.Finite.of_restrictScalars_finite (reeQuotientInversePolynomialRing n)
    (reeIntermediateInverseNormalization n) (reeQuotientInverseNormalization n)

instance reeInverseNormalizationTower_flat (n : ℕ) :
    Module.Flat (reeIntermediateInverseNormalization n) (reeQuotientInverseNormalization n) := inferInstance

instance reeIntermediateInverseNormalization_equationAlgebra (n : ℕ) :
    Algebra (reeIntermediateInverseNormalization n) (embeddedField n) :=
  ((algebraMap (Base n) (embeddedField n)).comp
    (reeIntermediateInverseNormalization n).val.toRingHom).toAlgebra

instance reeIntermediateInverseNormalization_equationModule (n : ℕ) :
    Module (reeIntermediateInverseNormalization n) (embeddedField n) := Algebra.toModule

instance reeIntermediateInverseNormalization_equationSMul (n : ℕ) :
    SMul (reeIntermediateInverseNormalization n) (embeddedField n) := Algebra.toSMul

instance reeIntermediateInverseNormalization_borelEquationTower (n : ℕ) :
    IsScalarTower (reeIntermediateInverseNormalization n) (Base n) (embeddedField n) :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

instance reeIntermediateInverseNormalization_fullEquationTower (n : ℕ) :
    IsScalarTower (reeIntermediateInverseNormalization n) (reeQuotientInverseNormalization n) (embeddedField n) :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

instance reeIntermediateInverseNormalization_quotientEquationTower (n : ℕ) :
    IsScalarTower (reeQuotientInversePolynomialRing n) (reeIntermediateInverseNormalization n) (embeddedField n) :=
  IsScalarTower.of_algebraMap_eq (fun a =>
    IsScalarTower.algebraMap_apply (reeQuotientInversePolynomialRing n) (Base n) (embeddedField n) a)

instance reeInverseNormalizationTower_isIntegralClosure (n : ℕ) :
    IsIntegralClosure (reeQuotientInverseNormalization n) (reeIntermediateInverseNormalization n) (embeddedField n) :=
  IsIntegralClosure.tower_top (R := reeQuotientInversePolynomialRing n)

theorem reeInverseNormalizationTower_ramification (n : ℕ)
    (P : Ideal (reeQuotientInverseNormalization n)) (Q : Ideal (reeIntermediateInverseNormalization n))
    [P.LiesOver Q] :
    P.ramificationIdx (reeQuotientInversePolynomialRing n) =
      Q.ramificationIdx (reeQuotientInversePolynomialRing n) *
        P.ramificationIdx (reeIntermediateInverseNormalization n) :=
  Ideal.ramificationIdx_tower (R := reeQuotientInversePolynomialRing n) Q P

end Ree.RationalEquationField
