/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.IntermediateQuotientNormalization
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.RamificationInertia.Ramification

/-! The tower A ⊂ C ⊂ B inside the Ree equation field: A is the quotient
polynomial ring, C its normalization in the Borel function field, and B its
normalization in the full equation field. The upper ring is finite flat over
C, so ramification indices multiply. These assertions concern finite rings,
not one-prime localizations. -/

@[expose] public noncomputable section
namespace Ree.RationalEquationField

def reeIntermediateNormalizationToFull (n : ℕ) :
    reeIntermediateNormalization n →ₐ[reeQuotientPolynomialRing n] reeQuotientNormalization n :=
  (IsScalarTower.toAlgHom (reeQuotientPolynomialRing n) (Base n) (embeddedField n)).mapIntegralClosure

theorem reeIntermediateNormalizationToFull_injective (n : ℕ) :
    Function.Injective (reeIntermediateNormalizationToFull n) := by
  intro x y h
  apply Subtype.ext
  exact (algebraMap (Base n) (embeddedField n)).injective (congrArg Subtype.val h)

instance reeNormalizationTower_algebra (n : ℕ) :
    Algebra (reeIntermediateNormalization n) (reeQuotientNormalization n) :=
  (reeIntermediateNormalizationToFull n).toRingHom.toAlgebra

instance reeNormalizationTower_module (n : ℕ) :
    Module (reeIntermediateNormalization n) (reeQuotientNormalization n) := Algebra.toModule

instance reeNormalizationTower_smul (n : ℕ) :
    SMul (reeIntermediateNormalization n) (reeQuotientNormalization n) := Algebra.toSMul

instance reeNormalizationTower_scalars (n : ℕ) :
    IsScalarTower (reeQuotientPolynomialRing n) (reeIntermediateNormalization n)
      (reeQuotientNormalization n) :=
  IsScalarTower.of_algebraMap_eq (fun a => (reeIntermediateNormalizationToFull n).commutes a |>.symm)

instance reeNormalizationTower_torsionFree (n : ℕ) :
    Module.IsTorsionFree (reeIntermediateNormalization n) (reeQuotientNormalization n) :=
  Module.isTorsionFree_iff_algebraMap_injective.mpr (reeIntermediateNormalizationToFull_injective n)

instance reeNormalizationTower_finite (n : ℕ) :
    Module.Finite (reeIntermediateNormalization n) (reeQuotientNormalization n) :=
  Module.Finite.of_restrictScalars_finite (reeQuotientPolynomialRing n)
    (reeIntermediateNormalization n) (reeQuotientNormalization n)

instance reeNormalizationTower_flat (n : ℕ) :
    Module.Flat (reeIntermediateNormalization n) (reeQuotientNormalization n) := inferInstance

instance reeIntermediateNormalization_equationAlgebra (n : ℕ) :
    Algebra (reeIntermediateNormalization n) (embeddedField n) :=
  ((algebraMap (Base n) (embeddedField n)).comp
    (reeIntermediateNormalization n).val.toRingHom).toAlgebra

instance reeIntermediateNormalization_equationModule (n : ℕ) :
    Module (reeIntermediateNormalization n) (embeddedField n) := Algebra.toModule

instance reeIntermediateNormalization_equationSMul (n : ℕ) :
    SMul (reeIntermediateNormalization n) (embeddedField n) := Algebra.toSMul

instance reeIntermediateNormalization_borelEquationTower (n : ℕ) :
    IsScalarTower (reeIntermediateNormalization n) (Base n) (embeddedField n) :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

instance reeIntermediateNormalization_fullEquationTower (n : ℕ) :
    IsScalarTower (reeIntermediateNormalization n) (reeQuotientNormalization n) (embeddedField n) :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

instance reeIntermediateNormalization_quotientEquationTower (n : ℕ) :
    IsScalarTower (reeQuotientPolynomialRing n) (reeIntermediateNormalization n) (embeddedField n) :=
  IsScalarTower.of_algebraMap_eq (fun a =>
    IsScalarTower.algebraMap_apply (reeQuotientPolynomialRing n) (Base n) (embeddedField n) a)

instance reeNormalizationTower_isIntegralClosure (n : ℕ) :
    IsIntegralClosure (reeQuotientNormalization n) (reeIntermediateNormalization n) (embeddedField n) :=
  IsIntegralClosure.tower_top (R := reeQuotientPolynomialRing n)

theorem reeNormalizationTower_ramification (n : ℕ)
    (P : Ideal (reeQuotientNormalization n)) (Q : Ideal (reeIntermediateNormalization n))
    [P.LiesOver Q] :
    P.ramificationIdx (reeQuotientPolynomialRing n) =
      Q.ramificationIdx (reeQuotientPolynomialRing n) *
        P.ramificationIdx (reeIntermediateNormalization n) :=
  Ideal.ramificationIdx_tower (R := reeQuotientPolynomialRing n) Q P

end Ree.RationalEquationField
