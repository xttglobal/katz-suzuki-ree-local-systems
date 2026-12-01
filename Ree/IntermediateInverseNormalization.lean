/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.QuotientInversePolynomialNormalization
public import Ree.IntermediateQuotientEtale

/-! The inverse-target intermediate normalization uses the full-quotient inverse
polynomial ring as the full normalization, inside the Borel function field k(t). This
supplies the middle ring for the ramification tower, without treating a single
localized source ring as finite. -/

@[expose] public noncomputable section
namespace Ree.RationalEquationField

instance reeQuotientInversePolynomialRing_borelInvariantAlgebra (n : ℕ) :
    Algebra (reeQuotientInversePolynomialRing n) (reeInvariantInBase n) :=
  ((reeInvariantInBaseEquiv n).symm.toRingHom.comp
    (reeQuotientInversePolynomialRing n).val.toRingHom).toAlgebra

instance reeQuotientInversePolynomialRing_borelInvariantModule (n : ℕ) :
    Module (reeQuotientInversePolynomialRing n) (reeInvariantInBase n) := Algebra.toModule

instance reeQuotientInversePolynomialRing_borelInvariantSMul (n : ℕ) :
    SMul (reeQuotientInversePolynomialRing n) (reeInvariantInBase n) := Algebra.toSMul

instance reeQuotientInversePolynomialRing_borelInvariantFraction (n : ℕ) :
    IsFractionRing (reeQuotientInversePolynomialRing n) (reeInvariantInBase n) :=
  IsFractionRing.of_algEquiv
    { (reeInvariantInBaseEquiv n).symm.toRingEquiv with commutes' := fun _ => rfl }

instance reeQuotientInversePolynomialRing_borelAlgebra (n : ℕ) :
    Algebra (reeQuotientInversePolynomialRing n) (Base n) :=
  ((algebraMap (reeInvariantInBase n) (Base n)).comp
    (algebraMap (reeQuotientInversePolynomialRing n) (reeInvariantInBase n))).toAlgebra

instance reeQuotientInversePolynomialRing_borelModule (n : ℕ) :
    Module (reeQuotientInversePolynomialRing n) (Base n) := Algebra.toModule

instance reeQuotientInversePolynomialRing_borelSMul (n : ℕ) :
    SMul (reeQuotientInversePolynomialRing n) (Base n) := Algebra.toSMul

instance reeQuotientInversePolynomialRing_borelTower (n : ℕ) :
    IsScalarTower (reeQuotientInversePolynomialRing n) (reeInvariantInBase n) (Base n) :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

instance reeQuotientInversePolynomialRing_borelTorsionFree (n : ℕ) :
    Module.IsTorsionFree (reeQuotientInversePolynomialRing n) (Base n) :=
  Module.isTorsionFree_iff_algebraMap_injective.mpr
    (Subtype.val_injective.comp ((reeInvariantInBaseEquiv n).symm.injective.comp Subtype.val_injective))

instance reeQuotientInversePolynomialRing_borelEquationTower (n : ℕ) :
    IsScalarTower (reeQuotientInversePolynomialRing n) (Base n) (embeddedField n) :=
  IsScalarTower.of_algebraMap_eq (fun a =>
    (congrArg (fun z : reeInvariantField n => (z : embeddedField n))
      ((reeInvariantInBaseEquiv n).apply_symm_apply (a : reeInvariantField n))).symm)

abbrev reeIntermediateInverseNormalization (n : ℕ) :=
  integralClosure (reeQuotientInversePolynomialRing n) (Base n)

instance reeIntermediateInverseNormalization_algebra (n : ℕ) :
    Algebra (reeQuotientInversePolynomialRing n) (reeIntermediateInverseNormalization n) := Subalgebra.algebra _

instance reeIntermediateInverseNormalization_module (n : ℕ) :
    Module (reeQuotientInversePolynomialRing n) (reeIntermediateInverseNormalization n) := Algebra.toModule

instance reeIntermediateInverseNormalization_smul (n : ℕ) :
    SMul (reeQuotientInversePolynomialRing n) (reeIntermediateInverseNormalization n) := Algebra.toSMul

instance reeIntermediateInverseNormalization_borelAlgebra (n : ℕ) :
    Algebra (reeIntermediateInverseNormalization n) (Base n) :=
  (reeIntermediateInverseNormalization n).val.toRingHom.toAlgebra

instance reeIntermediateInverseNormalization_borelModule (n : ℕ) :
    Module (reeIntermediateInverseNormalization n) (Base n) := Algebra.toModule

instance reeIntermediateInverseNormalization_borelSMul (n : ℕ) :
    SMul (reeIntermediateInverseNormalization n) (Base n) := Algebra.toSMul

instance reeIntermediateInverseNormalization_borelTower (n : ℕ) :
    IsScalarTower (reeQuotientInversePolynomialRing n) (reeIntermediateInverseNormalization n) (Base n) :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

instance reeIntermediateInverseNormalization_isIntegralClosure (n : ℕ) :
    IsIntegralClosure (reeIntermediateInverseNormalization n) (reeQuotientInversePolynomialRing n) (Base n) where
  algebraMap_injective := Subtype.val_injective
  isIntegral_iff {x} := ⟨fun h => ⟨⟨x, h⟩, rfl⟩, by rintro ⟨y, rfl⟩; exact y.property⟩

instance reeIntermediateInverseNormalization_finite (n : ℕ) :
    Module.Finite (reeQuotientInversePolynomialRing n) (reeIntermediateInverseNormalization n) :=
  IsIntegralClosure.finite (reeQuotientInversePolynomialRing n) (reeInvariantInBase n)
    (Base n) (reeIntermediateInverseNormalization n)

instance reeIntermediateInverseNormalization_free (n : ℕ) :
    Module.Free (reeQuotientInversePolynomialRing n) (reeIntermediateInverseNormalization n) :=
  IsIntegralClosure.module_free (reeQuotientInversePolynomialRing n) (reeInvariantInBase n)
    (Base n) (reeIntermediateInverseNormalization n)

instance reeIntermediateInverseNormalization_fractionRing (n : ℕ) :
    IsFractionRing (reeIntermediateInverseNormalization n) (Base n) :=
  IsIntegralClosure.isFractionRing_of_finite_extension (reeQuotientInversePolynomialRing n)
    (reeInvariantInBase n) (Base n) (reeIntermediateInverseNormalization n)

instance reeIntermediateInverseNormalization_dedekind (n : ℕ) : IsDedekindDomain (reeIntermediateInverseNormalization n) :=
  IsIntegralClosure.isDedekindDomain (reeQuotientInversePolynomialRing n) (reeInvariantInBase n)
    (Base n) (reeIntermediateInverseNormalization n)

theorem reeIntermediateInverseNormalization_degree (n : ℕ) :
    Module.finrank (reeQuotientInversePolynomialRing n) (reeIntermediateInverseNormalization n) = q n ^ 3 + 1 :=
  (IsIntegralClosure.rank (reeQuotientInversePolynomialRing n) (reeInvariantInBase n)
    (Base n) (reeIntermediateInverseNormalization n)).trans (reeIntermediateField_degree n)

end Ree.RationalEquationField
