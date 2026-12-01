/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.QuotientPolynomialNormalization
public import Ree.IntermediateQuotientEtale

/-! The intermediate normalization uses the same full-quotient
polynomial ring as the full normalization, inside the Borel function
field k(t). This supplies the middle ring for the ramification tower,
without treating a single localized source ring as finite. -/

@[expose] public noncomputable section
namespace Ree.RationalEquationField

instance reeQuotientPolynomialRing_borelInvariantAlgebra (n : ℕ) :
    Algebra (reeQuotientPolynomialRing n) (reeInvariantInBase n) :=
  ((reeInvariantInBaseEquiv n).symm.toRingHom.comp
    (reeQuotientPolynomialRing n).val.toRingHom).toAlgebra

instance reeQuotientPolynomialRing_borelInvariantModule (n : ℕ) :
    Module (reeQuotientPolynomialRing n) (reeInvariantInBase n) := Algebra.toModule

instance reeQuotientPolynomialRing_borelInvariantSMul (n : ℕ) :
    SMul (reeQuotientPolynomialRing n) (reeInvariantInBase n) := Algebra.toSMul

instance reeQuotientPolynomialRing_borelInvariantFraction (n : ℕ) :
    IsFractionRing (reeQuotientPolynomialRing n) (reeInvariantInBase n) :=
  IsFractionRing.of_algEquiv
    { (reeInvariantInBaseEquiv n).symm.toRingEquiv with commutes' := fun _ => rfl }

instance reeQuotientPolynomialRing_borelAlgebra (n : ℕ) :
    Algebra (reeQuotientPolynomialRing n) (Base n) :=
  ((algebraMap (reeInvariantInBase n) (Base n)).comp
    (algebraMap (reeQuotientPolynomialRing n) (reeInvariantInBase n))).toAlgebra

instance reeQuotientPolynomialRing_borelModule (n : ℕ) :
    Module (reeQuotientPolynomialRing n) (Base n) := Algebra.toModule

instance reeQuotientPolynomialRing_borelSMul (n : ℕ) :
    SMul (reeQuotientPolynomialRing n) (Base n) := Algebra.toSMul

instance reeQuotientPolynomialRing_borelTower (n : ℕ) :
    IsScalarTower (reeQuotientPolynomialRing n) (reeInvariantInBase n) (Base n) :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

instance reeQuotientPolynomialRing_borelTorsionFree (n : ℕ) :
    Module.IsTorsionFree (reeQuotientPolynomialRing n) (Base n) :=
  Module.isTorsionFree_iff_algebraMap_injective.mpr
    (Subtype.val_injective.comp ((reeInvariantInBaseEquiv n).symm.injective.comp Subtype.val_injective))

instance reeQuotientPolynomialRing_borelEquationTower (n : ℕ) :
    IsScalarTower (reeQuotientPolynomialRing n) (Base n) (embeddedField n) :=
  IsScalarTower.of_algebraMap_eq (fun a =>
    (congrArg (fun z : reeInvariantField n => (z : embeddedField n))
      ((reeInvariantInBaseEquiv n).apply_symm_apply (a : reeInvariantField n))).symm)

abbrev reeIntermediateNormalization (n : ℕ) :=
  integralClosure (reeQuotientPolynomialRing n) (Base n)

instance reeIntermediateNormalization_algebra (n : ℕ) :
    Algebra (reeQuotientPolynomialRing n) (reeIntermediateNormalization n) := Subalgebra.algebra _

instance reeIntermediateNormalization_module (n : ℕ) :
    Module (reeQuotientPolynomialRing n) (reeIntermediateNormalization n) := Algebra.toModule

instance reeIntermediateNormalization_smul (n : ℕ) :
    SMul (reeQuotientPolynomialRing n) (reeIntermediateNormalization n) := Algebra.toSMul

instance reeIntermediateNormalization_borelAlgebra (n : ℕ) :
    Algebra (reeIntermediateNormalization n) (Base n) :=
  (reeIntermediateNormalization n).val.toRingHom.toAlgebra

instance reeIntermediateNormalization_borelModule (n : ℕ) :
    Module (reeIntermediateNormalization n) (Base n) := Algebra.toModule

instance reeIntermediateNormalization_borelSMul (n : ℕ) :
    SMul (reeIntermediateNormalization n) (Base n) := Algebra.toSMul

instance reeIntermediateNormalization_borelTower (n : ℕ) :
    IsScalarTower (reeQuotientPolynomialRing n) (reeIntermediateNormalization n) (Base n) :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

instance reeIntermediateNormalization_isIntegralClosure (n : ℕ) :
    IsIntegralClosure (reeIntermediateNormalization n) (reeQuotientPolynomialRing n) (Base n) where
  algebraMap_injective := Subtype.val_injective
  isIntegral_iff {x} := ⟨fun h => ⟨⟨x, h⟩, rfl⟩, by rintro ⟨y, rfl⟩; exact y.property⟩

instance reeIntermediateNormalization_finite (n : ℕ) :
    Module.Finite (reeQuotientPolynomialRing n) (reeIntermediateNormalization n) :=
  IsIntegralClosure.finite (reeQuotientPolynomialRing n) (reeInvariantInBase n)
    (Base n) (reeIntermediateNormalization n)

instance reeIntermediateNormalization_free (n : ℕ) :
    Module.Free (reeQuotientPolynomialRing n) (reeIntermediateNormalization n) :=
  IsIntegralClosure.module_free (reeQuotientPolynomialRing n) (reeInvariantInBase n)
    (Base n) (reeIntermediateNormalization n)

instance reeIntermediateNormalization_fractionRing (n : ℕ) :
    IsFractionRing (reeIntermediateNormalization n) (Base n) :=
  IsIntegralClosure.isFractionRing_of_finite_extension (reeQuotientPolynomialRing n)
    (reeInvariantInBase n) (Base n) (reeIntermediateNormalization n)

instance reeIntermediateNormalization_dedekind (n : ℕ) : IsDedekindDomain (reeIntermediateNormalization n) :=
  IsIntegralClosure.isDedekindDomain (reeQuotientPolynomialRing n) (reeInvariantInBase n)
    (Base n) (reeIntermediateNormalization n)

theorem reeIntermediateNormalization_degree (n : ℕ) :
    Module.finrank (reeQuotientPolynomialRing n) (reeIntermediateNormalization n) = q n ^ 3 + 1 :=
  (IsIntegralClosure.rank (reeQuotientPolynomialRing n) (reeInvariantInBase n)
    (Base n) (reeIntermediateNormalization n)).trans (reeIntermediateField_degree n)

end Ree.RationalEquationField
