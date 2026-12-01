/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.GrossRationalQuotient
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import Mathlib.RingTheory.Localization.Integral

/-! The integral closure of the quotient polynomial ring in the Ree
equation field. It is a finite free Dedekind algebra, with the original
equation field as its fraction field. The polynomial ring is a subalgebra
of the full invariant field, avoiding the different Borel polynomial
action on the same abstract rational-function field. -/

@[expose] public noncomputable section
namespace Ree.RationalEquationField
open Polynomial

def reeQuotientPolynomialRing (n : ℕ) : Subalgebra (LaurentTower.Constants n) (reeInvariantField n) :=
  Algebra.adjoin (LaurentTower.Constants n) {reeQuotientCoordinate n}

instance reeQuotientPolynomialRing_invariantAlgebra (n : ℕ) :
    Algebra (reeQuotientPolynomialRing n) (reeInvariantField n) :=
  (reeQuotientPolynomialRing n).val.toRingHom.toAlgebra

instance reeQuotientPolynomialRing_invariantModule (n : ℕ) :
    Module (reeQuotientPolynomialRing n) (reeInvariantField n) := Algebra.toModule

instance reeQuotientPolynomialRing_invariantSMul (n : ℕ) :
    SMul (reeQuotientPolynomialRing n) (reeInvariantField n) := Algebra.toSMul

instance reeQuotientPolynomialRing_invariantFaithful (n : ℕ) :
    FaithfulSMul (reeQuotientPolynomialRing n) (reeInvariantField n) :=
  (faithfulSMul_iff_algebraMap_injective _ _).mpr Subtype.val_injective

def reeQuotientPolynomialEquiv (n : ℕ) :
    Polynomial (LaurentTower.Constants n) ≃ₐ[LaurentTower.Constants n] reeQuotientPolynomialRing n :=
  Polynomial.algEquivOfTranscendental _ _ (reeQuotientCoordinate_transcendental n)

theorem reeQuotientPolynomialEquiv_X (n : ℕ) :
    (reeQuotientPolynomialEquiv n X : reeInvariantField n) = reeQuotientCoordinate n := by
  exact congrArg (fun x : reeQuotientPolynomialRing n => (x : reeInvariantField n))
    (Polynomial.algEquivOfTranscendental_apply_X _ _ (reeQuotientCoordinate_transcendental n))

theorem reeQuotientPolynomialEquiv_apply (n : ℕ) (P : Polynomial (LaurentTower.Constants n)) :
    (reeQuotientPolynomialEquiv n P : reeInvariantField n) =
      reeInvariantRationalEquiv n (algebraMap (Polynomial (LaurentTower.Constants n)) (Base n) P) := by
  have he : (reeQuotientPolynomialRing n).val.comp (reeQuotientPolynomialEquiv n).toAlgHom =
      (reeInvariantRationalEquiv n).toAlgHom.comp
        (IsScalarTower.toAlgHom (LaurentTower.Constants n) (Polynomial (LaurentTower.Constants n)) (Base n)) := by
    apply Polynomial.algHom_ext
    exact reeQuotientPolynomialEquiv_X n
  exact AlgHom.congr_fun he P

instance reeQuotientPolynomialRing_principal (n : ℕ) : IsPrincipalIdealRing (reeQuotientPolynomialRing n) :=
  IsPrincipalIdealRing.of_surjective (reeQuotientPolynomialEquiv n).toRingHom
    (reeQuotientPolynomialEquiv n).surjective

instance reeQuotientPolynomialRing_fractionRing (n : ℕ) :
    IsFractionRing (reeQuotientPolynomialRing n) (reeInvariantField n) := by
  apply IsFractionRing.of_field (R := reeQuotientPolynomialRing n) (K := reeInvariantField n)
  intro z
  let f := (reeInvariantRationalEquiv n).symm z
  refine ⟨reeQuotientPolynomialEquiv n f.num, reeQuotientPolynomialEquiv n f.denom, ?_⟩
  symm
  change (reeQuotientPolynomialEquiv n f.num : reeInvariantField n) /
    (reeQuotientPolynomialEquiv n f.denom : reeInvariantField n) = z
  rw [reeQuotientPolynomialEquiv_apply, reeQuotientPolynomialEquiv_apply,
    ← map_div₀, RatFunc.num_div_denom]
  exact (reeInvariantRationalEquiv n).apply_symm_apply z

instance reeQuotientPolynomialRing_equationAlgebra (n : ℕ) :
    Algebra (reeQuotientPolynomialRing n) (embeddedField n) :=
  ((reeInvariantField n).val.toRingHom.comp (reeQuotientPolynomialRing n).val.toRingHom).toAlgebra

instance reeQuotientPolynomialRing_equationModule (n : ℕ) :
    Module (reeQuotientPolynomialRing n) (embeddedField n) := Algebra.toModule

instance reeQuotientPolynomialRing_equationSMul (n : ℕ) :
    SMul (reeQuotientPolynomialRing n) (embeddedField n) := Algebra.toSMul

instance reeQuotientPolynomialRing_equationTorsionFree (n : ℕ) :
    Module.IsTorsionFree (reeQuotientPolynomialRing n) (embeddedField n) :=
  (Module.isTorsionFree_iff_algebraMap_injective).mpr
    (Subtype.val_injective.comp Subtype.val_injective)

instance reeQuotientPolynomialRing_equationTower (n : ℕ) :
    IsScalarTower (reeQuotientPolynomialRing n) (reeInvariantField n) (embeddedField n) :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

abbrev reeQuotientNormalization (n : ℕ) :=
  integralClosure (reeQuotientPolynomialRing n) (embeddedField n)

instance reeQuotientNormalization_algebra (n : ℕ) :
    Algebra (reeQuotientPolynomialRing n) (reeQuotientNormalization n) :=
  Subalgebra.algebra _

instance reeQuotientNormalization_module (n : ℕ) :
    Module (reeQuotientPolynomialRing n) (reeQuotientNormalization n) := Algebra.toModule

instance reeQuotientNormalization_smulInstance (n : ℕ) :
    SMul (reeQuotientPolynomialRing n) (reeQuotientNormalization n) := Algebra.toSMul

instance reeQuotientNormalization_equationAlgebra (n : ℕ) :
    Algebra (reeQuotientNormalization n) (embeddedField n) :=
  (reeQuotientNormalization n).val.toRingHom.toAlgebra

instance reeQuotientNormalization_equationModule (n : ℕ) :
    Module (reeQuotientNormalization n) (embeddedField n) := Algebra.toModule

instance reeQuotientNormalization_equationSMul (n : ℕ) :
    SMul (reeQuotientNormalization n) (embeddedField n) := Algebra.toSMul

instance reeQuotientNormalization_equationTower (n : ℕ) :
    IsScalarTower (reeQuotientPolynomialRing n) (reeQuotientNormalization n) (embeddedField n) :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

instance reeQuotientNormalization_isIntegralClosure (n : ℕ) :
    IsIntegralClosure (reeQuotientNormalization n) (reeQuotientPolynomialRing n)
      (embeddedField n) where
  algebraMap_injective := Subtype.val_injective
  isIntegral_iff {x} := ⟨fun h => ⟨⟨x, h⟩, rfl⟩, by rintro ⟨y, rfl⟩; exact y.property⟩

instance reeQuotientNormalization_finite (n : ℕ) :
    Module.Finite (reeQuotientPolynomialRing n) (reeQuotientNormalization n) :=
  IsIntegralClosure.finite (reeQuotientPolynomialRing n) (reeInvariantField n)
    (embeddedField n) (reeQuotientNormalization n)

instance reeQuotientNormalization_free (n : ℕ) :
    Module.Free (reeQuotientPolynomialRing n) (reeQuotientNormalization n) :=
  IsIntegralClosure.module_free (reeQuotientPolynomialRing n) (reeInvariantField n)
    (embeddedField n) (reeQuotientNormalization n)

instance reeQuotientNormalization_fractionRing (n : ℕ) :
    IsFractionRing (reeQuotientNormalization n) (embeddedField n) :=
  IsIntegralClosure.isFractionRing_of_finite_extension (reeQuotientPolynomialRing n)
    (reeInvariantField n) (embeddedField n) (reeQuotientNormalization n)

instance reeQuotientNormalization_dedekind (n : ℕ) : IsDedekindDomain (reeQuotientNormalization n) :=
  IsIntegralClosure.isDedekindDomain (reeQuotientPolynomialRing n) (reeInvariantField n)
    (embeddedField n) (reeQuotientNormalization n)

theorem reeQuotientNormalization_degree (n : ℕ) :
    Module.finrank (reeQuotientPolynomialRing n) (reeQuotientNormalization n) = reeOrder n :=
  (IsIntegralClosure.rank (reeQuotientPolynomialRing n) (reeInvariantField n)
    (embeddedField n) (reeQuotientNormalization n)).trans (reeInvariantField_degree n)

end Ree.RationalEquationField
