/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.GrossRationalQuotient
public import Ree.RationalCoordinateCharts
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import Mathlib.RingTheory.Localization.Integral

/-! The inverse-target integral closure inside the invariant field. The
same equation field and full Ree action are retained. The integral closure
of the quotient inverse polynomial ring in the Ree equation field. It is a
finite free Dedekind algebra, with the original equation field as its
fraction field. The polynomial ring is a subalgebra of the full invariant
field, avoiding the different Borel polynomial action on the same abstract
rational-function field. -/

@[expose] public noncomputable section
namespace Ree.RationalEquationField
open Polynomial

def reeInvariantInverseRationalEquiv (n : ℕ) :
    RatFunc (LaurentTower.Constants n) ≃ₐ[LaurentTower.Constants n] reeInvariantField n :=
  (Ladic.RationalInversion.coordinateInversion (LaurentTower.Constants n)).trans
    (reeInvariantRationalEquiv n)

def reeQuotientInverseCoordinate (n : ℕ) : reeInvariantField n :=
  (reeQuotientCoordinate n)⁻¹

theorem reeInvariantInverseRationalEquiv_X (n : ℕ) :
    reeInvariantInverseRationalEquiv n RatFunc.X = reeQuotientInverseCoordinate n := by
  change reeInvariantRationalEquiv n
    (Ladic.RationalInversion.coordinateInversion (LaurentTower.Constants n) RatFunc.X) = _
  rw [Ladic.RationalInversion.coordinateInversion_X, map_inv₀]
  rfl

theorem reeQuotientInverseCoordinate_transcendental (n : ℕ) :
    Transcendental (LaurentTower.Constants n) (reeQuotientInverseCoordinate n) :=
  fun h => reeQuotientCoordinate_transcendental n (IsAlgebraic.inv_iff.mp h)

def reeQuotientInversePolynomialRing (n : ℕ) : Subalgebra (LaurentTower.Constants n) (reeInvariantField n) :=
  Algebra.adjoin (LaurentTower.Constants n) {reeQuotientInverseCoordinate n}

instance reeQuotientInversePolynomialRing_invariantAlgebra (n : ℕ) :
    Algebra (reeQuotientInversePolynomialRing n) (reeInvariantField n) :=
  (reeQuotientInversePolynomialRing n).val.toRingHom.toAlgebra

instance reeQuotientInversePolynomialRing_invariantModule (n : ℕ) :
    Module (reeQuotientInversePolynomialRing n) (reeInvariantField n) := Algebra.toModule

instance reeQuotientInversePolynomialRing_invariantSMul (n : ℕ) :
    SMul (reeQuotientInversePolynomialRing n) (reeInvariantField n) := Algebra.toSMul

instance reeQuotientInversePolynomialRing_invariantFaithful (n : ℕ) :
    FaithfulSMul (reeQuotientInversePolynomialRing n) (reeInvariantField n) :=
  (faithfulSMul_iff_algebraMap_injective _ _).mpr Subtype.val_injective

def reeQuotientInversePolynomialEquiv (n : ℕ) :
    Polynomial (LaurentTower.Constants n) ≃ₐ[LaurentTower.Constants n] reeQuotientInversePolynomialRing n :=
  Polynomial.algEquivOfTranscendental _ _ (reeQuotientInverseCoordinate_transcendental n)

theorem reeQuotientInversePolynomialEquiv_X (n : ℕ) :
    (reeQuotientInversePolynomialEquiv n X : reeInvariantField n) = reeQuotientInverseCoordinate n := by
  exact congrArg (fun x : reeQuotientInversePolynomialRing n => (x : reeInvariantField n))
    (Polynomial.algEquivOfTranscendental_apply_X _ _ (reeQuotientInverseCoordinate_transcendental n))

theorem reeQuotientInversePolynomialEquiv_apply (n : ℕ) (P : Polynomial (LaurentTower.Constants n)) :
    (reeQuotientInversePolynomialEquiv n P : reeInvariantField n) =
      reeInvariantInverseRationalEquiv n (algebraMap (Polynomial (LaurentTower.Constants n)) (Base n) P) := by
  have he : (reeQuotientInversePolynomialRing n).val.comp (reeQuotientInversePolynomialEquiv n).toAlgHom =
      (reeInvariantInverseRationalEquiv n).toAlgHom.comp
        (IsScalarTower.toAlgHom (LaurentTower.Constants n) (Polynomial (LaurentTower.Constants n)) (Base n)) := by
    apply Polynomial.algHom_ext
    exact (reeQuotientInversePolynomialEquiv_X n).trans
      (reeInvariantInverseRationalEquiv_X n).symm
  exact AlgHom.congr_fun he P

instance reeQuotientInversePolynomialRing_principal (n : ℕ) : IsPrincipalIdealRing (reeQuotientInversePolynomialRing n) :=
  IsPrincipalIdealRing.of_surjective (reeQuotientInversePolynomialEquiv n).toRingHom
    (reeQuotientInversePolynomialEquiv n).surjective

instance reeQuotientInversePolynomialRing_fractionRing (n : ℕ) :
    IsFractionRing (reeQuotientInversePolynomialRing n) (reeInvariantField n) := by
  apply IsFractionRing.of_field (R := reeQuotientInversePolynomialRing n) (K := reeInvariantField n)
  intro z
  let f := (reeInvariantInverseRationalEquiv n).symm z
  refine ⟨reeQuotientInversePolynomialEquiv n f.num, reeQuotientInversePolynomialEquiv n f.denom, ?_⟩
  symm
  change (reeQuotientInversePolynomialEquiv n f.num : reeInvariantField n) /
    (reeQuotientInversePolynomialEquiv n f.denom : reeInvariantField n) = z
  rw [reeQuotientInversePolynomialEquiv_apply, reeQuotientInversePolynomialEquiv_apply,
    ← map_div₀, RatFunc.num_div_denom]
  exact (reeInvariantInverseRationalEquiv n).apply_symm_apply z

instance reeQuotientInversePolynomialRing_equationAlgebra (n : ℕ) :
    Algebra (reeQuotientInversePolynomialRing n) (embeddedField n) :=
  ((reeInvariantField n).val.toRingHom.comp (reeQuotientInversePolynomialRing n).val.toRingHom).toAlgebra

instance reeQuotientInversePolynomialRing_equationModule (n : ℕ) :
    Module (reeQuotientInversePolynomialRing n) (embeddedField n) := Algebra.toModule

instance reeQuotientInversePolynomialRing_equationSMul (n : ℕ) :
    SMul (reeQuotientInversePolynomialRing n) (embeddedField n) := Algebra.toSMul

instance reeQuotientInversePolynomialRing_equationTorsionFree (n : ℕ) :
    Module.IsTorsionFree (reeQuotientInversePolynomialRing n) (embeddedField n) :=
  (Module.isTorsionFree_iff_algebraMap_injective).mpr
    (Subtype.val_injective.comp Subtype.val_injective)

instance reeQuotientInversePolynomialRing_equationTower (n : ℕ) :
    IsScalarTower (reeQuotientInversePolynomialRing n) (reeInvariantField n) (embeddedField n) :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

abbrev reeQuotientInverseNormalization (n : ℕ) :=
  integralClosure (reeQuotientInversePolynomialRing n) (embeddedField n)

instance reeQuotientInverseNormalization_algebra (n : ℕ) :
    Algebra (reeQuotientInversePolynomialRing n) (reeQuotientInverseNormalization n) :=
  Subalgebra.algebra _

instance reeQuotientInverseNormalization_module (n : ℕ) :
    Module (reeQuotientInversePolynomialRing n) (reeQuotientInverseNormalization n) := Algebra.toModule

instance reeQuotientInverseNormalization_smulInstance (n : ℕ) :
    SMul (reeQuotientInversePolynomialRing n) (reeQuotientInverseNormalization n) := Algebra.toSMul

instance reeQuotientInverseNormalization_equationAlgebra (n : ℕ) :
    Algebra (reeQuotientInverseNormalization n) (embeddedField n) :=
  (reeQuotientInverseNormalization n).val.toRingHom.toAlgebra

instance reeQuotientInverseNormalization_equationModule (n : ℕ) :
    Module (reeQuotientInverseNormalization n) (embeddedField n) := Algebra.toModule

instance reeQuotientInverseNormalization_equationSMul (n : ℕ) :
    SMul (reeQuotientInverseNormalization n) (embeddedField n) := Algebra.toSMul

instance reeQuotientInverseNormalization_equationTower (n : ℕ) :
    IsScalarTower (reeQuotientInversePolynomialRing n) (reeQuotientInverseNormalization n) (embeddedField n) :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

instance reeQuotientInverseNormalization_isIntegralClosure (n : ℕ) :
    IsIntegralClosure (reeQuotientInverseNormalization n) (reeQuotientInversePolynomialRing n)
      (embeddedField n) where
  algebraMap_injective := Subtype.val_injective
  isIntegral_iff {x} := ⟨fun h => ⟨⟨x, h⟩, rfl⟩, by rintro ⟨y, rfl⟩; exact y.property⟩

instance reeQuotientInverseNormalization_finite (n : ℕ) :
    Module.Finite (reeQuotientInversePolynomialRing n) (reeQuotientInverseNormalization n) :=
  IsIntegralClosure.finite (reeQuotientInversePolynomialRing n) (reeInvariantField n)
    (embeddedField n) (reeQuotientInverseNormalization n)

instance reeQuotientInverseNormalization_free (n : ℕ) :
    Module.Free (reeQuotientInversePolynomialRing n) (reeQuotientInverseNormalization n) :=
  IsIntegralClosure.module_free (reeQuotientInversePolynomialRing n) (reeInvariantField n)
    (embeddedField n) (reeQuotientInverseNormalization n)

instance reeQuotientInverseNormalization_fractionRing (n : ℕ) :
    IsFractionRing (reeQuotientInverseNormalization n) (embeddedField n) :=
  IsIntegralClosure.isFractionRing_of_finite_extension (reeQuotientInversePolynomialRing n)
    (reeInvariantField n) (embeddedField n) (reeQuotientInverseNormalization n)

instance reeQuotientInverseNormalization_dedekind (n : ℕ) : IsDedekindDomain (reeQuotientInverseNormalization n) :=
  IsIntegralClosure.isDedekindDomain (reeQuotientInversePolynomialRing n) (reeInvariantField n)
    (embeddedField n) (reeQuotientInverseNormalization n)

theorem reeQuotientInverseNormalization_degree (n : ℕ) :
    Module.finrank (reeQuotientInversePolynomialRing n) (reeQuotientInverseNormalization n) = reeOrder n :=
  (IsIntegralClosure.rank (reeQuotientInversePolynomialRing n) (reeInvariantField n)
    (embeddedField n) (reeQuotientInverseNormalization n)).trans (reeInvariantField_degree n)

end Ree.RationalEquationField
