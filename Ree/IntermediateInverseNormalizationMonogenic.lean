/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.IntermediateNormalizationMonogenic
public import Ree.IntermediateInverseNormalization

/-! The inverse-target intermediate normalization is also monogenic, over
its inverse target coordinate in the same Borel function field. -/

@[expose] public noncomputable section
namespace Ree.RationalEquationField
open Polynomial
set_option backward.isDefEq.respectTransparency false

theorem reeQuotientInversePolynomial_borel_X (n : ℕ) :
    algebraMap (reeQuotientInversePolynomialRing n) (Base n) (reeQuotientInversePolynomialEquiv n X) =
      (reeIntermediateCoordinate n)⁻¹ := by
  change (((reeInvariantInBaseEquiv n).symm
    (reeQuotientInversePolynomialEquiv n X : reeInvariantField n)) : Base n) = _
  rw [reeQuotientInversePolynomialEquiv_X]
  change (((reeInvariantInBaseEquiv n).symm
    (reeInvariantRationalEquiv n RatFunc.X)⁻¹) : Base n) = _
  rw [map_inv₀]
  simp only [reeInvariantRationalEquiv, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply]
  rfl

theorem reeIntermediateCoordinate_inverse_nonconstant (n : ℕ) :
    ¬ ∃ c, (reeIntermediateCoordinate n)⁻¹ = RatFunc.C c := by
  rintro ⟨c, hc⟩
  apply reeIntermediateCoordinate_nonconstant n
  exact ⟨c⁻¹, by simpa using congrArg Inv.inv hc⟩

theorem reeIntermediateInverseNormalization_monogenic (n : ℕ) :
    ∃ x : reeIntermediateInverseNormalization n,
      Algebra.adjoin (reeQuotientInversePolynomialRing n)
        ({x} : Set (reeIntermediateInverseNormalization n)) = ⊤ := by
  let F : reeQuotientInversePolynomialRing n →ₐ[LaurentTower.Constants n] Base n :=
    (reeInvariantInBase n).val.comp
      ((reeInvariantInBaseEquiv n).symm.toAlgHom.comp (reeQuotientInversePolynomialRing n).val)
  letI : IsScalarTower (LaurentTower.Constants n) (reeQuotientInversePolynomialRing n) (Base n) :=
    IsScalarTower.of_algebraMap_eq (fun c => (F.commutes c).symm)
  apply Ladic.rationalNormalization_monogenic (reeQuotientInversePolynomialEquiv n)
  rw [reeQuotientInversePolynomial_borel_X]
  exact reeIntermediateCoordinate_inverse_nonconstant n

end Ree.RationalEquationField
