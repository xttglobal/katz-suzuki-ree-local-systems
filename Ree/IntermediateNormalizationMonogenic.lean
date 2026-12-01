/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.IntermediateRationalCoordinate
public import Ree.IntermediateQuotientNormalization
public import Ladic.RationalNormalizationMonogenic

/-! The intermediate normalization of the full Ree quotient's ordinary
target chart is monogenic, with no auxiliary chart or finiteness
hypothesis. The polynomial generator maps to the Lüroth coordinate in the
original Borel function field. -/

@[expose] public noncomputable section
namespace Ree.RationalEquationField
open Polynomial
set_option backward.isDefEq.respectTransparency false

theorem reeQuotientPolynomial_borel_X (n : ℕ) :
    algebraMap (reeQuotientPolynomialRing n) (Base n) (reeQuotientPolynomialEquiv n X) =
      reeIntermediateCoordinate n := by
  change (((reeInvariantInBaseEquiv n).symm
    (reeQuotientPolynomialEquiv n X : reeInvariantField n)) : Base n) = _
  rw [reeQuotientPolynomialEquiv_X]
  change (((reeInvariantInBaseEquiv n).symm
    (reeInvariantRationalEquiv n RatFunc.X)) : Base n) = _
  simp only [reeInvariantRationalEquiv, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply]
  rfl

theorem reeIntermediateNormalization_monogenic (n : ℕ) :
    ∃ x : reeIntermediateNormalization n,
      Algebra.adjoin (reeQuotientPolynomialRing n) ({x} : Set (reeIntermediateNormalization n)) = ⊤ := by
  let F : reeQuotientPolynomialRing n →ₐ[LaurentTower.Constants n] Base n :=
    (reeInvariantInBase n).val.comp
      ((reeInvariantInBaseEquiv n).symm.toAlgHom.comp (reeQuotientPolynomialRing n).val)
  letI : IsScalarTower (LaurentTower.Constants n) (reeQuotientPolynomialRing n) (Base n) :=
    IsScalarTower.of_algebraMap_eq (fun c => (F.commutes c).symm)
  apply Ladic.rationalNormalization_monogenic (reeQuotientPolynomialEquiv n)
  rw [reeQuotientPolynomial_borel_X]
  exact reeIntermediateCoordinate_nonconstant n

end Ree.RationalEquationField
