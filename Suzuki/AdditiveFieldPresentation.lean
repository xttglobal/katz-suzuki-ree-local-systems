/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.AdditiveFieldDegree

/-! A polynomial presentation of the constructed additive splitting field.
The Artin–Schreier nontriviality criterion proves that its defining polynomial
is the minimal polynomial, giving the universal root-adjoining presentation.
-/

namespace Suzuki

open Polynomial

variable (K : Type*) [Field K] [CharP K 2] (n : ℕ) (b : K) (c : SuzukiField n →+* K)

noncomputable def additiveSplittingPowerBasis : PowerBasis K (AdditiveSplittingField K n b) :=
  (IntermediateField.adjoin.powerBasis
    (Algebra.IsIntegral.isIntegral (R := K) (additiveSplittingRoot K n b))).map
      ((IntermediateField.equivOfEq (additiveSplittingRoot_adjoin K n b c)).trans
        IntermediateField.topEquiv)

theorem additiveSplittingPowerBasis_gen :
    (additiveSplittingPowerBasis K n b c).gen = additiveSplittingRoot K n b := rfl

theorem additiveSplittingRoot_minpoly_natDegree
    (hAS : ∀ z : SuzukiField n, z ≠ 0 → ¬ ∃ y : K, y ^ 2 + y = c z * b) :
    (minpoly K (additiveSplittingRoot K n b)).natDegree = q n := by
  have hd := IntermediateField.adjoin.finrank
    (Algebra.IsIntegral.isIntegral (R := K) (additiveSplittingRoot K n b))
  rw [additiveSplittingRoot_adjoin K n b c, IntermediateField.finrank_top'] at hd
  exact hd.symm.trans (additiveSplitting_finrank K n b c hAS)

theorem additiveSplittingRoot_minpoly
    (hAS : ∀ z : SuzukiField n, z ≠ 0 → ¬ ∃ y : K, y ^ 2 + y = c z * b) :
    minpoly K (additiveSplittingRoot K n b) = additiveTowerPolynomial n b := by
  have hi := Algebra.IsIntegral.isIntegral (R := K) (additiveSplittingRoot K n b)
  have he : aeval (additiveSplittingRoot K n b) (additiveTowerPolynomial n b) = 0 := by
    rw [additiveTowerPolynomial_aeval, additiveSplittingRoot_equation, CharTwo.add_self_eq_zero]
  symm
  apply eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hi)
    (additiveTowerPolynomial_monic n _) (minpoly.dvd _ _ he)
  rw [additiveTowerPolynomial_natDegree, additiveSplittingRoot_minpoly_natDegree K n b c hAS]

theorem additiveTowerPolynomial_irreducible_of_characters
    (hAS : ∀ z : SuzukiField n, z ≠ 0 → ¬ ∃ y : K, y ^ 2 + y = c z * b) :
    Irreducible (additiveTowerPolynomial n b) := by
  rw [← additiveSplittingRoot_minpoly K n b c hAS]
  exact minpoly.irreducible (Algebra.IsIntegral.isIntegral (R := K) (additiveSplittingRoot K n b))

noncomputable def additiveSplittingPresentation
    (hAS : ∀ z : SuzukiField n, z ≠ 0 → ¬ ∃ y : K, y ^ 2 + y = c z * b) :
    AdjoinRoot (additiveTowerPolynomial n b) ≃ₐ[K] AdditiveSplittingField K n b :=
  AdjoinRoot.equiv' _ (additiveSplittingPowerBasis K n b c)
    (by rw [additiveSplittingPowerBasis_gen, additiveSplittingRoot_minpoly K n b c hAS]
        rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self])
    (by rw [additiveSplittingPowerBasis_gen, additiveTowerPolynomial_aeval,
          additiveSplittingRoot_equation, CharTwo.add_self_eq_zero])

theorem additiveSplittingPresentation_root
    (hAS : ∀ z : SuzukiField n, z ≠ 0 → ¬ ∃ y : K, y ^ 2 + y = c z * b) :
    additiveSplittingPresentation K n b c hAS (AdjoinRoot.root (additiveTowerPolynomial n b)) =
      additiveSplittingRoot K n b := by
  simp [additiveSplittingPresentation, AdjoinRoot.equiv', additiveSplittingPowerBasis_gen]

theorem additiveSplittingPresentation_symm_root
    (hAS : ∀ z : SuzukiField n, z ≠ 0 → ¬ ∃ y : K, y ^ 2 + y = c z * b) :
    (additiveSplittingPresentation K n b c hAS).symm (additiveSplittingRoot K n b) =
      AdjoinRoot.root (additiveTowerPolynomial n b) := by
  apply (additiveSplittingPresentation K n b c hAS).injective
  rw [AlgEquiv.apply_symm_apply, additiveSplittingPresentation_root]

end Suzuki
