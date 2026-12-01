/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.NativeDifferentLengthTowerModels
public import Ree.IntermediateGlobalDifferentIdealSheafLength
public import Ree.NormalizationTowerChart
public import Ree.InverseNormalizationTowerChart

/-! Exact transitivity of different quotient lengths on both Ree
normalization towers. The middle term is also identified with the
coefficient of the proved global intermediate different ideal sheaf. -/
@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

private theorem nativeLength_replace_middle {a b e d c : ℕ∞}
    (h : a = b + e*d) (hd : c = d) : a = b + e*c := by
  rw [hd]
  exact h

theorem reeNormalizationTower_different_length (n : ℕ)
    (Q : Ideal (reeQuotientNormalization n)) [Q.IsPrime] (hQ : Q ≠ ⊥) :
    Ladic.localizedDifferentLength (reeQuotientPolynomialRing n) (reeQuotientNormalization n) Q =
      Ladic.localizedDifferentLength (reeIntermediateNormalization n) (reeQuotientNormalization n) Q +
        (Q.ramificationIdx (reeIntermediateNormalization n) : ℕ∞) *
          Ladic.localizedDifferentLength (reeQuotientPolynomialRing n)
            (reeIntermediateNormalization n) (Q.under (reeIntermediateNormalization n)) :=
  by
    letI : Algebra.IsSeparable (reeInvariantField n) (embeddedField n) :=
      (IsGaloisGroup.isGalois (ReeMatrixGroup n) (reeInvariantField n) (embeddedField n)).to_isSeparable
    exact Ladic.localizedDifferentLength_tower_of_models
      (K := reeInvariantField n) (L := embeddedField n) Q hQ

theorem reeInverseNormalizationTower_different_length (n : ℕ)
    (Q : Ideal (reeQuotientInverseNormalization n)) [Q.IsPrime] (hQ : Q ≠ ⊥) :
    Ladic.localizedDifferentLength (reeQuotientInversePolynomialRing n) (reeQuotientInverseNormalization n) Q =
      Ladic.localizedDifferentLength (reeIntermediateInverseNormalization n) (reeQuotientInverseNormalization n) Q +
        (Q.ramificationIdx (reeIntermediateInverseNormalization n) : ℕ∞) *
          Ladic.localizedDifferentLength (reeQuotientInversePolynomialRing n)
            (reeIntermediateInverseNormalization n) (Q.under (reeIntermediateInverseNormalization n)) :=
  by
    letI : Algebra.IsSeparable (reeInvariantField n) (embeddedField n) :=
      (IsGaloisGroup.isGalois (ReeMatrixGroup n) (reeInvariantField n) (embeddedField n)).to_isSeparable
    exact Ladic.localizedDifferentLength_tower_of_models
      (K := reeInvariantField n) (L := embeddedField n) Q hQ

theorem reeNormalizationTower_globalDifferent_length (n : ℕ)
    (Q : Ideal (reeQuotientNormalization n)) [Q.IsPrime] (hQ : Q ≠ ⊥) :
    Ladic.localizedDifferentLength (reeQuotientPolynomialRing n) (reeQuotientNormalization n) Q =
      Ladic.localizedDifferentLength (reeIntermediateNormalization n) (reeQuotientNormalization n) Q +
        (Q.ramificationIdx (reeIntermediateNormalization n) : ℕ∞) *
          reeIntermediateDifferentIdealSheafLength n
            (reeIntermediateNormalizationChart n ⟨Q.under (reeIntermediateNormalization n), inferInstance⟩) :=
  nativeLength_replace_middle (reeNormalizationTower_different_length n Q hQ)
    ((reeIntermediateDifferentIdealSheafLength_eq_native n _).trans
      (reeIntermediateNativeDifferentLength_ordinary n _))

theorem reeInverseNormalizationTower_globalDifferent_length (n : ℕ)
    (Q : Ideal (reeQuotientInverseNormalization n)) [Q.IsPrime] (hQ : Q ≠ ⊥) :
    Ladic.localizedDifferentLength (reeQuotientInversePolynomialRing n) (reeQuotientInverseNormalization n) Q =
      Ladic.localizedDifferentLength (reeIntermediateInverseNormalization n) (reeQuotientInverseNormalization n) Q +
        (Q.ramificationIdx (reeIntermediateInverseNormalization n) : ℕ∞) *
          reeIntermediateDifferentIdealSheafLength n
            (reeIntermediateInverseNormalizationChart n
              ⟨Q.under (reeIntermediateInverseNormalization n), inferInstance⟩) :=
  nativeLength_replace_middle (reeInverseNormalizationTower_different_length n Q hQ)
    ((reeIntermediateDifferentIdealSheafLength_eq_native n _).trans
      (reeIntermediateNativeDifferentLength_inverse n _))

end Ree.RationalEquationField
