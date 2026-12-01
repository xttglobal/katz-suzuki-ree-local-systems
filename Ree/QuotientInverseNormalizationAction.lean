/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.QuotientInversePolynomialNormalization
public import Ree.QuotientNormalizationAction
public import Mathlib.FieldTheory.Galois.IsGaloisGroup

/-! Inverse-target normalization specialization.
 The faithful concrete Ree action restricts to the integral
closure of the quotient polynomial ring. Its invariant ring is exactly
that polynomial ring, by the fraction-field Galois comparison. -/

@[expose] public noncomputable section
namespace Ree.RationalEquationField

instance reeQuotientInversePolynomialRing_matrixCommutes (n : ℕ) :
    SMulCommClass (ReeMatrixGroup n) (reeQuotientInversePolynomialRing n) (embeddedField n) where
  smul_comm g a x := by
    change matrixFieldAction n g ((a : reeInvariantField n) * x) =
      (a : reeInvariantField n) * matrixFieldAction n g x
    rw [map_mul, (mem_reeInvariantField_iff n _).mp (a : reeInvariantField n).property g]

instance reeQuotientInverseNormalization_matrixAction (n : ℕ) :
    MulSemiringAction (ReeMatrixGroup n) (reeQuotientInverseNormalization n) :=
  inferInstanceAs (MulSemiringAction (ReeMatrixGroup n)
    (integralClosure (reeQuotientInversePolynomialRing n) (embeddedField n)))

instance reeQuotientInverseNormalization_matrixSMul (n : ℕ) :
    SMul (ReeMatrixGroup n) (reeQuotientInverseNormalization n) :=
  (reeQuotientInverseNormalization_matrixAction n).toSMul

theorem reeQuotientInverseNormalization_smul (n : ℕ) (g : ReeMatrixGroup n)
    (x : reeQuotientInverseNormalization n) :
    (g • x : embeddedField n) = matrixFieldAction n g x := rfl

instance reeQuotientInverseNormalization_actionDistrib (n : ℕ) :
    SMulDistribClass (ReeMatrixGroup n) (reeQuotientInverseNormalization n) (embeddedField n) where
  smul_distrib_smul g b x := by
    change matrixFieldAction n g ((b : embeddedField n) * x) =
      matrixFieldAction n g b * matrixFieldAction n g x
    exact map_mul _ _ _

instance reeQuotientInverseNormalization_integral (n : ℕ) :
    Algebra.IsIntegral (reeQuotientInversePolynomialRing n) (reeQuotientInverseNormalization n) :=
  ⟨fun x => IsIntegralClosure.isIntegral (reeQuotientInversePolynomialRing n) (embeddedField n) x⟩

instance reeQuotientInverseNormalization_galoisGroup (n : ℕ) :
    IsGaloisGroup (ReeMatrixGroup n) (reeQuotientInversePolynomialRing n) (reeQuotientInverseNormalization n) :=
  IsGaloisGroup.of_isFractionRing (ReeMatrixGroup n)
    (reeQuotientInversePolynomialRing n) (reeQuotientInverseNormalization n)
    (reeInvariantField n) (embeddedField n)

theorem reeQuotientInverseNormalization_fixed (n : ℕ) (x : reeQuotientInverseNormalization n) :
    (∀ g : ReeMatrixGroup n, g • x = x) ↔
      ∃ a : reeQuotientInversePolynomialRing n,
        algebraMap (reeQuotientInversePolynomialRing n) (reeQuotientInverseNormalization n) a = x := by
  constructor
  · exact (reeQuotientInverseNormalization_galoisGroup n).isInvariant.isInvariant x
  · rintro ⟨a, rfl⟩ g
    haveI := (reeQuotientInverseNormalization_galoisGroup n).commutes
    exact smul_algebraMap g a

end Ree.RationalEquationField
