/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.QuotientPolynomialNormalization
public import Mathlib.FieldTheory.Galois.IsGaloisGroup

/-! The faithful concrete Ree action restricts to the integral closure
of the quotient polynomial ring. Its invariant ring is exactly that
polynomial ring, by the fraction-field Galois comparison. -/

@[expose] public noncomputable section
namespace Ree.RationalEquationField

instance reeInvariantField_matrixGaloisGroup (n : ℕ) :
    IsGaloisGroup (ReeMatrixGroup n) (reeInvariantField n) (embeddedField n) :=
  IsGaloisGroup.of_mulEquiv_algEquiv (reeInvariantGaloisEquiv n) (fun _ _ => rfl)

instance reeQuotientPolynomialRing_matrixCommutes (n : ℕ) :
    SMulCommClass (ReeMatrixGroup n) (reeQuotientPolynomialRing n) (embeddedField n) where
  smul_comm g a x := by
    change matrixFieldAction n g ((a : reeInvariantField n) * x) =
      (a : reeInvariantField n) * matrixFieldAction n g x
    rw [map_mul, (mem_reeInvariantField_iff n _).mp (a : reeInvariantField n).property g]

instance reeQuotientNormalization_matrixAction (n : ℕ) :
    MulSemiringAction (ReeMatrixGroup n) (reeQuotientNormalization n) :=
  inferInstanceAs (MulSemiringAction (ReeMatrixGroup n)
    (integralClosure (reeQuotientPolynomialRing n) (embeddedField n)))

instance reeQuotientNormalization_matrixSMul (n : ℕ) :
    SMul (ReeMatrixGroup n) (reeQuotientNormalization n) :=
  (reeQuotientNormalization_matrixAction n).toSMul

theorem reeQuotientNormalization_smul (n : ℕ) (g : ReeMatrixGroup n)
    (x : reeQuotientNormalization n) :
    (g • x : embeddedField n) = matrixFieldAction n g x := rfl

instance reeQuotientNormalization_actionDistrib (n : ℕ) :
    SMulDistribClass (ReeMatrixGroup n) (reeQuotientNormalization n) (embeddedField n) where
  smul_distrib_smul g b x := by
    change matrixFieldAction n g ((b : embeddedField n) * x) =
      matrixFieldAction n g b * matrixFieldAction n g x
    exact map_mul _ _ _

instance reeQuotientNormalization_integral (n : ℕ) :
    Algebra.IsIntegral (reeQuotientPolynomialRing n) (reeQuotientNormalization n) :=
  ⟨fun x => IsIntegralClosure.isIntegral (reeQuotientPolynomialRing n) (embeddedField n) x⟩

instance reeQuotientNormalization_galoisGroup (n : ℕ) :
    IsGaloisGroup (ReeMatrixGroup n) (reeQuotientPolynomialRing n) (reeQuotientNormalization n) :=
  IsGaloisGroup.of_isFractionRing (ReeMatrixGroup n)
    (reeQuotientPolynomialRing n) (reeQuotientNormalization n)
    (reeInvariantField n) (embeddedField n)

theorem reeQuotientNormalization_fixed (n : ℕ) (x : reeQuotientNormalization n) :
    (∀ g : ReeMatrixGroup n, g • x = x) ↔
      ∃ a : reeQuotientPolynomialRing n,
        algebraMap (reeQuotientPolynomialRing n) (reeQuotientNormalization n) a = x := by
  constructor
  · exact (reeQuotientNormalization_galoisGroup n).isInvariant.isInvariant x
  · rintro ⟨a, rfl⟩ g
    haveI := (reeQuotientNormalization_galoisGroup n).commutes
    exact smul_algebraMap g a

end Ree.RationalEquationField
