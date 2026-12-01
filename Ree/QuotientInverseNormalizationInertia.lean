/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.QuotientInverseNormalizationAction
public import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.RingTheory.Jacobson.Ring

/-! Inverse-target normalization specialization.
 At every closed point of the quotient polynomial base, the
inertia subgroup of the finite normalization has order equal to the
ramification index. Its residue extension has degree one, so its full
prime stabilizer is inertia as well. -/

@[expose] public noncomputable section
namespace Ree.RationalEquationField

private theorem closedResidue_finite (K A : Type*) [Field K] [CommRing A]
    [Algebra K A] [Algebra.FiniteType K A] (p : Ideal A) [p.IsMaximal] :
    Module.Finite K p.ResidueField := by
  letI : Algebra.FiniteType K p.ResidueField :=
    Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType K A)
      (inferInstance : Algebra.FiniteType A p.ResidueField)
  exact finite_of_finite_type_of_isJacobsonRing K p.ResidueField

instance reeQuotientInversePolynomialRing_finiteType (n : ℕ) :
    Algebra.FiniteType (LaurentTower.Constants n) (reeQuotientInversePolynomialRing n) :=
  Algebra.FiniteType.of_surjective (reeQuotientInversePolynomialEquiv n).toAlgHom
    (reeQuotientInversePolynomialEquiv n).surjective

instance reeQuotientInverseNormalization_constantsAlgebra (n : ℕ) :
    Algebra (LaurentTower.Constants n) (reeQuotientInverseNormalization n) :=
  ((algebraMap (reeQuotientInversePolynomialRing n) (reeQuotientInverseNormalization n)).comp
    (algebraMap (LaurentTower.Constants n) (reeQuotientInversePolynomialRing n))).toAlgebra

instance reeQuotientInverseNormalization_constantsModule (n : ℕ) :
    Module (LaurentTower.Constants n) (reeQuotientInverseNormalization n) := Algebra.toModule

instance reeQuotientInverseNormalization_constantsSMul (n : ℕ) :
    SMul (LaurentTower.Constants n) (reeQuotientInverseNormalization n) := Algebra.toSMul

instance reeQuotientInverseNormalization_constantsTower (n : ℕ) :
    IsScalarTower (LaurentTower.Constants n) (reeQuotientInversePolynomialRing n)
      (reeQuotientInverseNormalization n) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)

instance reeQuotientInverseNormalization_finiteType (n : ℕ) :
    Algebra.FiniteType (LaurentTower.Constants n) (reeQuotientInverseNormalization n) :=
  Algebra.FiniteType.trans (reeQuotientInversePolynomialRing_finiteType n)
    (inferInstance : Algebra.FiniteType (reeQuotientInversePolynomialRing n) (reeQuotientInverseNormalization n))

instance reeQuotientInversePolynomialResidue_finite (n : ℕ)
    (p : Ideal (reeQuotientInversePolynomialRing n)) [p.IsMaximal] :
    Module.Finite (LaurentTower.Constants n) p.ResidueField :=
  closedResidue_finite (LaurentTower.Constants n) (reeQuotientInversePolynomialRing n) p

instance reeQuotientInversePolynomialResidue_perfect (n : ℕ)
    (p : Ideal (reeQuotientInversePolynomialRing n)) [p.IsMaximal] : PerfectField p.ResidueField :=
  Algebra.IsAlgebraic.perfectField (LaurentTower.Constants n)

theorem reeQuotientInverseNormalization_inertia_card (n : ℕ)
    (p : Ideal (reeQuotientInversePolynomialRing n)) [p.IsMaximal]
    (P : Ideal (reeQuotientInverseNormalization n)) [P.IsPrime] [P.LiesOver p] :
    Nat.card (P.inertia (ReeMatrixGroup n)) = P.ramificationIdx (reeQuotientInversePolynomialRing n) := by
  exact (Ideal.card_inertia_eq_ramificationIdxIn (G := ReeMatrixGroup n) p P).trans
    (Ideal.ramificationIdxIn_eq_ramificationIdx p P (ReeMatrixGroup n))

end Ree.RationalEquationField
