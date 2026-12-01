/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.QuotientInverseNormalizationTower
public import Ree.QuotientInverseNormalizationInertia
public import Ree.NormalizationBorelInertia

/-! Inverse-target normalization specialization.
 The Borel action on the full normalization is the restriction of the
Ree action. Its invariant middle ring is the intermediate normalization,
as follows from the Borel Galois identification on fraction fields. -/

@[expose] public noncomputable section
namespace Ree.RationalEquationField

instance reeInverseNormalizationBorel_action (n : ℕ) :
    MulSemiringAction (BorelGroup n) (reeQuotientInverseNormalization n) :=
  MulSemiringAction.compHom (reeQuotientInverseNormalization n) (matrixGroupBorel n)

instance reeInverseNormalizationBorel_smul (n : ℕ) :
    SMul (BorelGroup n) (reeQuotientInverseNormalization n) := (reeInverseNormalizationBorel_action n).toSMul

instance reeInverseNormalizationBorel_mulAction (n : ℕ) :
    MulAction (BorelGroup n) (reeQuotientInverseNormalization n) := (reeInverseNormalizationBorel_action n).toMulAction

instance reeInverseNormalizationBorel_actionDistrib (n : ℕ) :
    SMulDistribClass (BorelGroup n) (reeQuotientInverseNormalization n) (embeddedField n) where
  smul_distrib_smul b x y := by
    change matrixFieldAction n (matrixGroupBorel n b) ((x : embeddedField n) * y) =
      matrixFieldAction n (matrixGroupBorel n b) x * matrixFieldAction n (matrixGroupBorel n b) y
    exact map_mul _ _ _

instance reeInverseNormalizationBorel_galois (n : ℕ) :
    IsGaloisGroup (BorelGroup n) (reeIntermediateInverseNormalization n) (reeQuotientInverseNormalization n) :=
  IsGaloisGroup.of_isFractionRing (BorelGroup n)
    (reeIntermediateInverseNormalization n) (reeQuotientInverseNormalization n) (Base n) (embeddedField n)

theorem reeInverseNormalizationBorel_inertia_comap (n : ℕ) (P : Ideal (reeQuotientInverseNormalization n)) :
    P.inertia (BorelGroup n) = (P.inertia (ReeMatrixGroup n)).comap (matrixGroupBorel n) := rfl

private theorem residue_perfect_of_finite (A C : Type*) [CommRing A] [CommRing C]
    [Algebra A C] [Module.Finite A C]
    (p : Ideal A) [p.IsPrime] (Q : Ideal C) [Q.IsPrime] [Q.LiesOver p]
    [PerfectField p.ResidueField] : PerfectField Q.ResidueField := by
  letI := Localization.AtPrime.algebraOfLiesOver p Q
  haveI : Module.Finite p.ResidueField Q.ResidueField := inferInstance
  exact Algebra.IsAlgebraic.perfectField p.ResidueField

theorem reeInverseNormalizationBorel_inertia_card (n : ℕ)
    (p : Ideal (reeQuotientInversePolynomialRing n)) [p.IsMaximal]
    (Q : Ideal (reeIntermediateInverseNormalization n)) [Q.IsPrime] [Q.LiesOver p]
    (P : Ideal (reeQuotientInverseNormalization n)) [P.IsPrime] [P.LiesOver Q] :
    Nat.card (P.inertia (BorelGroup n)) = P.ramificationIdx (reeIntermediateInverseNormalization n) := by
  letI : PerfectField Q.ResidueField := residue_perfect_of_finite
    (reeQuotientInversePolynomialRing n) (reeIntermediateInverseNormalization n) p Q
  exact (Ideal.card_inertia_eq_ramificationIdxIn (G := BorelGroup n) Q P).trans
    (Ideal.ramificationIdxIn_eq_ramificationIdx Q P (BorelGroup n))

end Ree.RationalEquationField
