/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.QuotientNormalizationTower
public import Ree.QuotientTameRamification

/-! The Borel action on the full normalization is the restriction of the
Ree action. Its invariant middle ring is the intermediate normalization,
as follows from the Borel Galois identification on fraction fields. -/

@[expose] public noncomputable section
namespace Ree.RationalEquationField

instance reeNormalizationBorel_fieldAction (n : ℕ) :
    MulSemiringAction (BorelGroup n) (embeddedField n) :=
  MulSemiringAction.compHom (embeddedField n) (matrixGroupBorel n)

instance reeNormalizationBorel_fieldSMul (n : ℕ) : SMul (BorelGroup n) (embeddedField n) :=
  (reeNormalizationBorel_fieldAction n).toSMul

instance reeNormalizationBorel_action (n : ℕ) :
    MulSemiringAction (BorelGroup n) (reeQuotientNormalization n) :=
  MulSemiringAction.compHom (reeQuotientNormalization n) (matrixGroupBorel n)

instance reeNormalizationBorel_smul (n : ℕ) :
    SMul (BorelGroup n) (reeQuotientNormalization n) := (reeNormalizationBorel_action n).toSMul

instance reeNormalizationBorel_mulAction (n : ℕ) :
    MulAction (BorelGroup n) (reeQuotientNormalization n) := (reeNormalizationBorel_action n).toMulAction

instance reeNormalizationBorel_fieldGalois (n : ℕ) :
    IsGaloisGroup (BorelGroup n) (Base n) (embeddedField n) :=
  IsGaloisGroup.of_mulEquiv_algEquiv (borelGaloisEquiv n) (fun b x =>
    (congrArg (fun σ : embeddedField n ≃ₐ[LaurentTower.Constants n] embeddedField n => σ x)
      (matrixFieldAction_borel n b)).symm)

instance reeNormalizationBorel_actionDistrib (n : ℕ) :
    SMulDistribClass (BorelGroup n) (reeQuotientNormalization n) (embeddedField n) where
  smul_distrib_smul b x y := by
    change matrixFieldAction n (matrixGroupBorel n b) ((x : embeddedField n) * y) =
      matrixFieldAction n (matrixGroupBorel n b) x * matrixFieldAction n (matrixGroupBorel n b) y
    exact map_mul _ _ _

instance reeNormalizationBorel_galois (n : ℕ) :
    IsGaloisGroup (BorelGroup n) (reeIntermediateNormalization n) (reeQuotientNormalization n) :=
  IsGaloisGroup.of_isFractionRing (BorelGroup n)
    (reeIntermediateNormalization n) (reeQuotientNormalization n) (Base n) (embeddedField n)

theorem reeNormalizationBorel_inertia_comap (n : ℕ) (P : Ideal (reeQuotientNormalization n)) :
    P.inertia (BorelGroup n) = (P.inertia (ReeMatrixGroup n)).comap (matrixGroupBorel n) := rfl

private theorem residue_perfect_of_finite (A C : Type*) [CommRing A] [CommRing C]
    [Algebra A C] [Module.Finite A C]
    (p : Ideal A) [p.IsPrime] (Q : Ideal C) [Q.IsPrime] [Q.LiesOver p]
    [PerfectField p.ResidueField] : PerfectField Q.ResidueField := by
  letI := Localization.AtPrime.algebraOfLiesOver p Q
  haveI : Module.Finite p.ResidueField Q.ResidueField := inferInstance
  exact Algebra.IsAlgebraic.perfectField p.ResidueField

theorem reeNormalizationBorel_inertia_card (n : ℕ)
    (p : Ideal (reeQuotientPolynomialRing n)) [p.IsMaximal]
    (Q : Ideal (reeIntermediateNormalization n)) [Q.IsPrime] [Q.LiesOver p]
    (P : Ideal (reeQuotientNormalization n)) [P.IsPrime] [P.LiesOver Q] :
    Nat.card (P.inertia (BorelGroup n)) = P.ramificationIdx (reeIntermediateNormalization n) := by
  letI : PerfectField Q.ResidueField := residue_perfect_of_finite
    (reeQuotientPolynomialRing n) (reeIntermediateNormalization n) p Q
  exact (Ideal.card_inertia_eq_ramificationIdxIn (G := BorelGroup n) Q P).trans
    (Ideal.ramificationIdxIn_eq_ramificationIdx Q P (BorelGroup n))

end Ree.RationalEquationField
