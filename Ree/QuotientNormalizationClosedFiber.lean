/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.QuotientNormalizationInertia
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! Closed fibers of the finite Ree normalization have trivial residue
extensions. Consequently the full prime stabilizer is inertia, and its
order is the ramification index. These are classical finite-cover facts;
identifying this normalization with the projective curve charts is a
separate comparison. -/

@[expose] public noncomputable section
namespace Ree.RationalEquationField
open scoped Pointwise

private theorem closed_inertiaDeg_one (K A B : Type*) [Field K] [IsAlgClosed K]
    [CommRing A] [CommRing B] [Algebra K A] [Algebra K B] [Algebra A B]
    [IsScalarTower K A B] [Algebra.FiniteType K B] [Algebra.IsIntegral A B]
    (p : Ideal A) [p.IsMaximal] (P : Ideal B) [P.IsPrime] [P.LiesOver p] :
    P.inertiaDeg A = 1 := by
  letI : P.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal P p
  letI : Field (A ⧸ p) := Ideal.Quotient.field p
  letI : Field (B ⧸ P) := Ideal.Quotient.field P
  letI : Module.Finite K (B ⧸ P) := finite_of_finite_type_of_isJacobsonRing K (B ⧸ P)
  rw [Ideal.inertiaDeg_eq_of_isMaximal p P]
  apply Module.finrank_of_bijective_algebraMap
  refine ⟨RingHom.injective _, ?_⟩
  intro x
  obtain ⟨c, hc⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral
    (k := K) (K := B ⧸ P)).2 x
  refine ⟨algebraMap K (A ⧸ p) c, ?_⟩
  rw [← IsScalarTower.algebraMap_apply, hc]

theorem reeQuotientNormalization_residue_degree (n : ℕ)
    (p : Ideal (reeQuotientPolynomialRing n)) [p.IsMaximal]
    (P : Ideal (reeQuotientNormalization n)) [P.IsPrime] [P.LiesOver p] :
    P.inertiaDeg (reeQuotientPolynomialRing n) = 1 :=
  closed_inertiaDeg_one (LaurentTower.Constants n) (reeQuotientPolynomialRing n)
    (reeQuotientNormalization n) p P

instance reeQuotientNormalization_matrixMulAction (n : ℕ) :
    MulAction (ReeMatrixGroup n) (reeQuotientNormalization n) :=
  (reeQuotientNormalization_matrixAction n).toMulAction

instance reeQuotientNormalization_primeAction (n : ℕ) :
    MulAction (ReeMatrixGroup n) (Ideal (reeQuotientNormalization n)) :=
  (Ideal.pointwiseDistribMulAction (M := ReeMatrixGroup n)
    (R := reeQuotientNormalization n)).toMulAction

theorem reeQuotientNormalization_stabilizer_card (n : ℕ)
    (p : Ideal (reeQuotientPolynomialRing n)) [p.IsMaximal]
    (P : Ideal (reeQuotientNormalization n)) [P.IsPrime] [P.LiesOver p] :
    Nat.card (MulAction.stabilizer (ReeMatrixGroup n) P) =
      P.ramificationIdx (reeQuotientPolynomialRing n) := by
  have h := Ideal.card_stabilizer_eq_card_inertia_mul_finrank (G := ReeMatrixGroup n) p P
  have he := congrArg (fun d : ℕ => Nat.card (P.inertia (ReeMatrixGroup n)) * d)
    (reeQuotientNormalization_residue_degree n p P)
  exact h.trans (he.trans ((mul_one _).trans
    (reeQuotientNormalization_inertia_card n p P)))

theorem reeQuotientNormalization_inertia_eq_stabilizer (n : ℕ)
    (p : Ideal (reeQuotientPolynomialRing n)) [p.IsMaximal]
    (P : Ideal (reeQuotientNormalization n)) [P.IsPrime] [P.LiesOver p] :
    P.inertia (ReeMatrixGroup n) = MulAction.stabilizer (ReeMatrixGroup n) P := by
  apply Subgroup.eq_of_le_of_card_ge (Ideal.inertia_le_stabilizer P)
  exact ((reeQuotientNormalization_stabilizer_card n p P).trans
    (reeQuotientNormalization_inertia_card n p P).symm).le

end Ree.RationalEquationField
