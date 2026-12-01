/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.NormalizationBorelInertia
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! The intermediate closed residue extensions have degree one. The
indices on each closed fiber therefore sum to the degree q³+1. This is
the classical finite-flat fiber identity, without assuming that the
intermediate field extension is Galois. -/

@[expose] public noncomputable section
namespace Ree.RationalEquationField
set_option backward.defeqAttrib.useBackward true

instance reeIntermediateNormalization_constantsAlgebra (n : ℕ) :
    Algebra (LaurentTower.Constants n) (reeIntermediateNormalization n) :=
  ((algebraMap (reeQuotientPolynomialRing n) (reeIntermediateNormalization n)).comp
    (algebraMap (LaurentTower.Constants n) (reeQuotientPolynomialRing n))).toAlgebra

instance reeIntermediateNormalization_constantsModule (n : ℕ) :
    Module (LaurentTower.Constants n) (reeIntermediateNormalization n) := Algebra.toModule

instance reeIntermediateNormalization_constantsSMul (n : ℕ) :
    SMul (LaurentTower.Constants n) (reeIntermediateNormalization n) := Algebra.toSMul

instance reeIntermediateNormalization_constantsTower (n : ℕ) :
    IsScalarTower (LaurentTower.Constants n) (reeQuotientPolynomialRing n)
      (reeIntermediateNormalization n) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)

instance reeIntermediateNormalization_finiteType (n : ℕ) :
    Algebra.FiniteType (LaurentTower.Constants n) (reeIntermediateNormalization n) :=
  Algebra.FiniteType.trans (reeQuotientPolynomialRing_finiteType n)
    (inferInstance : Algebra.FiniteType (reeQuotientPolynomialRing n) (reeIntermediateNormalization n))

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

theorem reeIntermediateNormalization_residue_degree (n : ℕ)
    (p : Ideal (reeQuotientPolynomialRing n)) [p.IsMaximal]
    (P : Ideal (reeIntermediateNormalization n)) [P.IsPrime] [P.LiesOver p] :
    P.inertiaDeg (reeQuotientPolynomialRing n) = 1 :=
  closed_inertiaDeg_one (LaurentTower.Constants n) (reeQuotientPolynomialRing n)
    (reeIntermediateNormalization n) p P

theorem reeIntermediateNormalization_fiber_ramification_sum (n : ℕ)
    (p : Ideal (reeQuotientPolynomialRing n)) [p.IsMaximal] :
    letI : Fintype (p.primesOver (reeIntermediateNormalization n)) :=
      (Algebra.QuasiFinite.finite_primesOver p).fintype
    ∑ Q : p.primesOver (reeIntermediateNormalization n),
      Q.1.ramificationIdx (reeQuotientPolynomialRing n) = q n ^ 3 + 1 := by
  letI : Fintype (p.primesOver (reeIntermediateNormalization n)) :=
    (Algebra.QuasiFinite.finite_primesOver p).fintype
  have he : ∀ Q : p.primesOver (reeIntermediateNormalization n),
      Q.1.inertiaDeg (reeQuotientPolynomialRing n) = 1 :=
    fun Q => reeIntermediateNormalization_residue_degree n p Q.1
  have h := Ideal.sum_ramification_inertia_eq_finrank p (reeIntermediateNormalization n)
  simp only [he, mul_one] at h
  exact h.trans (reeIntermediateNormalization_degree n)

end Ree.RationalEquationField
