/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.OriginalSuzukiAiryInverseLaurentEquiv
import Mathlib.RingTheory.Localization.BaseChange

/-! The Laurent equivalence gives the coefficient pushout for the
inverse monic chart. Its inverse-coordinate base map is itself the
principal localization, so the cover overlap is a principal open. -/
noncomputable section
namespace Suzuki
open Polynomial
open scoped TensorProduct
set_option autoImplicit false
variable {K : Type} [Field K] [CharP K 2]

theorem originalAiryInverseLaurentBase_localization :
    letI := originalAiryInverseLaurentBaseAlgebra (K := K)
    IsLocalization.Away (X : K[X]) (LaurentPolynomial K) := by
  letI := originalAiryInverseLaurentBaseAlgebra (K := K)
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨p, j, rfl⟩
    change IsUnit (LaurentPolynomial.invert (Polynomial.toLaurent (X ^ j : K[X])))
    rw [Polynomial.toLaurent_X_pow, LaurentPolynomial.invert_T]
    exact LaurentPolynomial.isUnit_T _
  · intro f
    obtain ⟨j, p, hp⟩ := LaurentPolynomial.exists_T_pow (LaurentPolynomial.invert f)
    refine ⟨⟨p, ⟨X ^ j, j, rfl⟩⟩, ?_⟩
    have h := congrArg LaurentPolynomial.invert hp
    simp only [map_mul, LaurentPolynomial.invert_T] at h
    rw [LaurentPolynomial.involutive_invert f] at h
    change f * LaurentPolynomial.invert (Polynomial.toLaurent (X ^ j : K[X])) =
      LaurentPolynomial.invert (Polynomial.toLaurent p)
    rw [Polynomial.toLaurent_X_pow, LaurentPolynomial.invert_T]
    exact h.symm
  · intro p q hpq
    have hpq' : p = q := Polynomial.toLaurent_injective
      (LaurentPolynomial.invert.injective hpq)
    exact ⟨1, by simp only [hpq']⟩

instance originalAiryInverseOverlapField_algebra (n : ℕ) (a : K) :
    Algebra (OriginalAiryInverseMonicAlgebra n a) (OriginalAiryLaurentAlgebra n a) :=
  (originalAiryInverseChartForward n a).toAlgebra

theorem originalAiryInverseOverlap_pushout (n : ℕ) (a : K) :
    letI := originalAiryInverseLaurentBaseAlgebra (K := K)
    letI : Module K[X] (LaurentPolynomial K) := Algebra.toModule
    letI : SMul K[X] (LaurentPolynomial K) := Algebra.toSMul
    letI : Algebra K[X] (OriginalAiryLaurentAlgebra n a) :=
      ((algebraMap (LaurentPolynomial K) (OriginalAiryLaurentAlgebra n a)).comp
        (algebraMap K[X] (LaurentPolynomial K))).toAlgebra
    letI : Module K[X] (OriginalAiryLaurentAlgebra n a) := Algebra.toModule
    letI : SMul K[X] (OriginalAiryLaurentAlgebra n a) := Algebra.toSMul
    letI : SMul (LaurentPolynomial K) (OriginalAiryLaurentAlgebra n a) := Algebra.toSMul
    letI : SMul (OriginalAiryInverseMonicAlgebra n a) (OriginalAiryLaurentAlgebra n a) := Algebra.toSMul
    letI : IsScalarTower K[X] (LaurentPolynomial K) (OriginalAiryLaurentAlgebra n a) :=
      IsScalarTower.of_algebraMap_eq' rfl
    letI : IsScalarTower K[X] (OriginalAiryInverseMonicAlgebra n a)
        (OriginalAiryLaurentAlgebra n a) :=
      IsScalarTower.of_algebraMap_eq fun p => by
        change originalAiryInverseOverlapCoefficient n a p =
          originalAiryInverseChartForward n a
            (AdjoinRoot.of (originalAiryInverseSecondPolynomial n a)
              (AdjoinRoot.of (originalAiryInverseFirstPolynomial n) p))
        simp only [originalAiryInverseChartForward, AdjoinRoot.algebraMap_eq,
          AdjoinRoot.lift_of, originalAiryInverseFirstForward]
    Algebra.IsPushout K[X] (LaurentPolynomial K) (OriginalAiryInverseMonicAlgebra n a)
      (OriginalAiryLaurentAlgebra n a) := by
  letI := originalAiryInverseLaurentBaseAlgebra (K := K)
  letI : Module K[X] (LaurentPolynomial K) := Algebra.toModule
  letI : SMul K[X] (LaurentPolynomial K) := Algebra.toSMul
  letI : Algebra K[X] (OriginalAiryLaurentAlgebra n a) :=
    ((algebraMap (LaurentPolynomial K) (OriginalAiryLaurentAlgebra n a)).comp
      (algebraMap K[X] (LaurentPolynomial K))).toAlgebra
  letI : Module K[X] (OriginalAiryLaurentAlgebra n a) := Algebra.toModule
  letI : SMul K[X] (OriginalAiryLaurentAlgebra n a) := Algebra.toSMul
  letI : SMul (LaurentPolynomial K) (OriginalAiryLaurentAlgebra n a) := Algebra.toSMul
  letI : SMul (OriginalAiryInverseMonicAlgebra n a) (OriginalAiryLaurentAlgebra n a) := Algebra.toSMul
  letI : IsScalarTower K[X] (LaurentPolynomial K) (OriginalAiryLaurentAlgebra n a) :=
    IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower K[X] (OriginalAiryInverseMonicAlgebra n a)
      (OriginalAiryLaurentAlgebra n a) :=
    IsScalarTower.of_algebraMap_eq fun p => by
      change originalAiryInverseOverlapCoefficient n a p =
        originalAiryInverseChartForward n a
          (AdjoinRoot.of (originalAiryInverseSecondPolynomial n a)
            (AdjoinRoot.of (originalAiryInverseFirstPolynomial n) p))
      simp only [originalAiryInverseChartForward, AdjoinRoot.algebraMap_eq,
        AdjoinRoot.lift_of, originalAiryInverseFirstForward]
  refine ⟨IsBaseChange.of_equiv (originalAiryInverseLaurentEquiv n a).toLinearEquiv ?_⟩
  intro x
  change (1 : LaurentPolynomial K) • originalAiryInverseChartForward n a x =
    originalAiryInverseChartForward n a x
  exact one_smul _ _

end Suzuki
