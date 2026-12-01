/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.OriginalSuzukiAiryInverseChartForward
import Ree.ReeRationalBase
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.AlgebraicGeometry.Morphisms.Finite

/-! The original positive Witt chart and its Laurent restriction. The cartesian
square is obtained from the universal Witt base-change isomorphism. -/
noncomputable section
namespace Suzuki
open Polynomial CategoryTheory AlgebraicGeometry
open scoped TensorProduct
set_option autoImplicit false
variable {K : Type} [Field K] [CharP K 2]

local instance airyAffineLaurentCharP : CharP (LaurentPolynomial K) 2 :=
  charP_of_injective_ringHom (LaurentPolynomial.C : K →+* LaurentPolynomial K).injective 2

abbrev OriginalAiryAffineAlgebra (n : ℕ) (a : K) :=
  WittAlgebra (actualAiryParameterPhase n a)

def originalAiryAffineOverlapHom (n : ℕ) (a : K) :
    OriginalAiryAffineAlgebra n a →ₐ[K[X]] OriginalAiryLaurentAlgebra n a :=
  wittBaseChangeHom (B := LaurentPolynomial K) (actualAiryParameterPhase n a)

instance originalAiryAffineOverlapAlgebra (n : ℕ) (a : K) :
    Algebra (OriginalAiryAffineAlgebra n a) (OriginalAiryLaurentAlgebra n a) :=
  (originalAiryAffineOverlapHom n a).toRingHom.toAlgebra

instance originalAiryAffineOverlapTower (n : ℕ) (a : K) :
    IsScalarTower K[X] (OriginalAiryAffineAlgebra n a) (OriginalAiryLaurentAlgebra n a) :=
  IsScalarTower.of_algebraMap_eq fun p => (originalAiryAffineOverlapHom n a).commutes p |>.symm

theorem originalAiryAffineOverlap_pushout (n : ℕ) (a : K) :
    Algebra.IsPushout K[X] (OriginalAiryAffineAlgebra n a) (LaurentPolynomial K)
      (OriginalAiryLaurentAlgebra n a) := by
  apply Algebra.IsPushout.symm
  constructor
  apply IsBaseChange.of_equiv
    (wittBaseChangeEquiv (B := LaurentPolynomial K) (actualAiryParameterPhase n a)).toLinearEquiv
  intro x
  change (AlgHom.liftEquiv K[X] (LaurentPolynomial K) _ _
    (originalAiryAffineOverlapHom n a)) (1 ⊗ₜ[K[X]] x) =
      originalAiryAffineOverlapHom n a x
  rw [AlgHom.liftEquiv_tmul, one_smul]

def originalAiryAffineScheme (n : ℕ) (a : K) : Scheme :=
  Spec (.of (OriginalAiryAffineAlgebra n a))

def originalAiryLaurentScheme (n : ℕ) (a : K) : Scheme :=
  Spec (.of (OriginalAiryLaurentAlgebra n a))

def originalAiryAffineCoverMap (n : ℕ) (a : K) :
    originalAiryAffineScheme n a ⟶ Spec (.of K[X]) :=
  Spec.map (CommRingCat.ofHom (algebraMap K[X] (OriginalAiryAffineAlgebra n a)))

def originalAiryLaurentCoverMap (n : ℕ) (a : K) :
    originalAiryLaurentScheme n a ⟶ Spec (.of (LaurentPolynomial K)) :=
  Spec.map (CommRingCat.ofHom (algebraMap (LaurentPolynomial K) (OriginalAiryLaurentAlgebra n a)))

def originalAiryLaurentToAffine (n : ℕ) (a : K) :
    originalAiryLaurentScheme n a ⟶ originalAiryAffineScheme n a :=
  Spec.map (CommRingCat.ofHom (originalAiryAffineOverlapHom n a).toRingHom)

theorem originalAiryAffineCover_cartesian (n : ℕ) (a : K) :
    IsPullback (originalAiryLaurentToAffine n a) (originalAiryLaurentCoverMap n a)
      (originalAiryAffineCoverMap n a) (Ree.InfinityChart.RationalBase.positive (K := K)) := by
  letI := originalAiryAffineOverlap_pushout n a
  rw [show Ree.InfinityChart.RationalBase.positive (K := K) =
    Spec.map (CommRingCat.ofHom (algebraMap K[X] (LaurentPolynomial K))) from
      congrArg (fun f : K[X] →+* LaurentPolynomial K => Spec.map (CommRingCat.ofHom f))
        (by
          apply Polynomial.ringHom_ext
          · intro c
            simp only [Ree.InfinityChart.laurentCoordinate, Polynomial.coe_eval₂RingHom,
              Polynomial.eval₂_C, LaurentPolynomial.algebraMap_eq_toLaurent,
              Polynomial.toLaurent_C]
          · simp only [Ree.InfinityChart.laurentCoordinate, Polynomial.coe_eval₂RingHom,
              Polynomial.eval₂_X, LaurentPolynomial.algebraMap_eq_toLaurent,
              Polynomial.toLaurent_X])]
  exact isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_of_isPushout K[X] (OriginalAiryAffineAlgebra n a)
      (LaurentPolynomial K) (OriginalAiryLaurentAlgebra n a))

instance originalAiryLaurentToAffine_open (n : ℕ) (a : K) :
    IsOpenImmersion (originalAiryLaurentToAffine n a) := by
  letI := originalAiryAffineOverlap_pushout n a
  letI : IsLocalization
      (Algebra.algebraMapSubmonoid (OriginalAiryAffineAlgebra n a) (Submonoid.powers (X : K[X])))
      (OriginalAiryLaurentAlgebra n a) :=
    (Algebra.isLocalization_iff_isPushout (Submonoid.powers (X : K[X]))
      (LaurentPolynomial K)).mpr inferInstance
  letI : IsLocalization.Away (algebraMap K[X] (OriginalAiryAffineAlgebra n a) X)
      (OriginalAiryLaurentAlgebra n a) := by
    unfold IsLocalization.Away
    rw [← Algebra.algebraMapSubmonoid_powers]
    infer_instance
  exact IsOpenImmersion.of_isLocalization (algebraMap K[X] (OriginalAiryAffineAlgebra n a) X)

instance originalAiryAffineCoverMap_finite (n : ℕ) (a : K) :
    IsFinite (originalAiryAffineCoverMap n a) := by
  change IsFinite (Spec.map (CommRingCat.ofHom
    (algebraMap K[X] (OriginalAiryAffineAlgebra n a))))
  rw [IsFinite.SpecMap_iff]
  exact RingHom.finite_algebraMap.mpr inferInstance

end Suzuki
