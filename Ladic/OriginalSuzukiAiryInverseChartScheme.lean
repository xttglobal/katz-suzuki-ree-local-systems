/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.OriginalSuzukiAiryInverseOverlapPushout
import Ladic.OriginalSuzukiAiryAffineChartScheme
import Ladic.OriginalSuzukiAiryReciprocalBaseProper

/-! The inverse monic chart is glued through its principal Laurent open,
using the checked isomorphism to the same original Witt cover. -/
noncomputable section
namespace Suzuki
open Polynomial CategoryTheory AlgebraicGeometry
set_option autoImplicit false
variable {K : Type} [Field K] [CharP K 2]

def originalAiryInverseScheme (n : ℕ) (a : K) : Scheme :=
  Spec (.of (OriginalAiryInverseMonicAlgebra n a))

def originalAiryInverseCoverMap (n : ℕ) (a : K) :
    originalAiryInverseScheme n a ⟶ Spec (.of K[X]) :=
  Spec.map (CommRingCat.ofHom (algebraMap K[X] (OriginalAiryInverseMonicAlgebra n a)))

def originalAiryLaurentToInverse (n : ℕ) (a : K) :
    originalAiryLaurentScheme n a ⟶ originalAiryInverseScheme n a :=
  Spec.map (CommRingCat.ofHom (originalAiryInverseChartForward n a))

private theorem inverseChart_geometry (n : ℕ) (a : K) :
    IsPullback (originalAiryLaurentToInverse n a) (originalAiryLaurentCoverMap n a)
      (originalAiryInverseCoverMap n a) (OriginalAiryReciprocalBase.negative (K := K)) ∧
      IsOpenImmersion (originalAiryLaurentToInverse n a) := by
  letI := originalAiryInverseLaurentBaseAlgebra (K := K)
  letI : Module K[X] (LaurentPolynomial K) := Algebra.toModule
  letI : SMul K[X] (LaurentPolynomial K) := Algebra.toSMul
  letI : Algebra K[X] (OriginalAiryLaurentAlgebra n a) :=
    ((algebraMap (LaurentPolynomial K) (OriginalAiryLaurentAlgebra n a)).comp
      (algebraMap K[X] (LaurentPolynomial K))).toAlgebra
  letI : Module K[X] (OriginalAiryLaurentAlgebra n a) := Algebra.toModule
  letI : SMul K[X] (OriginalAiryLaurentAlgebra n a) := Algebra.toSMul
  letI : SMul (LaurentPolynomial K) (OriginalAiryLaurentAlgebra n a) := Algebra.toSMul
  letI : SMul (OriginalAiryInverseMonicAlgebra n a) (OriginalAiryLaurentAlgebra n a) :=
    Algebra.toSMul
  letI : IsScalarTower K[X] (LaurentPolynomial K) (OriginalAiryLaurentAlgebra n a) :=
    IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower K[X] (OriginalAiryInverseMonicAlgebra n a)
      (OriginalAiryLaurentAlgebra n a) :=
    IsScalarTower.of_algebraMap_eq fun p => by
      change originalAiryInverseOverlapCoefficient n a p =
        originalAiryInverseChartForward n a
          (AdjoinRoot.of (originalAiryInverseSecondPolynomial n a)
            (AdjoinRoot.of (originalAiryInverseFirstPolynomial n) p))
      simp only [originalAiryInverseChartForward, AdjoinRoot.lift_of,
        originalAiryInverseFirstForward]
  letI : Algebra.IsPushout K[X] (OriginalAiryInverseMonicAlgebra n a)
      (LaurentPolynomial K) (OriginalAiryLaurentAlgebra n a) :=
    Algebra.IsPushout.symm (originalAiryInverseOverlap_pushout n a)
  refine ⟨?_, ?_⟩
  · exact isPullback_SpecMap_of_isPushout _ _ _ _
      (CommRingCat.isPushout_of_isPushout K[X] (OriginalAiryInverseMonicAlgebra n a)
        (LaurentPolynomial K) (OriginalAiryLaurentAlgebra n a))
  · letI : IsLocalization.Away (X : K[X]) (LaurentPolynomial K) :=
      originalAiryInverseLaurentBase_localization
    letI : IsLocalization
        (Algebra.algebraMapSubmonoid (OriginalAiryInverseMonicAlgebra n a)
          (Submonoid.powers (X : K[X]))) (OriginalAiryLaurentAlgebra n a) :=
      (Algebra.isLocalization_iff_isPushout (Submonoid.powers (X : K[X]))
        (LaurentPolynomial K)).mpr inferInstance
    letI : IsLocalization.Away (algebraMap K[X] (OriginalAiryInverseMonicAlgebra n a) X)
        (OriginalAiryLaurentAlgebra n a) := by
      unfold IsLocalization.Away
      rw [← Algebra.algebraMapSubmonoid_powers]
      infer_instance
    exact IsOpenImmersion.of_isLocalization (algebraMap K[X] (OriginalAiryInverseMonicAlgebra n a) X)

theorem originalAiryInverseCover_cartesian (n : ℕ) (a : K) :
    IsPullback (originalAiryLaurentToInverse n a) (originalAiryLaurentCoverMap n a)
      (originalAiryInverseCoverMap n a) (OriginalAiryReciprocalBase.negative (K := K)) :=
  (inverseChart_geometry n a).1

instance originalAiryLaurentToInverse_open (n : ℕ) (a : K) :
    IsOpenImmersion (originalAiryLaurentToInverse n a) :=
  (inverseChart_geometry n a).2

instance originalAiryInverseCoverMap_finite (n : ℕ) (a : K) :
    IsFinite (originalAiryInverseCoverMap n a) := by
  change IsFinite (Spec.map (CommRingCat.ofHom
    (algebraMap K[X] (OriginalAiryInverseMonicAlgebra n a))))
  rw [IsFinite.SpecMap_iff]
  exact RingHom.finite_algebraMap.mpr inferInstance

end Suzuki
