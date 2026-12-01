/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.OriginalSuzukiAiryIntrinsicNormalizationOverlap
import Ladic.OriginalSuzukiAiryReciprocalBaseProper
import Mathlib.AlgebraicGeometry.Morphisms.Finite

/-! The inverse normalization has the original Laurent cover as its
principal open, retaining the map into its canonical function field. Its
finite coefficient map is the inverse chart of the normalized proper curve. -/
noncomputable section
namespace Suzuki
open Polynomial CategoryTheory AlgebraicGeometry
set_option autoImplicit false
variable {K : Type} [Field K] [CharP K 2]

def originalAiryNormalOverlapHom (n : ℕ) (a : K) :
    OriginalAiryIntrinsicInverseNormalization n a →+* OriginalAiryLaurentAlgebra n a :=
  Classical.choose (originalAiryIntrinsicNormalization_overlap n a)

theorem originalAiryNormalOverlapHom_base (n : ℕ) (a : K) :
    (originalAiryNormalOverlapHom n a).comp
      (algebraMap K[X] (OriginalAiryIntrinsicInverseNormalization n a)) =
      originalAiryInverseOverlapCoefficient n a :=
  (Classical.choose_spec (originalAiryIntrinsicNormalization_overlap n a)).1

theorem originalAiryNormalOverlapHom_fraction (n : ℕ) (a : K)
    (x : OriginalAiryIntrinsicInverseNormalization n a) :
    originalAiryLaurentFractionHom n a (originalAiryNormalOverlapHom n a x) =
      (x : FractionRing (OriginalAiryInverseMonicAlgebra n a)) :=
  (Classical.choose_spec (originalAiryIntrinsicNormalization_overlap n a)).2.1 x

instance originalAiryNormalOverlapAlgebra (n : ℕ) (a : K) :
    Algebra (OriginalAiryIntrinsicInverseNormalization n a) (OriginalAiryLaurentAlgebra n a) :=
  (originalAiryNormalOverlapHom n a).toAlgebra

instance originalAiryNormalOverlapLocalization (n : ℕ) (a : K) :
    IsLocalization.Away
      (algebraMap K[X] (OriginalAiryIntrinsicInverseNormalization n a) X)
      (OriginalAiryLaurentAlgebra n a) :=
  (Classical.choose_spec (originalAiryIntrinsicNormalization_overlap n a)).2.2

instance originalAiryIntrinsicInverseNormalization_finite (n : ℕ) (a : K) :
    Module.Finite K[X] (OriginalAiryIntrinsicInverseNormalization n a) :=
  (originalAiryIntrinsicInverseNormalization_finite_dedekind n a).1

instance originalAiryIntrinsicInverseNormalization_dedekind (n : ℕ) (a : K) :
    IsDedekindDomain (OriginalAiryIntrinsicInverseNormalization n a) :=
  (originalAiryIntrinsicInverseNormalization_finite_dedekind n a).2

def originalAiryNormalInverseScheme (n : ℕ) (a : K) : Scheme :=
  Spec (.of (OriginalAiryIntrinsicInverseNormalization n a))

def originalAiryNormalInverseCoverMap (n : ℕ) (a : K) :
    originalAiryNormalInverseScheme n a ⟶ Spec (.of K[X]) :=
  Spec.map (CommRingCat.ofHom (algebraMap K[X] (OriginalAiryIntrinsicInverseNormalization n a)))

def originalAiryLaurentToNormalInverse (n : ℕ) (a : K) :
    originalAiryLaurentScheme n a ⟶ originalAiryNormalInverseScheme n a :=
  Spec.map (CommRingCat.ofHom (originalAiryNormalOverlapHom n a))

instance originalAiryLaurentToNormalInverse_open (n : ℕ) (a : K) :
    IsOpenImmersion (originalAiryLaurentToNormalInverse n a) :=
  IsOpenImmersion.of_isLocalization
    (algebraMap K[X] (OriginalAiryIntrinsicInverseNormalization n a) X)

instance originalAiryNormalInverseCoverMap_finite (n : ℕ) (a : K) :
    IsFinite (originalAiryNormalInverseCoverMap n a) := by
  change IsFinite (Spec.map (CommRingCat.ofHom
    (algebraMap K[X] (OriginalAiryIntrinsicInverseNormalization n a))))
  rw [IsFinite.SpecMap_iff]
  exact RingHom.finite_algebraMap.mpr inferInstance

theorem originalAiryNormalInverseCover_cartesian (n : ℕ) (a : K) :
    IsPullback (originalAiryLaurentToNormalInverse n a) (originalAiryLaurentCoverMap n a)
      (originalAiryNormalInverseCoverMap n a) (OriginalAiryReciprocalBase.negative (K := K)) := by
  let N := OriginalAiryIntrinsicInverseNormalization n a
  let L := LaurentPolynomial K
  let B := OriginalAiryLaurentAlgebra n a
  letI := originalAiryInverseLaurentBaseAlgebra (K := K)
  letI : Module K[X] L := Algebra.toModule
  letI : SMul K[X] L := Algebra.toSMul
  letI : Algebra K[X] B := ((algebraMap L B).comp (algebraMap K[X] L)).toAlgebra
  letI : Module K[X] B := Algebra.toModule
  letI : SMul K[X] B := Algebra.toSMul
  letI : SMul L B := Algebra.toSMul
  letI : SMul N B := Algebra.toSMul
  letI : IsScalarTower K[X] L B := IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower K[X] N B := IsScalarTower.of_algebraMap_eq' (originalAiryNormalOverlapHom_base n a).symm
  letI : IsLocalization.Away (X : K[X]) L := originalAiryInverseLaurentBase_localization
  letI : IsLocalization (Algebra.algebraMapSubmonoid N (Submonoid.powers (X : K[X]))) B := by
    rw [Algebra.algebraMapSubmonoid_powers]
    infer_instance
  letI : Algebra.IsPushout K[X] N L B :=
    (Algebra.isLocalization_iff_isPushout (Submonoid.powers (X : K[X])) L).mp inferInstance
  exact isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_of_isPushout K[X] N L B)

def originalAiryNormalInverseToMonicHom (n : ℕ) (a : K) :
    OriginalAiryInverseMonicAlgebra n a →ₐ[K[X]] OriginalAiryIntrinsicInverseNormalization n a :=
  IsIntegralClosure.lift K[X] (OriginalAiryIntrinsicInverseNormalization n a)
    (FractionRing (OriginalAiryInverseMonicAlgebra n a))

theorem originalAiryNormalInverseToMonicHom_overlap (n : ℕ) (a : K) :
    (originalAiryNormalOverlapHom n a).comp (originalAiryNormalInverseToMonicHom n a).toRingHom =
      originalAiryInverseChartForward n a := by
  apply RingHom.ext
  intro x
  apply IsFractionRing.injective (OriginalAiryLaurentAlgebra n a)
    (FractionRing (OriginalAiryInverseMonicAlgebra n a))
  change originalAiryLaurentFractionHom n a
      (originalAiryNormalOverlapHom n a (originalAiryNormalInverseToMonicHom n a x)) =
    originalAiryLaurentFractionHom n a (originalAiryInverseChartForward n a x)
  rw [originalAiryNormalOverlapHom_fraction]
  exact (IsIntegralClosure.algebraMap_lift K[X]
      (OriginalAiryIntrinsicInverseNormalization n a)
      (FractionRing (OriginalAiryInverseMonicAlgebra n a)) x).trans
    (IsScalarTower.algebraMap_apply (OriginalAiryInverseMonicAlgebra n a)
      (OriginalAiryLaurentAlgebra n a) (FractionRing (OriginalAiryInverseMonicAlgebra n a)) x)

end Suzuki
