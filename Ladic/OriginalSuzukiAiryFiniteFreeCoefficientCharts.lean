/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.OriginalSuzukiAiryNativePicardNorm
import Ladic.NativeFiniteProjectiveAffineLineCoordinates
import Mathlib.RingTheory.TensorProduct.Free
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Both polynomial charts of the same original rank-four Airy cover
remain finite free after arbitrary coefficient extension. Their spectra
are the Cartesian pullbacks of the original polynomial-cover charts.
Every line on either pulled chart has a finite projective polynomial
module, constructed from its affine Picard module; no section/cochain or
tensor-Hom comparison is used. The coefficient algebra may be nonreduced
or the zero ring. -/
noncomputable section
namespace Suzuki
open CategoryTheory AlgebraicGeometry Polynomial Ladic
open scoped TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {K B : Type} [Field K] [CharP K 2] [CommRing B] [Algebra K B]

local instance originalAiryPolynomialCoefficientAlgebra : Algebra K[X] B[X] :=
  (Polynomial.mapRingHom (algebraMap K B)).toAlgebra

abbrev OriginalAiryPositiveCoefficientChartAlgebra (n : ℕ) (a : K) :=
  B[X] ⊗[K[X]] OriginalAiryAffineAlgebra n a

abbrev OriginalAiryInverseCoefficientChartAlgebra (n : ℕ) (a : K) :=
  B[X] ⊗[K[X]] OriginalAiryIntrinsicInverseNormalization n a

instance originalAiryPositiveCoefficientChart_free (n : ℕ) (a : K) :
    Module.Free B[X] (OriginalAiryPositiveCoefficientChartAlgebra (B := B) n a) :=
  inferInstance

instance originalAiryPositiveCoefficientChart_finite (n : ℕ) (a : K) :
    Module.Finite B[X] (OriginalAiryPositiveCoefficientChartAlgebra (B := B) n a) :=
  inferInstance

instance originalAiryInverseCoefficientChart_free (n : ℕ) (a : K) :
    Module.Free B[X] (OriginalAiryInverseCoefficientChartAlgebra (B := B) n a) :=
  inferInstance

instance originalAiryInverseCoefficientChart_finite (n : ℕ) (a : K) :
    Module.Finite B[X] (OriginalAiryInverseCoefficientChartAlgebra (B := B) n a) :=
  inferInstance

theorem originalAiryPositiveCoefficientChart_cartesian (n : ℕ) (a : K) :
    IsPullback
      (Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight (R := K[X]) (A := B[X])
          (B := OriginalAiryAffineAlgebra n a)).toRingHom))
      (Spec.map (CommRingCat.ofHom (algebraMap B[X]
        (OriginalAiryPositiveCoefficientChartAlgebra (B := B) n a))))
      (originalAiryAffineCoverMap n a)
      (Spec.map (CommRingCat.ofHom (algebraMap K[X] B[X]))) :=
  (isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_tensorProduct K[X] B[X] (OriginalAiryAffineAlgebra n a))).flip

theorem originalAiryInverseCoefficientChart_cartesian (n : ℕ) (a : K) :
    IsPullback
      (Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight (R := K[X]) (A := B[X])
          (B := OriginalAiryIntrinsicInverseNormalization n a)).toRingHom))
      (Spec.map (CommRingCat.ofHom (algebraMap B[X]
        (OriginalAiryInverseCoefficientChartAlgebra (B := B) n a))))
      (originalAiryNormalInverseCoverMap n a)
      (Spec.map (CommRingCat.ofHom (algebraMap K[X] B[X]))) :=
  (isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_tensorProduct K[X] B[X]
      (OriginalAiryIntrinsicInverseNormalization n a))).flip

theorem originalAiryPositiveCoefficientChart_rank [Nontrivial B] (n : ℕ) (a : K) :
    Module.finrank B[X] (OriginalAiryPositiveCoefficientChartAlgebra (B := B) n a) = 4 :=
  (Module.finrank_baseChange (R := B[X]) (S := K[X])
    (M' := OriginalAiryAffineAlgebra n a)).trans
      (wittAlgebra_finrank (actualAiryParameterPhase n a))

theorem originalAiryInverseCoefficientChart_rank [Nontrivial B] (n : ℕ) (a : K) :
    Module.finrank B[X] (OriginalAiryInverseCoefficientChartAlgebra (B := B) n a) = 4 :=
  (Module.finrank_baseChange (R := B[X]) (S := K[X])
    (M' := OriginalAiryIntrinsicInverseNormalization n a)).trans
      (originalAiryIntrinsicInverseNormalization_rank n a)

def originalAiryPositiveCoefficientLineCoordinates (n : ℕ) (a : K)
    (L : NativeGeometricLine
      (Spec (CommRingCat.of (OriginalAiryPositiveCoefficientChartAlgebra (B := B) n a)))) :
    let S := OriginalAiryPositiveCoefficientChartAlgebra (B := B) n a
    letI := Module.compHom (nativeAffineLineCoordinateModule S L) (algebraMap B[X] S)
    FiniteProjectiveSplitCoordinates B[X] (nativeAffineLineCoordinateModule S L) :=
  nativeFiniteProjectiveAffineLineCoordinates
    (OriginalAiryPositiveCoefficientChartAlgebra (B := B) n a) B[X] L

def originalAiryInverseCoefficientLineCoordinates (n : ℕ) (a : K)
    (L : NativeGeometricLine
      (Spec (CommRingCat.of (OriginalAiryInverseCoefficientChartAlgebra (B := B) n a)))) :
    let S := OriginalAiryInverseCoefficientChartAlgebra (B := B) n a
    letI := Module.compHom (nativeAffineLineCoordinateModule S L) (algebraMap B[X] S)
    FiniteProjectiveSplitCoordinates B[X] (nativeAffineLineCoordinateModule S L) :=
  nativeFiniteProjectiveAffineLineCoordinates
    (OriginalAiryInverseCoefficientChartAlgebra (B := B) n a) B[X] L

end Suzuki
