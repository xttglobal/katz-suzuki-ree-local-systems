/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.LaurentFourierParameter
public import Ladic.QuadraticKummerCharacterPullback

@[expose] public section

/-! # The quadratic–cubic tensor family for the Ree Fourier integrand
The two factors are compared under parameter inverse image. The tensor family, explicitly
specialized tensor sheaves and open extension are constructed. Tensor inverse-image
compatibility and relative compact-support pushforward remain separate steps; this file does
not define the Fourier transform.
-/
namespace Ree
open Polynomial CategoryTheory AlgebraicGeometry Ladic
variable {K : Type} [CommRing K] [Nontrivial K] [CharP K 3]
  (ℓ : ℕ) [Fact ℓ.Prime]

noncomputable def fourierCubicLaurentSheaf (n : ℕ) :
    SheafOfModules (coefficientRing (Spec (.of (LaurentPolynomial K[X]))) (primeCoefficientField 3 ℓ)) :=
  primeASLadicSheaf 3 ℓ (Polynomial.toLaurent (fourierPhase (K := K) n))

noncomputable def fourierCubicLaurentFiberSheaf (n : ℕ) (t : K) :
    SheafOfModules (coefficientRing (Spec (.of (LaurentPolynomial K))) (primeCoefficientField 3 ℓ)) :=
  primeASLadicSheaf 3 ℓ (Polynomial.toLaurent (katzPoly n + C t * X))

noncomputable def fourierQuadraticFamily_parameterIso (t : K) :
    pullbackLiftedCoefficientModule (primeCoefficientField 3 ℓ)
      (laurentFourierParameterMorphism t) (quadraticInputSheaf K[X] ℓ) ≅
    liftCoefficientModule (quadraticInputSheaf K ℓ) := by
  letI : Algebra (LaurentPolynomial K[X]) (LaurentPolynomial K) :=
    (laurentFourierParameterMap t).toAlgebra
  have e := quadraticKummerLadicSheaf_pullbackIso
    (A := LaurentPolynomial K[X]) (B := LaurentPolynomial K) ℓ (multiplicativeCoordinate K[X])
  change pullbackLiftedCoefficientModule (primeCoefficientField 3 ℓ)
      (laurentFourierParameterMorphism t) (quadraticInputSheaf K[X] ℓ) ≅
    liftCoefficientModule (quadraticKummerLadicSheaf ℓ
      (Units.map (laurentFourierParameterMap t).toMonoidHom (multiplicativeCoordinate K[X]))) at e
  rw [laurentFourierParameter_coordinate] at e
  exact e

noncomputable def fourierCubicLaurentSheaf_parameterIso (n : ℕ) (t : K) :
    pullbackLiftedCoefficientModule (primeCoefficientField 3 ℓ)
      (laurentFourierParameterMorphism t) (fourierCubicLaurentSheaf ℓ n) ≅
    liftCoefficientModule (fourierCubicLaurentFiberSheaf ℓ n t) := by
  letI : Algebra (LaurentPolynomial K[X]) (LaurentPolynomial K) :=
    (laurentFourierParameterMap t).toAlgebra
  have e := primeASLadicSheaf_pullbackIso 3
    (A := LaurentPolynomial K[X]) (B := LaurentPolynomial K) ℓ
    (Polynomial.toLaurent (fourierPhase (K := K) n))
  change pullbackLiftedCoefficientModule (primeCoefficientField 3 ℓ)
      (laurentFourierParameterMorphism t) (fourierCubicLaurentSheaf ℓ n) ≅
    liftCoefficientModule (primeASLadicSheaf 3 ℓ
      (laurentFourierParameterMap t (Polynomial.toLaurent (fourierPhase (K := K) n)))) at e
  rw [laurentFourierPhase_specialize] at e
  exact e

noncomputable def fourierTensorFamilySheaf (n : ℕ) :
    SheafOfModules.{1}
      (largeCoefficientRing (Spec (.of (LaurentPolynomial K[X]))) (primeCoefficientField 3 ℓ)) :=
  coefficientTensor (quadraticInputSheaf K[X] ℓ) (fourierCubicLaurentSheaf ℓ n)

noncomputable def fourierTensorFiberSheaf (n : ℕ) (t : K) :
    SheafOfModules.{1}
      (largeCoefficientRing (Spec (.of (LaurentPolynomial K))) (primeCoefficientField 3 ℓ)) :=
  coefficientTensor (quadraticInputSheaf K ℓ) (fourierCubicLaurentFiberSheaf ℓ n t)

theorem fourierTensorFamilySheaf_isLisse (n : ℕ) :
    IsLisseOfRank (fourierTensorFamilySheaf (K := K) ℓ n) 1 :=
  coefficientTensor_isLisseOfRank_one _ _
    (quadraticInputSheaf_isLisse K[X] ℓ) (primeASLadicSheaf_isLisse 3 ℓ _)

theorem fourierTensorFiberSheaf_isLisse (n : ℕ) (t : K) :
    IsLisseOfRank (fourierTensorFiberSheaf ℓ n t) 1 :=
  coefficientTensor_isLisseOfRank_one _ _
    (quadraticInputSheaf_isLisse K ℓ) (primeASLadicSheaf_isLisse 3 ℓ _)

theorem fourierTensorFiberSheaf_zero (n : ℕ) :
    fourierTensorFiberSheaf (K := K) ℓ n 0 = tensorInputSheaf K ℓ n := by
  simp [fourierTensorFiberSheaf, fourierCubicLaurentFiberSheaf, tensorInputSheaf, cubicInputSheaf]

noncomputable def fourierOpenTensorFamilySheaf (n : ℕ) :
    SheafOfModules.{1}
      (largeCoefficientRing (Spec (.of K[X][X])) (primeCoefficientField 3 ℓ)) :=
  (largeCoefficientOpenExtension (primeCoefficientField 3 ℓ) (multiplicativeLineInclusion K[X])).obj
    (fourierTensorFamilySheaf ℓ n)

noncomputable def fourierOpenTensorFamilySheaf_pullbackIso (n : ℕ) :
    (largeCoefficientPullback (primeCoefficientField 3 ℓ) (multiplicativeLineInclusion K[X])).obj
      (fourierOpenTensorFamilySheaf ℓ n) ≅ fourierTensorFamilySheaf ℓ n :=
  (largeCoefficientOpenExtensionPullbackIso (primeCoefficientField 3 ℓ)
    (multiplicativeLineInclusion K[X])).app (fourierTensorFamilySheaf ℓ n)

theorem fourierOpenTensorFamilySheaf_zeroSection_isZero (n : ℕ) :
    Limits.IsZero
      ((largeCoefficientPullback (primeCoefficientField 3 ℓ) (affineLineZeroSection K[X])).obj
        (fourierOpenTensorFamilySheaf ℓ n)) :=
  largeCoefficientPullback_openExtension_isZero (primeCoefficientField 3 ℓ)
    (multiplicativeLineInclusion K[X]) (affineLineZeroSection K[X])
    (multiplicativeLineInclusion_disjoint_zeroSection K[X]) (fourierTensorFamilySheaf ℓ n)
end Ree
