/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.FourierCoefficientSheaf
public import Ladic.ProductTorsorCharacterTensorIso
public import Ladic.CompactifiedCharacterSummand

/-! The original BOTH-factor Ree Fourier coefficient family is the
chosen-character summand of cohomology of its quadratic-times-cubic product
cover. Its original parameter and projective compactification remain fixed.
This constructs the character comparison; numerical rank, nearby-cycle
comparison and Gross identification remain separate. -/

@[expose] public noncomputable section
namespace Ree
open Polynomial CategoryTheory Limits AlgebraicGeometry Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable (K : Type) [CommRing K] [Nontrivial K] [CharP K 3]

abbrev OriginalFourierCoverGroup := ℤˣ × Multiplicative (ZMod 3)

def originalFourierProductCover (n : ℕ) :
    (Spec (.of (LaurentPolynomial K[X]))).ProEt :=
  quadraticKummerProetaleObject (multiplicativeCoordinate K[X]) ⨯
    primeASProetaleObject 3 (Polynomial.toLaurent (fourierPhase (K := K) n))

def originalFourierProductCoverAction (n : ℕ) :
    OriginalFourierCoverGroup →* Aut (originalFourierProductCover K n) :=
  productTorsorDeckAction
    (quadraticKummerProetaleAction (multiplicativeCoordinate K[X]))
    (primeASProetaleAction 3 (Polynomial.toLaurent (fourierPhase (K := K) n)))

variable (ℓ : ℕ) [Fact ℓ.Prime]

def originalFourierProductCharacter : OriginalFourierCoverGroup →*
    (primeCoefficientField 3 ℓ)ˣ :=
  ((quadraticSignCharacter (primeCoefficientField 3 ℓ)).comp
    (MonoidHom.fst ℤˣ (Multiplicative (ZMod 3)))) *
  ((primeCoefficientCharacter 3 ℓ).comp
    (MonoidHom.snd ℤˣ (Multiplicative (ZMod 3))))

/-- Both original integrand factors are identified with the product
character on their original finite torsors. -/
def originalFourierProductCover_integrandIso (n : ℕ) :
    fourierTensorFamilySheaf (K := K) ℓ n ≅
      liftCoefficientModule (characterSheaf (originalFourierProductCoverAction K n)
        (originalFourierProductCharacter ℓ)) :=
  productTorsorCharacterTensorIso
    (quadraticKummerProetaleAction (multiplicativeCoordinate K[X]))
    (primeASProetaleAction 3 (Polynomial.toLaurent (fourierPhase (K := K) n)))
    (quadraticSignCharacter (primeCoefficientField 3 ℓ)) (primeCoefficientCharacter 3 ℓ)
    (quadraticKummerProetaleObject_coversTop (multiplicativeCoordinate K[X]))
    (primeASProetaleObject_coversTop 3 (Polynomial.toLaurent (fourierPhase (K := K) n)))

/-- This is exactly the original extension-by-zero and specified projective
compact-support cohomology functor, starting with small coefficients. -/
def originalFourierCoverCohomologyFunctor (degree : ℕ) :
    SheafOfModules (coefficientRing (Spec (.of (LaurentPolynomial K[X])))
      (primeCoefficientField 3 ℓ)) ⥤
    SheafOfModules.{1} (largeCoefficientRing (Spec (.of K[X]))
      (primeCoefficientField 3 ℓ)) :=
  coefficientModuleLiftFunctor (Spec (.of (LaurentPolynomial K[X])))
    (primeCoefficientField 3 ℓ) ⋙
  largeCoefficientOpenExtension (primeCoefficientField 3 ℓ)
    (multiplicativeLineInclusion K[X]) ⋙
  affineLineCoefficientCohomologyFunctor K[X] (primeCoefficientField 3 ℓ) degree

instance originalFourierCoverCohomologyFunctor_additive (degree : ℕ) :
    (originalFourierCoverCohomologyFunctor K ℓ degree).Additive := by
  unfold originalFourierCoverCohomologyFunctor
  infer_instance

/-- The original specified Fourier cohomology, including both factors, is
realized as the chosen-character summand of the original product-cover
cohomology, for every derived degree. -/
def originalFourierCohomology_productCharacterIso (n degree : ℕ) :
    fourierCoefficientCohomologySheaf (K := K) ℓ n degree ≅
      additiveCharacterSummand (originalFourierProductCoverAction K n)
        (originalFourierProductCharacter ℓ)
        (originalFourierCoverCohomologyFunctor K ℓ degree) :=
  (largeCoefficientOpenExtension (primeCoefficientField 3 ℓ)
      (multiplicativeLineInclusion K[X]) ⋙
    affineLineCoefficientCohomologyFunctor K[X] (primeCoefficientField 3 ℓ) degree).mapIso
      (originalFourierProductCover_integrandIso K ℓ n) ≪≫
  characterSheafAdditiveIso (originalFourierProductCoverAction K n)
    (originalFourierProductCharacter ℓ) (originalFourierCoverCohomologyFunctor K ℓ degree)

/-- Retain the inverse-character convention on the original covering
module after the derived compact-support functor. -/
theorem originalFourierCohomology_productCharacter_action (n degree : ℕ)
    (g : OriginalFourierCoverGroup) :
    (originalFourierCohomology_productCharacterIso K ℓ n degree).hom ≫
      additiveCharacterSummandι (originalFourierProductCoverAction K n)
        (originalFourierProductCharacter ℓ) (originalFourierCoverCohomologyFunctor K ℓ degree) ≫
      (originalFourierCoverCohomologyFunctor K ℓ degree).map
        (coveringGroupAction (coefficientRing (Spec (.of (LaurentPolynomial K[X])))
          (primeCoefficientField 3 ℓ)) (originalFourierProductCover K n)
          (originalFourierProductCoverAction K n) g).hom =
    (originalFourierCohomology_productCharacterIso K ℓ n degree).hom ≫
      additiveCharacterSummandι (originalFourierProductCoverAction K n)
        (originalFourierProductCharacter ℓ) (originalFourierCoverCohomologyFunctor K ℓ degree) ≫
      (originalFourierCoverCohomologyFunctor K ℓ degree).map
        (coefficientScalar _ (↑(originalFourierProductCharacter ℓ g)⁻¹ :
          primeCoefficientField 3 ℓ)) := by
  exact congrArg (fun f =>
    (originalFourierCohomology_productCharacterIso K ℓ n degree).hom ≫ f)
    (additiveCharacterSummand_character (originalFourierProductCoverAction K n)
      (originalFourierProductCharacter ℓ) (originalFourierCoverCohomologyFunctor K ℓ degree) g)

end Ree
