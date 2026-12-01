/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.GlobalFourierOpenTensorDescent
public import Ree.FourierCoefficientSheaf
public import Ladic.AffineLineCoefficientOpenBaseChange

/-! Original global specified compact-support coefficient cohomology on the
parameter open Gm. Both original integrand factors and the original projective
compactification are retained. The resulting object is the descended-input
cohomology at t^e; identifying it with the inverse image of a descended global
family requires separate derived degree-e parameter exchange. -/

@[expose] public noncomputable section
namespace Ree
open Polynomial CategoryTheory Limits AlgebraicGeometry Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable (K : Type) [CommRing K] [Nontrivial K] [CharP K 3]
variable (ℓ : ℕ) [Fact ℓ.Prime]

instance globalFourierParameterBase_isOpenImmersion :
    IsOpenImmersion (Spec.map (CommRingCat.ofHom
      (Polynomial.toLaurent : K[X] →+* LaurentPolynomial K))) :=
  inferInstanceAs (IsOpenImmersion (multiplicativeLineInclusion K))

def globalFourierCohomology_parameterIso (n degree : ℕ) :
    (largeCoefficientPullback (primeCoefficientField 3 ℓ)
      (multiplicativeLineInclusion K)).obj
        (fourierCoefficientCohomologySheaf (K := K) ℓ n degree) ≅
      (affineLineCoefficientCohomologyFunctor (LaurentPolynomial K)
        (primeCoefficientField 3 ℓ) degree).obj
          (unitFourierOpenTensorSheaf ℓ n (multiplicativeCoordinate K)) :=
  (affineLineCoefficientOpenBaseChangeIso (primeCoefficientField 3 ℓ)
    (Polynomial.toLaurent : K[X] →+* LaurentPolynomial K) degree).app
      (fourierOpenTensorFamilySheaf (K := K) ℓ n) ≪≫
  (affineLineCoefficientCohomologyFunctor (LaurentPolynomial K)
    (primeCoefficientField 3 ℓ) degree).mapIso
      (globalFourierOpenTensor_parameterIso K ℓ n)

def globalFourierCohomology_descentIso (n degree : ℕ) :
    (largeCoefficientPullback (primeCoefficientField 3 ℓ)
      (multiplicativeLineInclusion K)).obj
        (fourierCoefficientCohomologySheaf (K := K) ℓ n degree) ≅
      (affineLineCoefficientCohomologyFunctor (LaurentPolynomial K)
        (primeCoefficientField 3 ℓ) degree).obj
          (unitDescendedOpenTensorSheaf ℓ n (multiplicativeCoordinate K ^ e n)) :=
  globalFourierCohomology_parameterIso K ℓ n degree ≪≫
    (unitDescendedFourierCohomologyIso ℓ n degree (multiplicativeCoordinate K)).symm

end Ree
