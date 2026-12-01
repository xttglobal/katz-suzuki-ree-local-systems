/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.FourierTensorFamily
public import Ladic.AffineLineCoefficientCohomology

@[expose] public section

/-! Relative coefficient cohomology of the concrete Ree Fourier integrand.

The polynomial coefficient variable is the Fourier parameter; the outer variable
is the integration variable. The input includes its quadratic Kummer factor,
cubic Artin–Schreier phase and extension by zero from the multiplicative line.
The projective compactification is constructed.

The degree-one object is a coefficient-module sheaf on the parameter line. In
particular this does not discharge `ReeData.fourier`.
-/
namespace Ree
open Polynomial CategoryTheory AlgebraicGeometry Ladic
variable {K : Type} [CommRing K] [Nontrivial K] [CharP K 3]
  (ℓ : ℕ) [Fact ℓ.Prime]

noncomputable def fourierCoefficientCohomologySheaf (n degree : ℕ) :
    SheafOfModules.{1}
      (largeCoefficientRing (Spec (.of K[X])) (primeCoefficientField 3 ℓ)) :=
  (affineLineCoefficientCohomologyFunctor K[X] (primeCoefficientField 3 ℓ) degree).obj
    (fourierOpenTensorFamilySheaf ℓ n)

noncomputable def fourierCoefficientSheaf (n : ℕ) :
    SheafOfModules.{1}
      (largeCoefficientRing (Spec (.of K[X])) (primeCoefficientField 3 ℓ)) :=
  fourierCoefficientCohomologySheaf ℓ n 1

noncomputable def fourierCoefficientCohomologyZeroIso (n : ℕ) :
    fourierCoefficientCohomologySheaf (K := K) ℓ n 0 ≅
      (largeCoefficientPushforward (primeCoefficientField 3 ℓ)
        (projectiveLineStructureMap K[X])).obj
        ((largeCoefficientOpenExtension (primeCoefficientField 3 ℓ)
          (affineLineProjectiveInclusion K[X])).obj (fourierOpenTensorFamilySheaf ℓ n)) :=
  (affineLineCoefficientCohomologyZeroIso K[X] (primeCoefficientField 3 ℓ)).app _

end Ree
