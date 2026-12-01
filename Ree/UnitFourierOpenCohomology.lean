/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.UnitFourierDescent
public import Ladic.AffineLineUnitScalingCohomology
public import Ladic.CoefficientPullbackIdentity
public import Ladic.CoefficientCartesianOpenBaseChange

/-! Two-factor unit substitution through extension by zero and the
specified relative compact-support cohomology. The coordinate automorphism
and both Cartesian squares are constructed. -/

@[expose] public noncomputable section
namespace Ree
open Polynomial CategoryTheory Limits AlgebraicGeometry Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {A : Type} [CommRing A] [Nontrivial A] [CharP A 3]

instance unitLaurentScaleMorphism_isIso (t : Aˣ) :
    IsIso (unitLaurentScaleMorphism t) :=
  inferInstanceAs (IsIso (unitLaurentScaleSchemeIso t).hom)

theorem unitLaurentScale_multiplicativeLine (t : Aˣ) :
    unitLaurentScaleMorphism t ≫ multiplicativeLineInclusion A =
      multiplicativeLineInclusion A ≫
        Spec.map (CommRingCat.ofHom (affineLineUnitPolynomialScale A t)) := by
  rw [unitLaurentScaleMorphism, multiplicativeLineInclusion, ← Spec.map_comp,
    ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro f
  change unitLaurentScale t (Polynomial.toLaurent f) =
    Polynomial.toLaurent (affineLineUnitPolynomialScale A t f)
  exact unitLaurentScale_toLaurent t f

theorem unitLaurentScale_multiplicativeLine_isPullback (t : Aˣ) :
    IsPullback (unitLaurentScaleMorphism t) (multiplicativeLineInclusion A)
      (multiplicativeLineInclusion A)
      (Spec.map (CommRingCat.ofHom (affineLineUnitPolynomialScale A t))) :=
  IsPullback.of_horiz_isIso ⟨unitLaurentScale_multiplicativeLine t⟩

variable (ℓ : ℕ) [Fact ℓ.Prime]

def unitDescendedOpenTensorSheaf (n : ℕ) (u : Aˣ) :=
  (largeCoefficientOpenExtension (primeCoefficientField 3 ℓ)
    (multiplicativeLineInclusion A)).obj (unitDescendedTensorSheaf ℓ n u)

def unitFourierOpenTensorSheaf (n : ℕ) (t : Aˣ) :=
  (largeCoefficientOpenExtension (primeCoefficientField 3 ℓ)
    (multiplicativeLineInclusion A)).obj (fourierTensorFiberSheaf ℓ n (t : A))

def unitDescendedOpenTensor_pullbackIso (n : ℕ) (t : Aˣ) :
    (largeCoefficientPullback (primeCoefficientField 3 ℓ)
      (Spec.map (CommRingCat.ofHom (affineLineUnitPolynomialScale A t)))).obj
        (unitDescendedOpenTensorSheaf ℓ n (t ^ e n)) ≅
    unitFourierOpenTensorSheaf ℓ n t :=
  (largeCoefficientOpenExtensionBaseChangeIso (primeCoefficientField 3 ℓ)
    (unitLaurentScaleMorphism t) (multiplicativeLineInclusion A)
    (multiplicativeLineInclusion A)
    (Spec.map (CommRingCat.ofHom (affineLineUnitPolynomialScale A t)))
    (unitLaurentScale_multiplicativeLine_isPullback t)).app
      (unitDescendedTensorSheaf ℓ n (t ^ e n)) ≪≫
  (largeCoefficientOpenExtension (primeCoefficientField 3 ℓ)
    (multiplicativeLineInclusion A)).mapIso (unitDescendedTensor_pullbackIso ℓ n t)

/-- The relative cohomology functor is invariant under the constructed
coordinate scaling, with identity inverse image on the base cancelled. -/
def unitFourierCohomologyCoordinateIso (t : Aˣ) (degree : ℕ) :
    relativeCompactificationCohomologyFunctor (primeCoefficientField 3 ℓ)
      (Spec.map (CommRingCat.ofHom (Polynomial.C : A →+* A[X])))
      (affineLineCompactification A) degree ≅
    largeCoefficientPullback (primeCoefficientField 3 ℓ)
      (Spec.map (CommRingCat.ofHom (affineLineUnitPolynomialScale A t))) ⋙
    relativeCompactificationCohomologyFunctor (primeCoefficientField 3 ℓ)
      (Spec.map (CommRingCat.ofHom (Polynomial.C : A →+* A[X])))
      (affineLineCompactification A) degree :=
  (Functor.rightUnitor _).symm ≪≫
    Functor.isoWhiskerLeft _
      (largeCoefficientPullbackIdentityIso (Spec (.of A))
        (primeCoefficientField 3 ℓ)).symm ≪≫
    affineLineUnitScalingCohomologyIso A (primeCoefficientField 3 ℓ) t degree

/-- Both factors of the unit-parameter Fourier input have the same
specified compact-support cohomology as the descended input at t^e. -/
def unitDescendedFourierCohomologyIso (n degree : ℕ) (t : Aˣ) :
    (relativeCompactificationCohomologyFunctor (primeCoefficientField 3 ℓ)
      (Spec.map (CommRingCat.ofHom (Polynomial.C : A →+* A[X])))
      (affineLineCompactification A) degree).obj
        (unitDescendedOpenTensorSheaf ℓ n (t ^ e n)) ≅
    (relativeCompactificationCohomologyFunctor (primeCoefficientField 3 ℓ)
      (Spec.map (CommRingCat.ofHom (Polynomial.C : A →+* A[X])))
      (affineLineCompactification A) degree).obj
        (unitFourierOpenTensorSheaf ℓ n t) :=
  (unitFourierCohomologyCoordinateIso ℓ t degree).app
      (unitDescendedOpenTensorSheaf ℓ n (t ^ e n)) ≪≫
    (relativeCompactificationCohomologyFunctor (primeCoefficientField 3 ℓ)
      (Spec.map (CommRingCat.ofHom (Polynomial.C : A →+* A[X])))
      (affineLineCompactification A) degree).mapIso
        (unitDescendedOpenTensor_pullbackIso ℓ n t)

end Ree
