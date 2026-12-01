/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.GlobalFourierCohomologyDescent
public import Ree.UnitDescendedParameterCohomology
public import Ree.FourierDegreeEPowerCover

/-! The original global BOTH-factor compact-support coefficient cohomology
on Gm is the inverse image of the descended cohomology family under the
degree-e parameter map. Its weakly etale property and the higher
direct-image exchange are proved from the original constructions. This does
not identify a normalized classical Fourier sheaf or Gross model. -/

@[expose] public noncomputable section
namespace Ree
open Polynomial CategoryTheory AlgebraicGeometry Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable (K : Type) [CommRing K] [Nontrivial K] [CharP K 3]
  (ℓ : ℕ) [Fact ℓ.Prime]

def descendedFourierCoefficientCohomologySheaf (n degree : ℕ) :=
  (affineLineCoefficientCohomologyFunctor (LaurentPolynomial K)
    (primeCoefficientField 3 ℓ) degree).obj
      (unitDescendedOpenTensorSheaf ℓ n (multiplicativeCoordinate K))

def descendedFourierCohomology_degreeEPullbackIso (n degree : ℕ) :
    (largeCoefficientPullback (primeCoefficientField 3 ℓ)
      (fourierDegreeEParameterMap K n)).obj
        (descendedFourierCoefficientCohomologySheaf K ℓ n degree) ≅
      (affineLineCoefficientCohomologyFunctor (LaurentPolynomial K)
        (primeCoefficientField 3 ℓ) degree).obj
          (unitDescendedOpenTensorSheaf ℓ n (multiplicativeCoordinate K ^ e n)) := by
  letI : Etale (fourierDegreeEParameterMap K n) := fourierDegreeEParameterMap_etale K n
  letI : WeaklyEtale (Spec.map (CommRingCat.ofHom (laurentPowerRingHom K (e n)))) :=
    inferInstanceAs (WeaklyEtale (fourierDegreeEParameterMap K n))
  have ep := unitDescendedCohomology_parameterPullbackIso
    (laurentPowerRingHom K (e n)) ℓ n degree (multiplicativeCoordinate K)
  have hc : Units.map (laurentPowerRingHom K (e n)).toMonoidHom
      (multiplicativeCoordinate K) = multiplicativeCoordinate K ^ e n := by
    apply Units.ext
    change laurentPowerRingHom K (e n) (LaurentPolynomial.T 1) =
      (LaurentPolynomial.T 1 : LaurentPolynomial K) ^ e n
    exact laurentPowerRingHom_variable K (e n)
  rw [hc] at ep
  exact ep

def globalFourierCohomology_degreeEDescentIso (n degree : ℕ) :
    (largeCoefficientPullback (primeCoefficientField 3 ℓ)
      (multiplicativeLineInclusion K)).obj
        (fourierCoefficientCohomologySheaf (K := K) ℓ n degree) ≅
      (largeCoefficientPullback (primeCoefficientField 3 ℓ)
        (fourierDegreeEParameterMap K n)).obj
          (descendedFourierCoefficientCohomologySheaf K ℓ n degree) :=
  globalFourierCohomology_descentIso K ℓ n degree ≪≫
    (descendedFourierCohomology_degreeEPullbackIso K ℓ n degree).symm

end Ree
