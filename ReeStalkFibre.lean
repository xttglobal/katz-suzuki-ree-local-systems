/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.GlobalFourierDegreeEParameterDescent
import Ree.OriginalLocalFourierNativeProductDeckCohomology

/-! The degree-one descended Ree coefficient sheaf at the geometric
parameter `u = s ^ (q * (q - 1))`. The displayed equivalences retain the
original quadratic and cubic factors, and land on the compact cohomology
of the original product cover with its deck-character inclusion. The
radicial parameter comparison is an explicit input below. Classical
compact-support base change gives the corresponding comparison for étale
cohomology and its semilinear action.
-/
noncomputable section
namespace Ree
open Polynomial CategoryTheory AlgebraicGeometry Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 150000

variable {K : Type} [Field K] [CharP K 3]

private theorem unitDescendedTensorSheaf_eq (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ) (u : Kˣ) :
    unitDescendedTensorSheaf ℓ n u = descendedTensorSheaf ℓ n u := by
  have h : unitDescendedCubicPhase n u = descendedCubicPhase n (u : K) := by
    unfold unitDescendedCubicPhase descendedCubicPhase
    rw [Units.val_inv_eq_inv_val]
  unfold unitDescendedTensorSheaf descendedTensorSheaf unitDescendedCubicSheaf descendedLaurentCubicSheaf
  rw [h]
  rfl

/-- Exact change of integration coordinate from the descended parameter
`u=s^{q(q-1)}` to the local tensor defining the product cover. -/
def originalDescendedLocalFibreIso (ℓ : ℕ) [Fact ℓ.Prime] (n degree : ℕ) (s : Kˣ) :
    (affineLineCoefficientCohomologyFunctor K (primeCoefficientField 3 ℓ) degree).obj
      (unitDescendedOpenTensorSheaf ℓ n (s ^ (q n * (q n - 1)))) ≅
    (reeLocalCoefficientCohomologyFunctor (K := K) ℓ degree).obj (localTensorSheaf ℓ n s) := by
  let L := primeCoefficientField 3 ℓ
  let r := s ^ a n
  let u := s ^ (q n * (q n - 1))
  let j := multiplicativeLineInclusion K
  let F := affineLineCoefficientCohomologyFunctor K L degree
  let scale := Spec.map (CommRingCat.ofHom (affineLineUnitPolynomialScale K r))
  let S := unitDescendedTensorSheaf ℓ n u
  let T := localTensorSheaf ℓ n s
  have hscale : unitLaurentScaleMorphism r = laurentCoordinateScaleMorphism r := rfl
  have hT : (largeCoefficientPullback L (unitLaurentScaleMorphism r)).obj S ≅ T := by
    change (largeCoefficientPullback L (unitLaurentScaleMorphism r)).obj
      (unitDescendedTensorSheaf ℓ n u) ≅ T
    rw [hscale, unitDescendedTensorSheaf_eq]
    exact descendedTensor_localPullbackIso ℓ n s
  let e := (largeCoefficientOpenExtensionBaseChangeIso L (unitLaurentScaleMorphism r)
    j j scale (unitLaurentScale_multiplicativeLine_isPullback r)).app S
  exact (unitFourierCohomologyCoordinateIso ℓ r degree).app
    (unitDescendedOpenTensorSheaf ℓ n u) ≪≫
      F.mapIso (e ≪≫ (largeCoefficientOpenExtension L j).mapIso hT)

variable {F : Type} [Field F] [CharP F 3] [Algebra F K]

/-- The descended geometric parameter after absolute q-Frobenius on the
defining-field line and the chosen tame root `s`. -/
def originalDescendedLocalParameter (n : ℕ) (s : Kˣ) : LaurentPolynomial F →+* K :=
  LaurentPolynomial.eval₂ (algebraMap F K) (s ^ (q n * (q n - 1)))

omit [CharP K 3] [CharP F 3] in
theorem originalDescendedLocalParameter_coordinate (n : ℕ) (s : Kˣ) :
    Units.map (originalDescendedLocalParameter (F := F) n s).toMonoidHom
      (multiplicativeCoordinate F) = s ^ (q n * (q n - 1)) := by
  apply Units.ext
  change LaurentPolynomial.eval₂ (algebraMap F K) (s ^ (q n * (q n - 1)))
    (LaurentPolynomial.T (1 : ℤ)) = _
  simpa only [Nat.cast_one, pow_one] using LaurentPolynomial.eval₂_T_n (algebraMap F K)
    (s ^ (q n * (q n - 1))) 1

/-- The comparison at the parameter of the original descended family. The
base-change API requires a weakly étale map, whereas the geometric parameter
here includes absolute q-Frobenius. This type specifies the exact objects to
compare at that step. -/
def OriginalDescendedParameterBaseChange (ℓ : ℕ) [Fact ℓ.Prime]
    (n degree : ℕ) (s : Kˣ) :=
    (largeCoefficientPullback (primeCoefficientField 3 ℓ)
      (Spec.map (CommRingCat.ofHom (originalDescendedLocalParameter (F := F) n s)))).obj
        (descendedFourierCoefficientCohomologySheaf F ℓ n degree) ≅
    (affineLineCoefficientCohomologyFunctor K (primeCoefficientField 3 ℓ) degree).obj
      (unitDescendedOpenTensorSheaf ℓ n (s ^ (q n * (q n - 1))))

/-- The descended Fourier stalk maps to the original product character
using its two coefficient factors. -/
def originalDescendedLocalProductFibreIso (ℓ : ℕ) [Fact ℓ.Prime]
    (n degree : ℕ) (s : Kˣ)
    (baseChange : OriginalDescendedParameterBaseChange (F := F) ℓ n degree s) :
    (largeCoefficientPullback (primeCoefficientField 3 ℓ)
      (Spec.map (CommRingCat.ofHom (originalDescendedLocalParameter (F := F) n s)))).obj
        (descendedFourierCoefficientCohomologySheaf F ℓ n degree) ≅
      additiveCharacterSummand (originalLocalFourierProductCoverAction n s)
        (originalFourierProductCharacter ℓ) (originalLocalFourierCoverCohomologyFunctor ℓ degree) :=
  baseChange ≪≫ originalDescendedLocalFibreIso ℓ n degree s ≪≫
    originalLocalFourierCohomology_productCharacterIso ℓ n s degree

end Ree
