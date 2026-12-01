/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.GlobalFourierTensorDescent
public import Ree.UnitFourierOpenCohomology
public import Ladic.CoefficientCartesianOpenBaseChange

/-! The original global Fourier integrand, including extension by zero,
restricted to the invertible parameter ring. The integration-open Cartesian
square is proved on prime ideals; both original factors are retained. -/

@[expose] public noncomputable section
namespace Ree
open Polynomial CategoryTheory Limits AlgebraicGeometry Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable (K : Type) [CommRing K] [Nontrivial K] [CharP K 3]

def globalFourierAffineParameterMorphism :
    Spec (.of (Polynomial (LaurentPolynomial K))) ⟶ Spec (.of K[X][X]) :=
  Spec.map (CommRingCat.ofHom
    (Polynomial.mapRingHom (Polynomial.toLaurent : K[X] →+* LaurentPolynomial K)))

 theorem globalFourierParameter_multiplicativeLine :
    globalFourierParameterMorphism K ≫ multiplicativeLineInclusion K[X] =
      multiplicativeLineInclusion (LaurentPolynomial K) ≫
        globalFourierAffineParameterMorphism K := by
  rw [globalFourierParameterMorphism, globalFourierAffineParameterMorphism,
    multiplicativeLineInclusion, multiplicativeLineInclusion,
    ← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  exact globalFourierParameter_toLaurent K

 theorem globalFourierAffineParameter_preimage_open :
    globalFourierAffineParameterMorphism K ⁻¹ᵁ
        (multiplicativeLineInclusion K[X]).opensRange =
      (multiplicativeLineInclusion (LaurentPolynomial K)).opensRange := by
  apply TopologicalSpace.Opens.ext
  change globalFourierAffineParameterMorphism K ⁻¹'
      Set.range (multiplicativeLineInclusion K[X]) =
    Set.range (multiplicativeLineInclusion (LaurentPolynomial K))
  rw [multiplicativeLineInclusion_range, multiplicativeLineInclusion_range]
  ext p
  change (Polynomial.mapRingHom (Polynomial.toLaurent : K[X] →+* LaurentPolynomial K)) X
      ∉ p.asIdeal ↔ X ∉ p.asIdeal
  simp only [Polynomial.coe_mapRingHom, Polynomial.map_X]

 theorem globalFourierParameter_multiplicativeLine_isPullback :
    IsPullback (globalFourierParameterMorphism K)
      (multiplicativeLineInclusion (LaurentPolynomial K))
      (multiplicativeLineInclusion K[X]) (globalFourierAffineParameterMorphism K) :=
  IsOpenImmersion.isPullback _ _ _ _
    (globalFourierParameter_multiplicativeLine K).symm
    (globalFourierAffineParameter_preimage_open K)

variable (ℓ : ℕ) [Fact ℓ.Prime]

def globalFourierOpenTensor_parameterIso (n : ℕ) :
    (largeCoefficientPullback (primeCoefficientField 3 ℓ)
      (globalFourierAffineParameterMorphism K)).obj
        (fourierOpenTensorFamilySheaf (K := K) ℓ n) ≅
      unitFourierOpenTensorSheaf ℓ n (multiplicativeCoordinate K) :=
  (largeCoefficientOpenExtensionBaseChangeIso (primeCoefficientField 3 ℓ)
    (globalFourierParameterMorphism K) (multiplicativeLineInclusion (LaurentPolynomial K))
    (multiplicativeLineInclusion K[X]) (globalFourierAffineParameterMorphism K)
    (globalFourierParameter_multiplicativeLine_isPullback K)).app
      (fourierTensorFamilySheaf (K := K) ℓ n) ≪≫
  (largeCoefficientOpenExtension (primeCoefficientField 3 ℓ)
    (multiplicativeLineInclusion (LaurentPolynomial K))).mapIso
      (globalFourierTensor_parameterIso K ℓ n)

end Ree
