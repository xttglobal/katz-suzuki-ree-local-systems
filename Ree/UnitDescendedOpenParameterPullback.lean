/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.UnitDescendedParameterPullback
public import Ree.UnitFourierOpenCohomology
public import Ladic.CoefficientCartesianOpenBaseChange

/-! The original descended integrand with extension by zero commutes with
coefficient-parameter pullback. Its open integration square is proved on
prime ideals, and both original character factors are retained. -/

@[expose] public noncomputable section
namespace Ree
open Polynomial CategoryTheory Limits AlgebraicGeometry Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {A B : Type} [CommRing A] [Nontrivial A] [CharP A 3]
  [CommRing B] [Nontrivial B] [CharP B 3] (φ : A →+* B)

def unitDescendedAffineParameterMorphism : Spec (.of B[X]) ⟶ Spec (.of A[X]) :=
  Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom φ))

theorem unitDescendedParameter_multiplicativeLine :
    unitDescendedParameterMorphism φ ≫ multiplicativeLineInclusion A =
      multiplicativeLineInclusion B ≫ unitDescendedAffineParameterMorphism φ := by
  rw [unitDescendedParameterMorphism, unitDescendedAffineParameterMorphism,
    multiplicativeLineInclusion, multiplicativeLineInclusion,
    ← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  exact unitDescendedParameterMap_toLaurent φ

theorem unitDescendedAffineParameter_preimage_open :
    unitDescendedAffineParameterMorphism φ ⁻¹ᵁ
        (multiplicativeLineInclusion A).opensRange =
      (multiplicativeLineInclusion B).opensRange := by
  apply TopologicalSpace.Opens.ext
  change unitDescendedAffineParameterMorphism φ ⁻¹'
      Set.range (multiplicativeLineInclusion A) =
    Set.range (multiplicativeLineInclusion B)
  rw [multiplicativeLineInclusion_range, multiplicativeLineInclusion_range]
  ext p
  change (Polynomial.mapRingHom φ) X ∉ p.asIdeal ↔ X ∉ p.asIdeal
  simp only [Polynomial.coe_mapRingHom, Polynomial.map_X]

theorem unitDescendedParameter_multiplicativeLine_isPullback :
    IsPullback (unitDescendedParameterMorphism φ) (multiplicativeLineInclusion B)
      (multiplicativeLineInclusion A) (unitDescendedAffineParameterMorphism φ) :=
  IsOpenImmersion.isPullback _ _ _ _
    (unitDescendedParameter_multiplicativeLine φ).symm
    (unitDescendedAffineParameter_preimage_open φ)

variable (ℓ : ℕ) [Fact ℓ.Prime]

def unitDescendedOpenTensor_parameterPullbackIso (n : ℕ) (u : Aˣ) :
    (largeCoefficientPullback (primeCoefficientField 3 ℓ)
      (unitDescendedAffineParameterMorphism φ)).obj (unitDescendedOpenTensorSheaf ℓ n u) ≅
      unitDescendedOpenTensorSheaf ℓ n (Units.map φ.toMonoidHom u) :=
  (largeCoefficientOpenExtensionBaseChangeIso (primeCoefficientField 3 ℓ)
    (unitDescendedParameterMorphism φ) (multiplicativeLineInclusion B)
    (multiplicativeLineInclusion A) (unitDescendedAffineParameterMorphism φ)
    (unitDescendedParameter_multiplicativeLine_isPullback φ)).app
      (unitDescendedTensorSheaf ℓ n u) ≪≫
  (largeCoefficientOpenExtension (primeCoefficientField 3 ℓ)
    (multiplicativeLineInclusion B)).mapIso
      (unitDescendedTensor_parameterPullbackIso φ ℓ n u)

end Ree
