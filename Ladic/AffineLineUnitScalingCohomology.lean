/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ProjectiveLineUnitScalingChart
public import Ladic.RelativeCompactificationOpenBaseChange

/-! Higher direct-image compatibility for the coordinate scaling inside the
specified affine/projective compactification. Both Cartesian squares are
proved from the constructed isomorphisms. This is a coordinate-change
exchange, not proper base change for an arbitrary parameter map and not
classical Fourier comparison. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory Limits AlgebraicGeometry Polynomial
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable (R : Type) [CommRing R]

theorem affineLineUnitPolynomialScale_inv_comp (r : Rˣ) :
    (affineLineUnitPolynomialScale R r).comp (affineLineUnitPolynomialScale R r⁻¹) =
      RingHom.id R[X] := by
  apply Polynomial.ringHom_ext
  · intro c
    simp [affineLineUnitPolynomialScale]
  · change affineLineUnitPolynomialScale R r
      (affineLineUnitPolynomialScale R r⁻¹ Polynomial.X) = Polynomial.X
    simp only [affineLineUnitPolynomialScale, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_X, Polynomial.eval₂_mul, Polynomial.eval₂_C]
    rw [← mul_assoc, ← Polynomial.C_mul, Units.inv_mul, map_one, one_mul]

def affineLineUnitScaleEquiv (r : Rˣ) : R[X] ≃+* R[X] :=
  RingEquiv.ofRingHom (affineLineUnitPolynomialScale R r)
    (affineLineUnitPolynomialScale R r⁻¹)
    (affineLineUnitPolynomialScale_inv_comp R r)
    (by simpa only [inv_inv] using affineLineUnitPolynomialScale_inv_comp R r⁻¹)

def affineLineUnitScaleSchemeIso (r : Rˣ) : Spec (.of R[X]) ≅ Spec (.of R[X]) :=
  Scheme.Spec.mapIso (affineLineUnitScaleEquiv R r).toCommRingCatIso.op

instance affineLineUnitScaleMorphism_isIso (r : Rˣ) :
    IsIso (Spec.map (CommRingCat.ofHom (affineLineUnitPolynomialScale R r))) :=
  inferInstanceAs (IsIso (affineLineUnitScaleSchemeIso R r).hom)

instance projectiveLineUnitScaleHom_isIso (r : Rˣ) :
    IsIso (projectiveLineUnitScaleHom R r) :=
  inferInstanceAs (IsIso (projectiveLineUnitScaleIso R r).hom)

theorem projectiveLineUnitScaleStructure_isPullback (r : Rˣ) :
    IsPullback (projectiveLineStructureMap R) (projectiveLineUnitScaleHom R r)
      (𝟙 (Spec (.of R))) (projectiveLineStructureMap R) := by
  letI : IsIso (𝟙 (Spec (.of R))) :=
    inferInstanceAs (IsIso (𝟙 (Scheme.Spec.obj (_root_.Opposite.op (CommRingCat.of R)))))
  apply IsPullback.of_vert_isIso
  exact ⟨(Category.comp_id _).trans (projectiveLineUnitScaleHom_over R r).symm⟩

theorem affineLineUnitScaleInclusion_isPullback (r : Rˣ) :
    IsPullback (Spec.map (CommRingCat.ofHom (affineLineUnitPolynomialScale R r)))
      (affineLineProjectiveInclusion R) (affineLineProjectiveInclusion R)
      (projectiveLineUnitScaleHom R r) :=
  IsPullback.of_horiz_isIso ⟨affineLineProjectiveInclusion_unitScale R r⟩

variable (L : Type) [CommRing L] [TopologicalSpace L] [IsTopologicalRing L]

/-- Exact coordinate-change comparison, with identity pullback on the base
retained as the inverse-image functor. -/
def affineLineUnitScalingCohomologyIso (r : Rˣ) (i : ℕ) :
    relativeCompactificationCohomologyFunctor L
        (Spec.map (CommRingCat.ofHom (Polynomial.C : R →+* R[X])))
        (affineLineCompactification R) i ⋙
      largeCoefficientPullback L (𝟙 (Spec (.of R))) ≅
    largeCoefficientPullback L
        (Spec.map (CommRingCat.ofHom (affineLineUnitPolynomialScale R r))) ⋙
      relativeCompactificationCohomologyFunctor L
        (Spec.map (CommRingCat.ofHom (Polynomial.C : R →+* R[X])))
        (affineLineCompactification R) i :=
  relativeCompactificationOpenBaseChangeIso L _ _
    (affineLineCompactification R) (affineLineCompactification R)
    (𝟙 (Spec (.of R)))
    (Spec.map (CommRingCat.ofHom (affineLineUnitPolynomialScale R r)))
    (projectiveLineUnitScaleHom R r)
    (projectiveLineUnitScaleStructure_isPullback R r)
    (affineLineUnitScaleInclusion_isPullback R r) i

end Ladic
