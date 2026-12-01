/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.AffineAlgebraComparison
import Mathlib.AlgebraicGeometry.Geometrically.Integral
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-! Geometric integrality transfers along an algebra isomorphism over
the constant ring, using the compatibility of the induced scheme map
with that base.
-/

namespace Suzuki

open CategoryTheory AlgebraicGeometry

universe u

variable {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
  [Algebra A B] [Algebra A C]

theorem affine_geometricallyIntegral_of_equiv (e : B ≃ₐ[A] C)
    [GeometricallyIntegral (Spec.map (CommRingCat.ofHom (algebraMap A C)))] :
    GeometricallyIntegral (Spec.map (CommRingCat.ofHom (algebraMap A B))) := by
  rw [← affineAlgebraIso_over e]
  exact (MorphismProperty.cancel_left_of_respectsIso @GeometricallyIntegral
    (affineAlgebraIso e).hom (Spec.map (CommRingCat.ofHom (algebraMap A C)))).mpr inferInstance

theorem affine_smooth_of_equiv (e : B ≃ₐ[A] C)
    [AlgebraicGeometry.Smooth (Spec.map (CommRingCat.ofHom (algebraMap A C)))] :
    AlgebraicGeometry.Smooth (Spec.map (CommRingCat.ofHom (algebraMap A B))) := by
  rw [← affineAlgebraIso_over e]
  exact (MorphismProperty.cancel_left_of_respectsIso @AlgebraicGeometry.Smooth
    (affineAlgebraIso e).hom (Spec.map (CommRingCat.ofHom (algebraMap A C)))).mpr inferInstance

end Suzuki
