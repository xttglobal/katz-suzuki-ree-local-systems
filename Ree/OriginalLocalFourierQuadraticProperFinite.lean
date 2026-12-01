/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.OriginalLocalFourierQuadraticAffineFinite
public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-! The original Fourier quadratic compactification W=x²/s is finite over
the original proper reciprocal-chart base. Both finite affine chart maps
and the proper constant-field structure prove this. -/

@[expose] public noncomputable section
namespace Ree.InfinityChart
open Polynomial Ladic CategoryTheory AlgebraicGeometry
variable {K : Type} [Field K] [CharP K 3]
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem originalFourierQuadraticInfinityMap_inverseAffine (s : Kˣ) :
    originalFourierQuadraticInfinityMap s = originalFourierQuadraticAffineMap s⁻¹ := by
  change Spec.map (CommRingCat.ofHom (originalFourierQuadraticInfinityRingHom s)) =
    Spec.map (CommRingCat.ofHom (originalFourierQuadraticAffineRingHom s⁻¹))
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext
  · intro a
    change Polynomial.eval₂ (C : K →+* K[X]) (C (s : K) * X ^ 2) (C a) =
      Polynomial.eval₂ (C : K →+* K[X]) (C (↑s⁻¹⁻¹ : K) * X ^ 2) (C a)
    rw [Polynomial.eval₂_C, Polynomial.eval₂_C]
  · simp only [originalFourierQuadraticInfinityRingHom, originalFourierQuadraticAffineRingHom,
      Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, inv_inv]

instance originalFourierQuadraticInfinityMap_finite (s : Kˣ) :
    IsFinite (originalFourierQuadraticInfinityMap s) := by
  rw [originalFourierQuadraticInfinityMap_inverseAffine]
  exact originalFourierQuadraticAffineMap_finite s⁻¹

instance originalFourierQuadraticCompactification_locallyQuasiFinite (s : Kˣ) :
    LocallyQuasiFinite (originalFourierQuadraticCompactification s) := by
  letI := originalFourierQuadraticAffineMap_finite s
  apply property_of_binary_source (@LocallyQuasiFinite)
    RationalBase.affine RationalBase.infinity RationalBase.covered
  · rw [originalFourierQuadraticCompactification_affine]
    infer_instance
  · rw [originalFourierQuadraticCompactification_infinity]
    infer_instance

instance originalFourierQuadraticCompactification_proper (s : Kˣ) :
    IsProper (originalFourierQuadraticCompactification s) := by
  letI : IsProper (originalFourierQuadraticCompactification s ≫ RationalBase.structureMap) := by
    rw [originalFourierQuadraticCompactification_constants]
    infer_instance
  exact IsProper.of_comp (originalFourierQuadraticCompactification s) RationalBase.structureMap

instance originalFourierQuadraticCompactification_finite (s : Kˣ) :
    IsFinite (originalFourierQuadraticCompactification s) :=
  IsFinite.of_isProper_of_locallyQuasiFinite _

end Ree.InfinityChart
