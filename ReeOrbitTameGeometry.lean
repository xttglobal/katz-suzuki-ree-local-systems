/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeTamePowerFilling

/-! Invoke the finite tame power filling theorem on the real Ree torsor
and the orbit-normalized affine line. -/

noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry Ladic Katz Polynomial
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 130000

private abbrev k (n : ℕ) := LaurentTower.Constants n

theorem reeOrbitAffine_zero (n : ℕ) :
    affineBaseToGlued n (affineParameterZero (k n)) = baseFinitePoint n 0 := by
  apply congrArg (affineBaseToGlued n)
  apply PrimeSpectrum.ext
  change Ideal.comap (Polynomial.evalRingHom (0 : k n)) (IsLocalRing.maximalIdeal (k n)) =
    polynomialPointIdeal 0
  rw [IsLocalRing.maximalIdeal_eq_bot]
  exact Polynomial.ker_evalRingHom (0 : k n)

theorem reeStandardGm_factor (n : ℕ) :
    baseStandardGmImmersion n = multiplicativeLineInclusion (k n) ≫ affineBaseToGlued n := by
  unfold baseStandardGmImmersion baseOverlapImmersion
  rw [← Category.assoc]
  apply congrArg (· ≫ affineBaseToGlued n)
  let e := baseOverlapLaurentEquiv n
  change Spec.map (CommRingCat.ofHom e.toRingHom) ≫
    Spec.map (CommRingCat.ofHom (algebraMap (PolynomialBase n) (overlapBase n))) = _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact RingHom.ext e.commutes

end Ree.RationalEquationField
