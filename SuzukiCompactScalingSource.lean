/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiGrossMonodromyKummerFourier
import Ladic.AffineLineUnitScalingCohomology
import Ladic.CoefficientPullbackIdentity

/-! A change of integration coordinate extends to an automorphism of the
projective line over the parameter ring. Its open base-change isomorphism
identifies the two relative compact cohomology sheaves. -/
noncomputable section
namespace Suzuki.GrossMonodromy
open AlgebraicGeometry CategoryTheory Ladic Polynomial
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 450000

private theorem integration_scale_ring {R : Type} [CommRing R] [Nontrivial R]
    (a : Rˣ) : (scaleIntegration a).toRingHom = affineLineUnitPolynomialScale R a := by
  apply Polynomial.ringHom_ext
  · intro x
    simp [scaleIntegration, affineLineUnitPolynomialScale]
  · simp [scaleIntegration, affineLineUnitPolynomialScale]

theorem wittCompactScaleInvariance (ℓ : ℕ) [Fact ℓ.Prime] : WittCompactScaleInvariance ℓ := by
  intro k _ _ a f g e
  let R := LaurentPolynomial k
  letI : CharP (LaurentPolynomial k) 2 := wittLaurentCharacteristicTwo k
  let E := fourthCoefficientField ℓ
  let F := relativeCompactificationCohomologyFunctor E
    (Spec.map (CommRingCat.ofHom (Polynomial.C : R →+* R[X]))) (affineLineCompactification R) 1
  let M := liftCoefficientModule (wittLadicSheaf ℓ f)
  rw [integration_scale_ring] at e
  refine ⟨((largeCoefficientPullbackIdentityIso (Spec (.of R)) E).app (F.obj M)).symm ≪≫
    (affineLineUnitScalingCohomologyIso R E a 1).app M ≪≫ F.mapIso e⟩

end Suzuki.GrossMonodromy
