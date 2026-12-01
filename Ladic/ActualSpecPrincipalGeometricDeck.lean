/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.ActualFiniteFreeSpecBasicDeckNorm
import Ladic.ActualSpecPrincipalNormDiagram
import Ladic.ActualSpecAppLEComap

/-! The canonical deck-localization map is the geometric scheme appLE on
the same affine principal-open source ring. Localization uniqueness and
original Spec structural comap prove the identification. -/
noncomputable section
namespace Ladic
open AlgebraicGeometry CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
universe u
variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] (r : R)

theorem actualFiniteFreeSpecBasicDeck_eq_principalComap (σ : S →ₐ[R] S) :
    actualFiniteFreeSpecBasicDeck R S r σ =
      actualSpecPrincipalComap σ.toRingHom (algebraMap R S r) (algebraMap R S r)
        (σ.commutes r) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (algebraMap R S r))
  apply RingHom.ext
  intro x
  change actualFiniteFreeSpecBasicDeck R S r σ
      (algebraMap S (actualFiniteFreeSpecSourceSections R S r) x) =
    actualSpecPrincipalComap σ.toRingHom (algebraMap R S r) (algebraMap R S r)
      (σ.commutes r) (algebraMap S (actualFiniteFreeSpecSourceSections R S r) x)
  exact (actualFiniteFreeSpecBasicDeck_generator R S r σ x).trans
    (actualSpecPrincipalComap_generator σ.toRingHom (algebraMap R S r)
      (algebraMap R S r) (σ.commutes r) x).symm

theorem actualSpecPrincipalGeometricDeck (σ : S →ₐ[R] S)
    (h : PrimeSpectrum.basicOpen (algebraMap R S r) ≤
      (Spec.map (CommRingCat.ofHom σ.toRingHom)) ⁻¹ᵁ
        PrimeSpectrum.basicOpen (algebraMap R S r)) :
    (Spec.map (CommRingCat.ofHom σ.toRingHom)).appLE
        (PrimeSpectrum.basicOpen (algebraMap R S r))
        (PrimeSpectrum.basicOpen (algebraMap R S r)) h =
      CommRingCat.ofHom (actualFiniteFreeSpecBasicDeck R S r σ) := by
  rw [actualSpecMap_appLE_eq_comap]
  change CommRingCat.ofHom (actualSpecPrincipalComap σ.toRingHom
      (algebraMap R S r) (algebraMap R S r) (σ.commutes r)) = _
  exact congrArg CommRingCat.ofHom
    (actualFiniteFreeSpecBasicDeck_eq_principalComap R S r σ).symm

end Ladic
