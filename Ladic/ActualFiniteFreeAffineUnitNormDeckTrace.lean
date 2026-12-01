/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.ActualFiniteFreeAffineUnitNormBaseDegree
import Ladic.ActualSpecPrincipalGeometricDeck
import Ladic.NativeSchemeOverProjectionUnitEnd

/-! Whole affine determinant-unit norm followed by geometric pullback is
the sum of the three geometric deck maps. All principal structural
sections are proved from localization and Spec scheme appLE, then the
basis yields the whole sheaf equality. The raw-chart norm identities
come from the charts. -/
noncomputable section
namespace Ladic
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
universe u
variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]

theorem actualFiniteFreeAffineDeckOver (σ : S →ₐ[R] S) :
    Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ actualFiniteFreeAffineProjection R S =
      actualFiniteFreeAffineProjection R S := by
  unfold actualFiniteFreeAffineProjection
  rw [← Spec.map_comp]
  exact congrArg (fun f : R →+* S => Spec.map (CommRingCat.ofHom f)) σ.comp_algebraMap

def actualFiniteFreeAffineDeckUnitEnd (σ : S →ₐ[R] S) :
    actualFiniteFreeAffineUnitPushforward R S ⟶ actualFiniteFreeAffineUnitPushforward R S :=
  nativeSchemeOverProjectionUnitEnd (actualFiniteFreeAffineProjection R S)
    (Spec.map (CommRingCat.ofHom σ.toRingHom)) (actualFiniteFreeAffineDeckOver R S σ)

theorem actualFiniteFreeAffineDeckUnitEnd_basicOpen (σ : S →ₐ[R] S) (r : R)
    (z : (actualFiniteFreeSpecSourceSections R S r)ˣ) :
    (actualFiniteFreeAffineDeckUnitEnd R S σ).hom.app (op (PrimeSpectrum.basicOpen r))
        (Additive.ofMul z) =
      Additive.ofMul (Units.map (actualFiniteFreeSpecBasicDeck R S r σ).toMonoidHom z) := by
  change Additive.ofMul (Units.map
      ((Spec.map (CommRingCat.ofHom σ.toRingHom)).appLE
        (PrimeSpectrum.basicOpen (algebraMap R S r))
        (PrimeSpectrum.basicOpen (algebraMap R S r)) _).hom.toMonoidHom z) = _
  have h := actualSpecPrincipalGeometricDeck R S r σ
    (show PrimeSpectrum.basicOpen (algebraMap R S r) ≤
        (Spec.map (CommRingCat.ofHom σ.toRingHom)) ⁻¹ᵁ
          PrimeSpectrum.basicOpen (algebraMap R S r) from by
      change PrimeSpectrum.basicOpen (algebraMap R S r) ≤
        PrimeSpectrum.basicOpen (σ (algebraMap R S r))
      simpa only [σ.commutes] using
        (le_rfl : PrimeSpectrum.basicOpen (algebraMap R S r) ≤
          PrimeSpectrum.basicOpen (algebraMap R S r)))
  exact congrArg (fun f : CommRingCat.of (actualFiniteFreeSpecSourceSections R S r) ⟶
      CommRingCat.of (actualFiniteFreeSpecSourceSections R S r) =>
    Additive.ofMul (Units.map f.hom.toMonoidHom z)) h

variable [Module.Free R S] [Module.Finite R S]

theorem actualFiniteFreeAffineUnitNorm_deckTrace (σ τ : S →ₐ[R] S)
    (hN : ∀ x : S, algebraMap R S (Algebra.norm R x)=x*σ x*τ x) :
    actualFiniteFreeAffineUnitSheafNorm R S ≫ actualFiniteFreeAffineUnitBaseChange R S =
      𝟙 (actualFiniteFreeAffineUnitPushforward R S) +
        actualFiniteFreeAffineDeckUnitEnd R S σ + actualFiniteFreeAffineDeckUnitEnd R S τ := by
  apply Sheaf.hom_ext
  apply TopCat.Sheaf.hom_ext (actualFiniteFreeAffineUnitPushforward R S).obj
    (actualFiniteFreeAffineUnitPushforward R S) PrimeSpectrum.isBasis_basic_opens
  intro r
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro z
  change (actualFiniteFreeAffineUnitBaseChange R S).hom.app (op (PrimeSpectrum.basicOpen r))
      ((actualFiniteFreeAffineUnitSheafNorm R S).hom.app (op (PrimeSpectrum.basicOpen r)) z) =
    z + (actualFiniteFreeAffineDeckUnitEnd R S σ).hom.app (op (PrimeSpectrum.basicOpen r)) z +
      (actualFiniteFreeAffineDeckUnitEnd R S τ).hom.app (op (PrimeSpectrum.basicOpen r)) z
  rw [actualFiniteFreeAffineUnitSheafNorm_basicOpen]
  let w : Additive ((actualFiniteFreeSpecSourceSections R S r)ˣ) := z
  let dσ : Additive ((actualFiniteFreeSpecSourceSections R S r)ˣ) :=
    (actualFiniteFreeAffineDeckUnitEnd R S σ).hom.app (op (PrimeSpectrum.basicOpen r)) z
  let dτ : Additive ((actualFiniteFreeSpecSourceSections R S r)ˣ) :=
    (actualFiniteFreeAffineDeckUnitEnd R S τ).hom.app (op (PrimeSpectrum.basicOpen r)) z
  have hσ : dσ =
      Additive.ofMul (Units.map (actualFiniteFreeSpecBasicDeck R S r σ).toMonoidHom w.toMul) :=
    actualFiniteFreeAffineDeckUnitEnd_basicOpen R S σ r w.toMul
  have hτ : dτ =
      Additive.ofMul (Units.map (actualFiniteFreeSpecBasicDeck R S r τ).toMonoidHom w.toMul) :=
    actualFiniteFreeAffineDeckUnitEnd_basicOpen R S τ r w.toMul
  change Additive.ofMul (Units.map (actualFiniteFreeSpecBasicCoefficientMap R S r).toMonoidHom
      (actualFiniteFreeSpecBasicUnitNorm R S r w.toMul)) = w + dσ + dτ
  calc
    _ = w + Additive.ofMul (Units.map (actualFiniteFreeSpecBasicDeck R S r σ).toMonoidHom w.toMul) +
        Additive.ofMul (Units.map (actualFiniteFreeSpecBasicDeck R S r τ).toMonoidHom w.toMul) := by
      change Additive.ofMul (Units.map (actualFiniteFreeSpecBasicCoefficientMap R S r).toMonoidHom
          (actualFiniteFreeSpecBasicUnitNorm R S r w.toMul)) =
        Additive.ofMul (w.toMul * Units.map (actualFiniteFreeSpecBasicDeck R S r σ).toMonoidHom w.toMul *
          Units.map (actualFiniteFreeSpecBasicDeck R S r τ).toMonoidHom w.toMul)
      apply congrArg Additive.ofMul
      apply Units.ext
      exact actualFiniteFreeSpecBasicNorm_deckProduct R S r σ τ hN w.toMul.val
    _ = _ := congrArg₂ (fun a b => a+b)
      (congrArg₂ (fun a b => a+b) (rfl : w=w) hσ.symm) hτ.symm

end Ladic
