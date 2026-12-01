/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.ActualSpecPrincipalNormDiagram
import Ladic.ActualFiniteFreeAffineUnitSheafNorm
import Ladic.NativeSchemeOpenChartUnitNormPresheaf
import Ladic.ActualSpecAppLEComap

/-! A proved original raw determinant diagram gives a full unit sheaf
norm diagram under Spec chart maps. Agreement on all real principal
sections was proved by localization; the basis yields the full sheaf
equality. -/
noncomputable section
namespace Ladic
open AlgebraicGeometry CategoryTheory Opposite
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
universe u
variable {R S T U : Type u} [CommRing R] [CommRing S] [CommRing T] [CommRing U]
variable [Algebra R S] [Algebra T U]
variable [Module.Free R S] [Module.Finite R S] [Module.Free T U] [Module.Finite T U]
variable (a : R →+* T) (b : S →+* U)
  (hc : b.comp (algebraMap R S) = (algebraMap T U).comp a)

theorem actualSpecNormProjectionSquare
    (hc : b.comp (algebraMap R S) = (algebraMap T U).comp a) :
    Spec.map (CommRingCat.ofHom b) ≫ actualFiniteFreeAffineProjection R S =
      actualFiniteFreeAffineProjection T U ≫ Spec.map (CommRingCat.ofHom a) := by
  unfold actualFiniteFreeAffineProjection
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  exact hc

theorem actualSpecAffineUnitSheafNormDiagram
    (hN : ∀ z : S, Algebra.norm T (b z) = a (Algebra.norm R z)) :
    actualFiniteFreeAffineUnitSheafNorm R S ≫
        nativeSchemeOpenChartUnitCoefficient (Spec.map (CommRingCat.ofHom a)) =
      nativeSchemeOpenChartUnitNormForward (Spec.map (CommRingCat.ofHom a))
        (actualFiniteFreeAffineProjection R S) (actualFiniteFreeAffineProjection T U)
        (Spec.map (CommRingCat.ofHom b)) (actualSpecNormProjectionSquare a b hc)
        (actualFiniteFreeAffineUnitSheafNorm T U) := by
  apply Sheaf.hom_ext
  apply TopCat.Sheaf.hom_ext
    (actualFiniteFreeAffineUnitPushforward R S).obj
    (nativeSchemeUnitPushforward (Spec.map (CommRingCat.ofHom a)))
    PrimeSpectrum.isBasis_basic_opens
  intro r
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro z
  change (nativeSchemeOpenChartUnitCoefficient (Spec.map (CommRingCat.ofHom a))).hom.app
      (op (PrimeSpectrum.basicOpen r))
      ((actualFiniteFreeAffineUnitSheafNorm R S).hom.app (op (PrimeSpectrum.basicOpen r)) z) =
    (actualFiniteFreeAffineUnitSheafNorm T U).hom.app (op (PrimeSpectrum.basicOpen (a r)))
      ((nativeSchemeCommutingSquareUnitPushforward
        (actualFiniteFreeAffineProjection R S) (actualFiniteFreeAffineProjection T U)
        (Spec.map (CommRingCat.ofHom b)) (Spec.map (CommRingCat.ofHom a))
        (actualSpecNormProjectionSquare a b hc)).hom.app (op (PrimeSpectrum.basicOpen r)) z)
  rw [actualFiniteFreeAffineUnitSheafNorm_basicOpen,
    actualFiniteFreeAffineUnitSheafNorm_basicOpen]
  change Additive.ofMul (Units.map
      (actualSpecPrincipalComap a r (a r) rfl).toMonoidHom
      (actualFiniteFreeSpecBasicUnitNorm R S r z.toMul)) =
    Additive.ofMul (actualFiniteFreeSpecBasicUnitNorm T U (a r)
      (Units.map ((Spec.map (CommRingCat.ofHom b)).appLE
        (PrimeSpectrum.basicOpen (algebraMap R S r))
        (PrimeSpectrum.basicOpen (algebraMap T U (a r))) _).hom.toMonoidHom z.toMul))
  rw [actualSpecMap_appLE_eq_comap]
  exact congrArg Additive.ofMul (actualSpecPrincipalUnitNormDiagram a b hc r hN z.toMul).symm

end Ladic
