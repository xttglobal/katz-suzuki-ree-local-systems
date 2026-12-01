/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.NativeAffineOverFrameSpecIso
import Ladic.NativeOverFrameCartierPowerZeroIdeal
import Ladic.NativeBinaryAffineSectionInverseLine
import Ladic.NativeCartierPowerPicard

/-! The original section with coefficients one and unit*g^m identifies
its line with the inverse m-th Cartier power. Every stalk-ideal
comparison is discharged from those same coefficients. -/
noncomputable section
universe u
namespace Ladic
open CategoryTheory AlgebraicGeometry TopologicalSpace
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem nativeOverFrames_cartierPower_class {X : Scheme.{u}}
    (D : EffectiveCartierDivisorData X) (L : NativeGeometricLine X)
    (A B : X.affineOpens) (cover : A.1 ⊔ B.1 = ⊤)
    (hA : ∀ x : A.1, idealSheafStalk D.idealSheaf x.1 = ⊤)
    (eA : L.val.over A.1 ≅ SheafOfModules.unit (X.ringCatSheaf.over A.1))
    (eB : L.val.over B.1 ≅ SheafOfModules.unit (X.ringCatSheaf.over B.1))
    (s : Γ(L.val, ⊤)) [Mono (nativeGlobalSectionUnitMap L.val s)]
    (v g : Γ(X, B.1)) (hv : IsUnit v) (m : ℕ)
    (hI : D.idealSheaf.ideal B = Ideal.span {g})
    (cA : nativeOverUnitEndomorphismCoefficient A.1
      ((nativeGlobalSectionUnitMap L.val s).over A.1 ≫ eA.hom) = 1)
    (cB : nativeOverUnitEndomorphismCoefficient B.1
      ((nativeGlobalSectionUnitMap L.val s).over B.1 ≫ eB.hom) = v * g ^ m) :
    nativeGeometricPicardMk X L = -(m • nativeGeometricPicardMk X (effectiveCartierNativeLine D)) := by
  have hZ := nativeOverFrames_globalSection_zeroIdeal_power L.val D.idealSheaf
    A.1 B cover hA eA eB s v g hv m hI cA cB
  let P := nativeEffectiveCartierPower D m
  let e := nativeBinaryAffineSectionInverseLineIso P L s A.2.fromSpec B.2.fromSpec
    (nativeAffineOverFrameSpecIso L.val A eA) (nativeAffineOverFrameSpecIso L.val B eB)
    (by
      intro x
      have hx : x ∈ A.1 ⊔ B.1 := cover.symm ▸ (show x ∈ (⊤ : X.Opens) from trivial)
      simpa only [Scheme.Hom.image_top_eq_opensRange,
        IsAffineOpen.opensRange_fromSpec, Opens.mem_sup] using hx)
    (by intro x; exact (hZ x).symm)
  have hL := (nativeGeometricPicardMk_eq_iff X L (effectiveCartierInverseLine P)).mpr ⟨e⟩
  exact hL.trans (nativeEffectiveCartierInversePower_picard D m)

end Ladic
