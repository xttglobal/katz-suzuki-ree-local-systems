/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.NativeBinaryTorsorCoefficientGluing
import Ladic.NativeContinuousTorsorDirectImage
import Ladic.NativeIdealFrameTransitionCoefficient
import Ladic.NativeGeometricLineFrameTransition
import Ladic.NativeZariskiUnitCohomologyPullback
import Ladic.CartierNativeGeometricLine

/- Ideal frames with coefficients 1 and the structural pullback of a base
chart equation identify the original base frame torsor transition. The
equality is derived from the inclusion coefficients and the scheme
restriction maps, before specializing to a ramified proper curve. -/
noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {X Y : Scheme.{0}} (f : X ⟶ Y) (D : EffectiveCartierDivisorData X)
  (L : NativeGeometricLine Y) (A B : Y.Opens)
  (hcover : A ⊔ B = ⊤)
  (pA : (moduleLineFrameSheaf Y.sheaf L.val).obj.obj (op A))
  (pB : (moduleLineFrameSheaf Y.sheaf L.val).obj.obj (op B))
  (eA : (idealSheafModule D.idealSheaf).over (f ⁻¹ᵁ A) ≅
    SheafOfModules.unit (X.ringCatSheaf.over (f ⁻¹ᵁ A)))
  (eB : (idealSheafModule D.idealSheaf).over (f ⁻¹ᵁ B) ≅
    SheafOfModules.unit (X.ringCatSheaf.over (f ⁻¹ᵁ B)))
  (r : Γ(Y, B))
  (hA : nativeOverUnitEndomorphismCoefficient (f ⁻¹ᵁ A)
    (eA.inv ≫ (idealSheafModuleι D.idealSheaf).over (f ⁻¹ᵁ A)) = 1)
  (hB : nativeOverUnitEndomorphismCoefficient (f ⁻¹ᵁ B)
    (eB.inv ≫ (idealSheafModuleι D.idealSheaf).over (f ⁻¹ᵁ B)) = (f.app B) r)
  (hbase : nativeGeometricLineFrameTransition Y L A B pA pB *
    Y.presheaf.map (homOfLE (inf_le_right : A ⊓ B ≤ B)).op r = 1)
  (hloc : ∀ U : Y.Opens, sheafSectionsSieve
    ((TopCat.Sheaf.pushforward (Type) f.base).obj
      (nativeGeometricLineFrameTorsor X (effectiveCartierNativeLine D)).carrier) U ∈
        Opens.grothendieckTopology Y U)

def nativeCartierBinaryBaseCoefficientHom :
    AbelianSheafTorsor.CoefficientHom (nativeZariskiUnitBaseChange f)
      (nativeGeometricLineFrameTorsor Y L)
      (nativeContinuousTorsorDirectImage f.base (ringUnitsSheaf X.sheaf)
        (nativeGeometricLineFrameTorsor X (effectiveCartierNativeLine D)) hloc) := by
  let M := effectiveCartierNativeLine D
  let P := nativeGeometricLineFrameTorsor Y L
  let Q := nativeContinuousTorsorDirectImage f.base (ringUnitsSheaf X.sheaf)
    (nativeGeometricLineFrameTorsor X M) hloc
  let qA := moduleFrameOfTrivialization X.sheaf M.val (f ⁻¹ᵁ A) eA.symm
  let qB := moduleFrameOfTrivialization X.sheaf M.val (f ⁻¹ᵁ B) eB.symm
  apply nativeBinaryTorsorCoefficientHom (nativeZariskiUnitBaseChange f) P Q
    A B hcover pA pB qA qB
  apply Additive.ext
  apply Units.ext
  let s := nativeGeometricLineFrameTransition Y L A B pA pB
  let t := nativeOverUnitEndomorphismCoefficient (f ⁻¹ᵁ (A ⊓ B))
    ((localLineRefinementIso M.val (homOfLE (f.preimage_mono inf_le_left)) eA).inv ≫
      (localLineRefinementIso M.val (homOfLE (f.preimage_mono inf_le_right)) eB).hom)
  let b := (f.app (A ⊓ B))
    (Y.presheaf.map (homOfLE (inf_le_right : A ⊓ B ≤ B)).op r)
  have hn : X.presheaf.map (homOfLE (f.preimage_mono
      (inf_le_right : A ⊓ B ≤ B))).op ((f.app B) r) = b := by
    exact (ConcreteCategory.congr_hom
      (f.naturality (homOfLE (inf_le_right : A ⊓ B ≤ B)).op) r).symm
  have ht : t * b = 1 := by
    have h := nativeIdealFrameTransition_coefficient D.idealSheaf
      (homOfLE (f.preimage_mono (inf_le_left : A ⊓ B ≤ A)))
      (homOfLE (f.preimage_mono (inf_le_right : A ⊓ B ≤ B))) eA eB
      1 ((f.app B) r) hA hB
    dsimp only [t, M, effectiveCartierNativeLine]
    simpa only [map_one, hn] using h
  have hs : (f.app (A ⊓ B)) s * b = 1 := by
    exact (map_mul (f.app (A ⊓ B)).hom s _).symm.trans
      ((congrArg (f.app (A ⊓ B)).hom hbase).trans (map_one (f.app (A ⊓ B)).hom))
  have he : (f.app (A ⊓ B)) s = t := by
    calc
      _ = ((f.app (A ⊓ B)) s * b) * t := by
        rw [mul_assoc, mul_comm b t, ht, mul_one]
      _ = t := by rw [hs, one_mul]
  change (f.app (A ⊓ B)) s =
    nativeGeometricLineFrameTransition X M (f ⁻¹ᵁ A) (f ⁻¹ᵁ B) qA qB
  exact he.trans (nativeGeometricLineFrameTransition_coordinate X M
    (f ⁻¹ᵁ A) (f ⁻¹ᵁ B) eA eB).symm

end Ladic
