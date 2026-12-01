/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.NativeBinaryOpenGeometricLineGluing
import Ladic.NativeBinaryOpenModuleMatchingForward
import Ladic.NativeBinaryOpenMatchingUnitFrameProjections
import Ladic.NativeOpenUnitMatchingCoefficient
import Ladic.NativeOpenUnitScalarClutchingCoordinate
import Ladic.NativeGeometricLineFrameTransition

/-! The original matching object glued by multiplication by an open unit
has exactly that unit as the original frame transition. The identity is
derived from its pullback equation and restriction-adjunction
coefficients. -/
noncomputable section
namespace Ladic
open CategoryTheory Limits AlgebraicGeometry Opposite
variable {X : Scheme.{0}} (U V : X.Opens) (a : (Γ(X, U ⊓ V))ˣ)

 def nativeBinaryOpenUnitClutchingIso :=
  Scheme.Modules.restrictUnitIso (X.homOfLE (inf_le_left : U ⊓ V ≤ U)) ≪≫
    nativeOpenUnitScalarAutomorphism (U ⊓ V) a ≪≫
    (Scheme.Modules.restrictUnitIso (X.homOfLE (inf_le_right : U ⊓ V ≤ V))).symm

 def nativeBinaryOpenUnitClutchingLine (cover : U ⊔ V = ⊤) : NativeGeometricLine X :=
  nativeBinaryOpenGeometricLineGluing U V (nativeGeometricLineUnit U.toScheme)
    (nativeGeometricLineUnit V.toScheme) (nativeBinaryOpenUnitClutchingIso U V a) cover

 def nativeBinaryOpenUnitClutchingLeftFrame (cover : U ⊔ V = ⊤) :=
  moduleFrameOfTrivialization X.sheaf (nativeBinaryOpenUnitClutchingLine U V a cover).val U
    (schemeModuleOverUnitIso _ U (nativeBinaryOpenGeometricLineGluing_left U V
      (nativeGeometricLineUnit U.toScheme) (nativeGeometricLineUnit V.toScheme)
      (nativeBinaryOpenUnitClutchingIso U V a) cover)).symm

 def nativeBinaryOpenUnitClutchingRightFrame (cover : U ⊔ V = ⊤) :=
  moduleFrameOfTrivialization X.sheaf (nativeBinaryOpenUnitClutchingLine U V a cover).val V
    (schemeModuleOverUnitIso _ V (nativeBinaryOpenGeometricLineGluing_right U V
      (nativeGeometricLineUnit U.toScheme) (nativeGeometricLineUnit V.toScheme)
      (nativeBinaryOpenUnitClutchingIso U V a) cover)).symm

 theorem nativeOpenSelfStructuralMap_injective (W : X.Opens) :
    Function.Injective (W.ι.app W) := by
  letI : IsIso (W.ι.app W) := W.ι.isIso_app W (by
    rw [Scheme.Opens.opensRange_ι])
  exact (asIso (W.ι.app W)).commRingCatIsoToRingEquiv.injective

 theorem nativeBinaryOpenUnitClutchingCoordinate (cover : U ⊔ V = ⊤) :
    let L := nativeBinaryOpenUnitClutchingLine U V a cover
    let eU := schemeModuleOverUnitIso L.val U
      (nativeBinaryOpenModuleMatchingLeftIso U V
        (SheafOfModules.unit U.toScheme.ringCatSheaf)
        (SheafOfModules.unit V.toScheme.ringCatSheaf) (nativeBinaryOpenUnitClutchingIso U V a))
    let eV := schemeModuleOverUnitIso L.val V
      (nativeBinaryOpenModuleMatchingRightIso U V
        (SheafOfModules.unit U.toScheme.ringCatSheaf)
        (SheafOfModules.unit V.toScheme.ringCatSheaf) (nativeBinaryOpenUnitClutchingIso U V a))
    eV.hom.val.app (op (Over.mk (homOfLE (inf_le_right : U ⊓ V ≤ V))))
      (eU.inv.val.app (op (Over.mk (homOfLE (inf_le_left : U ⊓ V ≤ U))))
        (1 : Γ(X, U ⊓ V))) = a.val := by
  let W := U ⊓ V
  let MU := SheafOfModules.unit U.toScheme.ringCatSheaf
  let MV := SheafOfModules.unit V.toScheme.ringCatSheaf
  let τU := Scheme.Modules.restrictUnitIso (X.homOfLE (inf_le_left : W ≤ U))
  let τV := Scheme.Modules.restrictUnitIso (X.homOfLE (inf_le_right : W ≤ V))
  let A := nativeOpenUnitScalarAutomorphism W a
  let e := nativeBinaryOpenUnitClutchingIso U V a
  let L := nativeBinaryOpenUnitClutchingLine U V a cover
  let P := Scheme.Modules.pushforward W.ι
  let bU := nativeOpenModuleRestrictionMap U W inf_le_left MU
  let bV := nativeOpenModuleRestrictionMap V W inf_le_right MV
  let f := pullback.fst bU (bV ≫ P.map e.inv)
  let g := pullback.snd bU (bV ≫ P.map e.inv)
  let eU := schemeModuleOverUnitIso L.val U
    (nativeBinaryOpenModuleMatchingLeftIso U V MU MV e)
  let eV := schemeModuleOverUnitIso L.val V
    (nativeBinaryOpenModuleMatchingRightIso U V MU MV e)
  let i : W ⟶ U := homOfLE inf_le_left
  let j : W ⟶ V := homOfLE inf_le_right
  let q : Γ(L.val, W) := eU.inv.val.app (op (Over.mk i)) (1 : Γ(X, W))
  let r : Γ(X, W) := eV.hom.val.app (op (Over.mk j)) q
  have hU : f.app W q = U.ι.app W (1 : Γ(X, W)) := by
    have hc := nativeBinaryOpenMatchingUnitFrame_leftProjection U V e (Over.mk i) q
    have hq : eU.hom.val.app (op (Over.mk i)) q = (1 : Γ(X, W)) := by
      exact congrArg
        (fun t => (t.val.app (op (Over.mk i))).hom (1 : Γ(X, W))) eU.inv_hom_id
    exact hc.symm.trans (congrArg (U.ι.app W) hq)
  have hV : g.app W q = V.ι.app W r :=
    (nativeBinaryOpenMatchingUnitFrame_rightProjection U V e (Over.mk j) q).symm
  have hmatch : (f ≫ bU) ≫ P.map e.hom = g ≫ bV :=
    nativeBinaryOpenModuleMatching_forward_condition U V MU MV e
  have hr : r = a.val := nativeOpenUnitMatchingCoefficient U V a L.val f g hmatch q r hU hV
  exact hr

 theorem nativeBinaryOpenUnitClutchingFrameTransition (cover : U ⊔ V = ⊤) :
    nativeGeometricLineFrameTransition X (nativeBinaryOpenUnitClutchingLine U V a cover) U V
      (nativeBinaryOpenUnitClutchingLeftFrame U V a cover)
      (nativeBinaryOpenUnitClutchingRightFrame U V a cover) = a.val := by
  let L := nativeBinaryOpenUnitClutchingLine U V a cover
  let eU := schemeModuleOverUnitIso L.val U
    (nativeBinaryOpenModuleMatchingLeftIso U V
      (SheafOfModules.unit U.toScheme.ringCatSheaf)
      (SheafOfModules.unit V.toScheme.ringCatSheaf) (nativeBinaryOpenUnitClutchingIso U V a))
  let eV := schemeModuleOverUnitIso L.val V
    (nativeBinaryOpenModuleMatchingRightIso U V
      (SheafOfModules.unit U.toScheme.ringCatSheaf)
      (SheafOfModules.unit V.toScheme.ringCatSheaf) (nativeBinaryOpenUnitClutchingIso U V a))
  exact (nativeGeometricLineFrameTransition_coordinate X L U V eU eV).trans
    ((nativeOverRefinedFrameCoefficient L.val
      (homOfLE (inf_le_left : U ⊓ V ≤ U)) (homOfLE (inf_le_right : U ⊓ V ≤ V))
      eU eV).trans (nativeBinaryOpenUnitClutchingCoordinate U V a cover))

end Ladic
