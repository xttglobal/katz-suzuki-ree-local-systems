/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.NativeOverUnitEndomorphismCoordinate
import Ladic.NativeIdealComplementInclusionFrame
import Ladic.NativeCartierPullbackFrameComparison
import Ladic.NativePullbackLocalFramedInclusionCoefficient

/-! Reindexing a frame along an equality of its opens retains its
inclusion coefficient. The equality transport is proved before
specializing to any concrete coefficient-basechange scheme. -/
noncomputable section
universe u
namespace Ladic
open CategoryTheory AlgebraicGeometry Opposite
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

def nativeOverFrameOpenTransport {X : Scheme.{u}} {M : X.Modules}
    {U V : X.Opens} (h : U = V)
    (e : M.over V ≅ SheafOfModules.unit (X.ringCatSheaf.over V)) :
    M.over U ≅ SheafOfModules.unit (X.ringCatSheaf.over U) := h.symm ▸ e

theorem nativeOverFrameOpenTransport_coefficient {X Y : Scheme.{u}}
    (f : X ⟶ Y) (U : Y.Opens) {V : X.Opens} (h : f ⁻¹ᵁ U = V)
    {M : X.Modules} (ι : M ⟶ SheafOfModules.unit X.ringCatSheaf)
    (e : M.over V ≅ SheafOfModules.unit (X.ringCatSheaf.over V))
    (r : Γ(Y, U))
    (hr : (f.appLE U V h.ge) r =
      nativeOverUnitEndomorphismCoefficient V (e.inv ≫ ι.over V)) :
    (f.app U) r = nativeOverUnitEndomorphismCoefficient (f ⁻¹ᵁ U)
      ((nativeOverFrameOpenTransport h e).inv ≫ ι.over (f ⁻¹ᵁ U)) := by
  subst V
  exact (congrArg (fun m : Γ(Y, U) ⟶ Γ(X, f ⁻¹ᵁ U) => m r)
    (f.appLE_eq_app)).symm.trans hr

theorem nativeIdealComplementInclusionFrame_coefficient {X : Scheme.{u}}
    (I : X.IdealSheafData) :
    nativeOverUnitEndomorphismCoefficient I.support.compl
      ((nativeIdealComplementInclusionFrame I).inv ≫
        (idealSheafModuleι I).over I.support.compl) = 1 := by
  have hi : (nativeIdealComplementInclusionFrame I).inv ≫
      (idealSheafModuleι I).over I.support.compl = 𝟙 _ :=
    (nativeIdealComplementInclusionFrame I).inv_hom_id
  exact congrArg (nativeOverUnitEndomorphismCoefficient I.support.compl) hi

theorem nativeCartierPullbackChartCoverIso_exists {X Y : Scheme.{u}}
    (f : X ⟶ Y) (D : EffectiveCartierDivisorData Y)
    (E : EffectiveCartierDivisorData X) {A : Type u}
    (U : A → Y.Opens) (V : A → X.Opens)
    (cover : ∀ y : Y, ∃ a, y ∈ U a)
    (hV : ∀ a, f ⁻¹ᵁ U a = V a)
    (eD : ∀ a, (idealSheafModule D.idealSheaf).over (U a) ≅
      SheafOfModules.unit (Y.ringCatSheaf.over (U a)))
    (eE : ∀ a, (idealSheafModule E.idealSheaf).over (V a) ≅
      SheafOfModules.unit (X.ringCatSheaf.over (V a)))
    (hr : ∀ a, (f.appLE (U a) (V a) (hV a).ge)
        (nativeOverUnitEndomorphismCoefficient (U a)
          ((eD a).inv ≫ (idealSheafModuleι D.idealSheaf).over (U a))) =
      nativeOverUnitEndomorphismCoefficient (V a)
        ((eE a).inv ≫ (idealSheafModuleι E.idealSheaf).over (V a))) :
    ∃ e : (Scheme.Modules.pullback f).obj (idealSheafModule D.idealSheaf) ≅
        idealSheafModule E.idealSheaf,
      e.hom ≫ idealSheafModuleι E.idealSheaf = nativeCartierPullbackInclusion f D := by
  apply nativeCartierPullbackFrameIso_exists f D E U cover eD
    (fun a => nativeOverFrameOpenTransport (hV a) (eE a))
  intro a
  exact (nativePullbackLocalFramedInclusionCoefficient f (U a) (eD a)
    (idealSheafModuleι D.idealSheaf)).trans
      (nativeOverFrameOpenTransport_coefficient f (U a) (hV a)
        (idealSheafModuleι E.idealSheaf) (eE a) _ (hr a))

end Ladic
