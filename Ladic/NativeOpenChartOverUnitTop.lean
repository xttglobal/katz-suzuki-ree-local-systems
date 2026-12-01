/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.OpenChartRankOne
public import Ladic.NativeOverGlobalSectionCoefficient
public import Ladic.NativeSchemeOverFrameTop
public import Ladic.NativeOpenImageFrameGlobal
public import Ladic.NativeOpenImageRingTransport
public import Ladic.NativeRestrictedUnitFrameGlobal
public import Ladic.NativeChartGlobalSectionRestrictionCoherence

/-! The image-open over-frame coefficient of the same global section is
its original affine-chart coefficient. -/
@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory AlgebraicGeometry Opposite
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {A : CommRingCat.{u}} {Y : Scheme.{u}}
  (f : Spec A ⟶ Y) [IsOpenImmersion f] (M : Y.Modules)
  (e : (Scheme.Modules.restrictFunctor f).obj M ≅
    SheafOfModules.unit (Spec A).ringCatSheaf)

theorem nativeOpenChartOverUnitTop_sectionCoefficient (s : Γ(M, ⊤)) :
    nativeOverUnitEndomorphismCoefficient (f ''ᵁ ⊤)
      ((nativeGlobalSectionUnitMap M s).over (f ''ᵁ ⊤) ≫
        (schemeModuleOverUnitIso M (f ''ᵁ ⊤) (openChartImageUnitIso f M e)).hom) =
      (f.appIso ⊤).inv (e.hom.app ⊤
        (M.presheaf.map (homOfLE (le_top : f ''ᵁ ⊤ ≤ ⊤)).op s)) := by
  let V : (Spec A).Opens := ⊤
  let U := f ''ᵁ V
  let k := (f.isoImage V).inv
  let N := M.restrict f
  let E : N.restrict V.ι ≅ SheafOfModules.unit V.toScheme.ringCatSheaf :=
    (Scheme.Modules.restrictFunctor V.ι).mapIso e ≪≫ Scheme.Modules.restrictUnitIso V.ι
  let t : Γ(N, ⊤) := M.presheaf.map (homOfLE (le_top : f ''ᵁ ⊤ ≤ ⊤)).op s
  let u : Γ(N.restrict V.ι, ⊤) :=
    N.presheaf.map (homOfLE (le_top : V.ι ''ᵁ ⊤ ≤ ⊤)).op t
  let L := k ''ᵁ ⊤
  let r : Γ(Spec A, ⊤) := e.hom.app ⊤ t
  rw [nativeOverGlobalSectionCoefficient]
  have h₀ := nativeModuleSectionRestrictionTransport M U.ι_image_top s
  have hStart := nativeSchemeOverFrameTop_apply U M (openChartImageUnitIso f M e)
    (M.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op s)
  have hImage := nativeOpenImageFrame_globalSection f M V E s
  have hL := (nativeRestrictedGlobalSection_restrict V.ι N L t).trans
    (nativeRestrictedGlobalSection_restrict f M (V.ι ''ᵁ L) s)
  have hCoeff := (congrArg (fun z => E.hom.app L z) hL).symm.trans
    (nativeModuleHom_globalRestriction E.hom L u)
  have hE := (nativeRestrictedUnitFrame_globalRestriction V.ι N e t).trans
    (nativeTopOpenRingSection r)
  have hChart := (congrArg (fun z => (k.appIso ⊤).hom z) hCoeff).trans
    ((nativeOpenUnitFrame_globalRestriction k (E.hom.app ⊤ u)).trans
      (congrArg (fun z => k.appTop z) hE))
  exact hStart.trans
    ((congrArg (fun z => U.topIso.hom ((openChartImageUnitIso f M e).hom.app ⊤ z)) h₀).trans
      ((congrArg (fun z => U.topIso.hom z) hImage).trans
        ((congrArg (fun z => U.topIso.hom z) hChart).trans
          (nativeOpenImageRingTransport f V r))))

end Ladic
