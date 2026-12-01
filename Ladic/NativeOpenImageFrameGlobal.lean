/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.NativeOpenImageFrameEvaluation
public import Ladic.NativeModuleRestrictionSectionCoherence

/-! Image-open frame coherence on the restriction of the same global
section, with the inverse image-chart open retained. -/
@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory AlgebraicGeometry Opposite
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem nativeOpenImageFrame_globalSection {X Y : Scheme.{u}}
    (j : Y ⟶ X) [IsOpenImmersion j] (M : X.Modules) (V : Y.Opens)
    (e : (M.restrict j).restrict V.ι ≅ SheafOfModules.unit V.toScheme.ringCatSheaf)
    (s : Γ(M, ⊤)) :
    (schemeOpenImmersionImageUnitIso j M V e).hom.app ⊤
        (M.presheaf.map (homOfLE (le_top : (j ''ᵁ V).ι ''ᵁ ⊤ ≤ ⊤)).op s) =
      ((j.isoImage V).inv.appIso ⊤).hom
        (e.hom.app ((j.isoImage V).inv ''ᵁ ⊤)
          (M.presheaf.map (homOfLE
            (le_top : j ''ᵁ (V.ι ''ᵁ ((j.isoImage V).inv ''ᵁ ⊤)) ≤ ⊤)).op s)) := by
  let k := (j.isoImage V).inv
  let L := k ''ᵁ ⊤
  let a := ((Scheme.Modules.restrictFunctorComp k (V.ι ≫ j)).hom.app M).app ⊤
  let b := ((Scheme.Modules.restrictFunctorComp V.ι j).hom.app M).app L
  have h₁ := nativeRestrictionCongr_globalSection (j.isoImage_inv_ι V).symm M ⊤ s
  have h₂ := nativeRestrictionComp_globalSection k (V.ι ≫ j) M ⊤ s
  have h₃ := nativeRestrictionComp_globalSection V.ι j M L s
  refine (nativeOpenImageFrame_apply j M V e ⊤ _).trans ?_
  have hi := (congrArg (fun z => b (a z)) h₁).trans
    ((congrArg (fun z => b z) h₂).trans h₃)
  exact congrArg (fun z => (k.appIso ⊤).hom (e.hom.app L z)) hi

end Ladic
