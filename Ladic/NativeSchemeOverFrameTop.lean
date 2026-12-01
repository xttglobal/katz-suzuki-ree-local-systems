/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.NativeSchemeOverFrameEvaluation

/-! The over-site top component of an abstract open frame, with the
scheme top ring isomorphism retaining the section transport. -/
@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory AlgebraicGeometry Opposite
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem nativeSchemeOpenFrame_transportTop {X : Scheme.{u}} (U : X.Opens)
    (M : X.Modules)
    (e : M.restrict U.ι ≅ SheafOfModules.unit U.toScheme.ringCatSheaf)
    (W : U.toScheme.Opens) (hW : W = ⊤) (hU : U.ι ''ᵁ W = U)
    (m : Γ(M, U)) :
    X.presheaf.map (eqToHom hU.symm).op
        (e.hom.app W (M.presheaf.map (eqToHom hU).op m)) =
      U.topIso.hom (e.hom.app ⊤
        (M.presheaf.map (eqToHom U.ι_image_top).op m)) := by
  subst W
  rfl

theorem nativeSchemeOverFrameTop_apply {X : Scheme.{u}} (U : X.Opens)
    (M : X.Modules)
    (e : M.restrict U.ι ≅ SheafOfModules.unit U.toScheme.ringCatSheaf)
    (m : Γ(M, U)) :
    (schemeModuleOverUnitIso M U e).hom.val.app (op (Over.mk (𝟙 U))) m =
      U.topIso.hom (e.hom.app ⊤
        (M.presheaf.map (eqToHom U.ι_image_top).op m)) := by
  have hTop : U.overEquivalence.functor.obj (Over.mk (𝟙 U)) =
      (⊤ : U.toScheme.Opens) := by
    ext x
    exact iff_true_intro x.property
  refine (nativeSchemeOverFrame_apply U M e (Over.mk (𝟙 U)) m).trans ?_
  exact nativeSchemeOpenFrame_transportTop U M e
    (U.overEquivalence.functor.obj (Over.mk (𝟙 U))) hTop
    ((congrArg (fun W : U.toScheme.Opens => U.ι ''ᵁ W) hTop).trans U.ι_image_top) m

end Ladic
