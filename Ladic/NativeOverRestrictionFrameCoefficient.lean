/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.SchemeRankOneLocalTrivializations
import Ladic.NativeOverGlobalSectionCoefficient
import Ladic.NativeOverEquivEvaluation

/-! The over-frame of a line induces a frame on the original open
subscheme. Its coefficient on the restriction of a global section is the
original over-coefficient, with the specified image-top ring isomorphism
retained. -/
noncomputable section
universe u
namespace Ladic
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {X : Scheme.{u}} (M : X.Modules) (U : X.Opens)

def nativeOverRestrictionFrameIso
    (e : M.over U ≅ SheafOfModules.unit (X.ringCatSheaf.over U)) :
    M.restrict U.ι ≅ SheafOfModules.unit U.toScheme.ringCatSheaf :=
  ((Scheme.Modules.overFunctorEquiv U).app M).symm ≪≫
    (Scheme.Modules.overEquiv U).functor.mapIso e ≪≫
      U.sheafOfModulesEquivOverUnit X.ringCatSheaf

theorem nativeOverRestrictionFrameIso_apply
    (e : M.over U ≅ SheafOfModules.unit (X.ringCatSheaf.over U))
    (V : U.toScheme.Opens) (m : Γ(M, U.ι ''ᵁ V)) :
    (nativeOverRestrictionFrameIso M U e).hom.app V m =
      e.hom.val.app (op (U.overEquivalence.inverse.obj V)) m := by
  rfl

theorem nativeOverRestrictionFrameIso_globalCoefficient
    (e : M.over U ≅ SheafOfModules.unit (X.ringCatSheaf.over U))
    (s : Γ(M, ⊤)) :
    (nativeOverRestrictionFrameIso M U e).hom.app ⊤
      (M.presheaf.map (homOfLE (le_top : U.ι ''ᵁ ⊤ ≤ ⊤)).op s) =
    U.topIso.inv (nativeOverUnitEndomorphismCoefficient U
      ((nativeGlobalSectionUnitMap M s).over U ≫ e.hom)) := by
  let V := U.overEquivalence.inverse.obj (⊤ : U.toScheme.Opens)
  let φ := (nativeGlobalSectionUnitMap M s).over U ≫ e.hom
  rw [nativeOverRestrictionFrameIso_apply, ← nativeGlobalSectionUnitMap_one]
  change φ.val.app (op V) (1 : Γ(X, V.left)) = _
  have hc := nativeOverUnitEndomorphismCoefficient_apply U φ V (1 : Γ(X, V.left))
  have hi : V.hom.op = (eqToHom U.ι_image_top).op := Subsingleton.elim _ _
  exact hc.trans (by
    rw [one_mul, hi]
    rfl)

end Ladic
