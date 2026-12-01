/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.NativeSchemeOverFrameEvaluation

/-! The over-site coefficient of a chart trivialization is the component
of its restriction-adjunction mate. The open transports are retained
explicitly, so this identifies the original matching-module projections
with their original frame coefficients. -/
noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry Opposite
universe u
variable {X : Scheme.{u}} (U : X.Opens) (M : X.Modules)
  (e : M.restrict U.ι ≅ SheafOfModules.unit U.toScheme.ringCatSheaf)

 theorem nativeSchemeOverFrame_adjointCoefficient (V : Over U) (m : Γ(M, V.left)) :
    U.ι.app V.left ((schemeModuleOverUnitIso M U e).hom.val.app (op V) m) =
      (((Scheme.Modules.restrictAdjunction U.ι).homEquiv _ _) e.hom).app V.left m := by
  rw [nativeSchemeOverFrame_apply]
  change X.presheaf.map (homOfLE (U.ι.image_preimage_le V.left)).op
      (X.presheaf.map (U.overEquivalence.unitIso.hom.app V).left.op
        (e.hom.app (U.overEquivalence.functor.obj V)
          (M.presheaf.map (U.overEquivalence.unitIso.inv.app V).left.op m))) =
    e.hom.app (U.overEquivalence.functor.obj V)
      (M.presheaf.map (homOfLE (U.ι.image_preimage_le V.left)).op m)
  have h : homOfLE (U.ι.image_preimage_le V.left) =
      (U.overEquivalence.unitIso.inv.app V).left := Subsingleton.elim _ _
  rw [h]
  let a := e.hom.app (U.overEquivalence.functor.obj V)
    (M.presheaf.map (U.overEquivalence.unitIso.inv.app V).left.op m)
  have hc : (U.overEquivalence.unitIso.hom.app V).left.op ≫
      (U.overEquivalence.unitIso.inv.app V).left.op = 𝟙 _ := by
    rw [← op_comp]
    exact congrArg (fun t => t.left.op) (U.overEquivalence.unitIso.inv_hom_id_app V)
  have hm := ConcreteCategory.congr_hom (X.presheaf.map_comp
    (U.overEquivalence.unitIso.hom.app V).left.op
    (U.overEquivalence.unitIso.inv.app V).left.op) a
  have hi := ConcreteCategory.congr_hom (X.presheaf.map_id
    (op ((U.overEquivalence.functor ⋙ U.overEquivalence.inverse).obj V).left)) a
  have hh := ConcreteCategory.congr_hom (congrArg X.presheaf.map hc) a
  exact hm.symm.trans (hh.trans hi)

end Ladic
