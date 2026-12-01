/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.SchemeRankOneLocalTrivializations

/-! The over-site line frame evaluates through its open transports. This
retains those transports explicitly rather than asking rewrite
unification to identify different module presentations. -/
@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory AlgebraicGeometry Opposite
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem nativeSchemeOverFrame_apply {X : Scheme.{u}} (U : X.Opens)
    (M : X.Modules)
    (e : M.restrict U.ι ≅ SheafOfModules.unit U.toScheme.ringCatSheaf)
    (V : Over U) (m : Γ(M, V.left)) :
    (schemeModuleOverUnitIso M U e).hom.val.app (op V) m =
      X.presheaf.map (U.overEquivalence.unitIso.hom.app V).left.op
        (e.hom.app (U.overEquivalence.functor.obj V)
          (M.presheaf.map (U.overEquivalence.unitIso.inv.app V).left.op m)) := rfl

end Ladic
