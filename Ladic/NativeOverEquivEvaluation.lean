/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-! Evaluation of the open-module equivalence, retaining its open
transports. These component formulas isolate categorical coherence before
comparing a concrete chart frame. -/
@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory AlgebraicGeometry Opposite
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {X : Scheme.{u}} (U : X.Opens)

theorem nativeOverEquivInverseMap_apply {P Q : U.toScheme.Modules}
    (φ : P ⟶ Q) (V : Over U)
    (m : Γ(P, U.overEquivalence.functor.obj V)) :
    ((Scheme.Modules.overEquiv U).inverse.map φ).val.app (op V) m =
      φ.app (U.overEquivalence.functor.obj V) m := rfl

theorem nativeOverEquivUnitHom_apply (M : X.Modules) (V : Over U)
    (m : Γ(M, V.left)) :
    ((Scheme.Modules.overEquiv U).unitIso.hom.app (M.over U)).val.app (op V) m =
      M.presheaf.map (U.overEquivalence.unitIso.inv.app V).left.op m := rfl

theorem nativeOverEquivUnitInv_apply (M : X.Modules) (V : Over U)
    (m : Γ(M, (U.overEquivalence.inverse.obj
      (U.overEquivalence.functor.obj V)).left)) :
    ((Scheme.Modules.overEquiv U).unitIso.inv.app (M.over U)).val.app (op V) m =
      M.presheaf.map (U.overEquivalence.unitIso.hom.app V).left.op m := rfl

theorem nativeOverFunctorEquiv_apply (M : X.Modules) (W : U.toScheme.Opens)
    (m : Γ(((Scheme.Modules.overEquiv U).functor.obj (M.over U)), W)) :
    ((Scheme.Modules.overFunctorEquiv U).hom.app M).app W m = m := rfl

end Ladic
