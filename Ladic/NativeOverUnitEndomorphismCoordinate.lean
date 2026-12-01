/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-! Every over-site structure-module endomorphism is multiplication by its
value on one over the containing open. This identifies the same section's
coefficient on all smaller opens before specialization. -/
@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory AlgebraicGeometry Opposite
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {X : Scheme.{u}} (U : X.Opens)
  (φ : SheafOfModules.unit (X.ringCatSheaf.over U) ⟶
    SheafOfModules.unit (X.ringCatSheaf.over U))

def nativeOverUnitEndomorphismCoefficient : Γ(X, U) :=
  φ.val.app (op (Over.mk (𝟙 U))) (1 : Γ(X, U))

theorem nativeOverUnitEndomorphismCoefficient_apply (V : Over U) (r : Γ(X, V.left)) :
    φ.val.app (op V) r =
      r * X.presheaf.map V.hom.op (nativeOverUnitEndomorphismCoefficient U φ) := by
  let i : V ⟶ Over.mk (𝟙 U) := Over.homMk V.hom (by simp)
  have hn := ConcreteCategory.congr_hom (φ.val.naturality i.op) (1 : Γ(X, U))
  have h1 : φ.val.app (op V) (1 : Γ(X, V.left)) =
      X.presheaf.map V.hom.op (nativeOverUnitEndomorphismCoefficient U φ) := by
    change φ.val.app (op V) (X.presheaf.map V.hom.op (1 : Γ(X, U))) =
      X.presheaf.map V.hom.op (φ.val.app (op (Over.mk (𝟙 U))) (1 : Γ(X, U))) at hn
    rw [map_one] at hn
    exact hn
  have hr := (φ.val.app (op V)).hom.map_smul r (1 : Γ(X, V.left))
  change φ.val.app (op V) (@Mul.mul Γ(X, V.left) inferInstance r 1) =
    @Mul.mul Γ(X, V.left) inferInstance r (φ.val.app (op V) (1 : Γ(X, V.left))) at hr
  have hl := congrArg (fun z : Γ(X, V.left) => φ.val.app (op V) z) (mul_one r)
  have he := congrArg (fun z : Γ(X, V.left) =>
    @Mul.mul Γ(X, V.left) inferInstance r z) h1
  exact hl.symm.trans (hr.trans he)

end Ladic
