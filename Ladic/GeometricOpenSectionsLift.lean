/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.Algebra.Module.ULift

/-! An abstract ring-isomorphism transport of a module comparison, raised
through ULift. Keeping this construction independent of schemes avoids
repeating geometric scalar-instance reductions in every equivalence field. -/

@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {R S : CommRingCat.{u}} (e : R ≅ S)
  (M : ModuleCat.{u} R) (N : ModuleCat.{u} S)

/-- Lifted sections, with the target scalar action pulled back through a ring
isomorphism. -/
def ringIsoLiftedModule : ModuleCat.{u+1} S :=
  (ModuleCat.restrictScalars
    (((ULift.ringEquiv : ULift.{u+1} R ≃+* R).symm.toRingHom).comp e.inv.hom)).obj
      (ModuleCat.of (ULift.{u+1} R) (ULift.{u+1} M))

/-- A linear comparison over R gives a lifted comparison over S; the
S-action is proved by cancelling the supplied ring isomorphism. -/
def ringIsoLiftedModuleEquiv
    (h : M ≅ (ModuleCat.restrictScalars e.hom.hom).obj N) :
    ringIsoLiftedModule e M ≃ₗ[S] ULift.{u+1} N where
  toFun x := ULift.up (h.hom x.down)
  invFun y := ULift.up (h.inv y.down)
  left_inv x := by
    apply ULift.ext
    exact ConcreteCategory.congr_hom h.hom_inv_id x.down
  right_inv y := by
    apply ULift.ext
    exact ConcreteCategory.congr_hom h.inv_hom_id y.down
  map_add' x y := by
    apply ULift.ext
    exact h.hom.hom.map_add x.down y.down
  map_smul' r x := by
    apply ULift.ext
    let z : N := h.hom x.down
    let hz : N := h.hom (e.inv r • x.down)
    change hz = r • z
    have hs : hz = e.hom (e.inv r) • z := h.hom.hom.map_smul (e.inv r) x.down
    exact hs.trans (congrArg (fun a : S => a • z)
      (ConcreteCategory.congr_hom e.inv_hom_id r))

/-- The lift keeps exactly the original comparison on elements. -/
theorem ringIsoLiftedModuleEquiv_down
    (h : M ≅ (ModuleCat.restrictScalars e.hom.hom).obj N)
    (x : ringIsoLiftedModule e M) :
    (ringIsoLiftedModuleEquiv e M N h x).down = h.hom x.down := rfl

end Ladic
