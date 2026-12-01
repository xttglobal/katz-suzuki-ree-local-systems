/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.IdealModuleTensorAction
public import Ladic.TensorLocalSections

/-! Local ideal and line frames identify ideal-times-line with the structure
module when the line section has the ideal-frame coefficient. The factorization
uses the tensor sheaf and its over-site frame. -/
@[expose] public noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry Opposite
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem idealModuleTensorLocalFactorization {X : Scheme.{u}}
    (I : X.IdealSheafData) (M : X.Modules) (U : X.Opens)
    (σ : (SheafOfModules.unit X.ringCatSheaf : X.Modules) ⟶ M)
    (eI : (idealSheafModule I).over U ≅ SheafOfModules.unit (X.ringCatSheaf.over U))
    (eM : M.over U ≅ SheafOfModules.unit (X.ringCatSheaf.over U))
    (hσ : σ.over U ≫ eM.hom = eI.inv ≫ (idealSheafModuleι I).over U) :
    (moduleTensorLocalTrivialization (R := X.sheaf.obj) U eI eM).hom ≫ σ.over U =
      (idealModuleTensorAction I M).over U := by
  apply (cancel_mono eM.hom).mp
  rw [Category.assoc, hσ]
  apply moduleTensor_over_hom_ext (R := X.sheaf.obj) U
  apply PresheafOfModules.hom_ext
  intro W
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z z' hz hz' => simpa only [map_add] using congrArg₂ (· + ·) hz hz'
  | tmul r ω =>
    have ht := moduleTensorLocalTrivialization_tmul (R := X.sheaf.obj) U eI eM W r ω
    have he := ConcreteCategory.congr_hom
      (congrArg (fun f => f.val.app W) eI.hom_inv_id) r
    have hμ := idealModuleTensorAction_tmul I M W.unop.left r ω
    change (moduleTensorLocalTrivialization (R := X.sheaf.obj) U eI eM).hom.val.app W
      ((moduleTensorUnit (idealSheafModule I) M).app (op W.unop.left)
        (r ⊗ₜ[Γ(X, W.unop.left)] ω)) =
      @Mul.mul Γ(X, W.unop.left) inferInstance
        (eI.hom.val.app W r) (eM.hom.val.app W ω) at ht
    change eI.inv.val.app W (eI.hom.val.app W r) = r at he
    change (idealSheafModuleι I).app W.unop.left
      (eI.inv.val.app W ((moduleTensorLocalTrivialization (R := X.sheaf.obj) U eI eM).hom.val.app W
        ((moduleTensorUnit (idealSheafModule I) M).app (op W.unop.left)
          (r ⊗ₜ[Γ(X, W.unop.left)] ω)))) =
      eM.hom.val.app W ((idealModuleTensorAction I M).val.app (op W.unop.left)
        ((moduleTensorUnit (idealSheafModule I) M).app (op W.unop.left)
          (r ⊗ₜ[Γ(X, W.unop.left)] ω)))
    let a : Γ(X, W.unop.left) := eI.hom.val.app W r
    let b : Γ(X, W.unop.left) := eM.hom.val.app W ω
    have hmul : eI.inv.val.app W (a * b) = b • r := by
      have hl := (eI.inv.val.app W).hom.map_smul b (eI.hom.val.app W r)
      change eI.inv.val.app W (b * a) = b • eI.inv.val.app W (eI.hom.val.app W r) at hl
      exact (congrArg (fun z : Γ(X, W.unop.left) => eI.inv.val.app W z)
        (mul_comm a b)).trans (hl.trans (congrArg (fun z => b • z) he))
    let c : Γ(X, W.unop.left) := r.val
    have hi := Scheme.Modules.Hom.app_smul (idealSheafModuleι I) b r
    change (idealSheafModuleι I).app W.unop.left (b • r) =
      @Mul.mul Γ(X, W.unop.left) inferInstance b c at hi
    have hb := (eM.hom.val.app W).hom.map_smul
      c ω
    change eM.hom.val.app W (c • ω) =
      @Mul.mul Γ(X, W.unop.left) inferInstance c b at hb
    exact (congrArg (fun z : Γ(X, W.unop.left) =>
        (idealSheafModuleι I).app W.unop.left (eI.inv.val.app W z)) ht).trans
      ((congrArg ((idealSheafModuleι I).app W.unop.left) hmul).trans
        (hi.trans ((mul_comm b c).trans
          (hb.symm.trans (congrArg (fun z => eM.hom.val.app W z) hμ).symm))))

end Ladic
