/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.NativeIdealTensorMultiplication
public import Ladic.NativeOverUnitEndomorphismCoordinate
public import Ladic.TensorLocalSections

/-! Over-site ideal frames compare tensor multiplication with the
product frame using the coefficients of their inclusions. -/
@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory AlgebraicGeometry Opposite
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem nativeIdealFrame_value {X : Scheme.{u}} (I : X.IdealSheafData)
    (U : X.Opens)
    (e : (idealSheafModule I).over U ≅ SheafOfModules.unit (X.ringCatSheaf.over U))
    (V : Over U) (r : ((idealSheafModule I).over U).val.obj (op V)) :
    (show Γ(X, V.left) from r.val) =
      @Mul.mul Γ(X, V.left) inferInstance
        (show Γ(X, V.left) from e.hom.val.app (op V) r) (X.presheaf.map V.hom.op
        (nativeOverUnitEndomorphismCoefficient U (e.inv ≫ (idealSheafModuleι I).over U))) := by
  have he := ConcreteCategory.congr_hom
    (congrArg (fun f => f.val.app (op V)) e.hom_inv_id) r
  change e.inv.val.app (op V) (e.hom.val.app (op V) r) = r at he
  have hv := congrArg (fun z : ((idealSheafModule I).over U).val.obj (op V) =>
    ((idealSheafModuleι I).over U).val.app (op V) z) he
  exact hv.symm.trans (nativeOverUnitEndomorphismCoefficient_apply U
    (e.inv ≫ (idealSheafModuleι I).over U) V (e.hom.val.app (op V) r))

theorem nativeIdealTensorFrame_factorization {X : Scheme.{u}}
    (I J P : X.IdealSheafData) (U : X.Opens)
    (eI : (idealSheafModule I).over U ≅ SheafOfModules.unit (X.ringCatSheaf.over U))
    (eJ : (idealSheafModule J).over U ≅ SheafOfModules.unit (X.ringCatSheaf.over U))
    (eP : (idealSheafModule P).over U ≅ SheafOfModules.unit (X.ringCatSheaf.over U))
    (hc : nativeOverUnitEndomorphismCoefficient U (eP.inv ≫ (idealSheafModuleι P).over U) =
      nativeOverUnitEndomorphismCoefficient U (eI.inv ≫ (idealSheafModuleι I).over U) *
        nativeOverUnitEndomorphismCoefficient U (eJ.inv ≫ (idealSheafModuleι J).over U)) :
    (moduleTensorLocalTrivialization (R := X.sheaf.obj) U eI eJ).hom ≫
      eP.inv ≫ (idealSheafModuleι P).over U = (nativeIdealTensorMultiply I J).over U := by
  apply moduleTensor_over_hom_ext (R := X.sheaf.obj) U
  apply PresheafOfModules.hom_ext
  intro W
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z z' hz hz' => simpa only [map_add] using congrArg₂ (· + ·) hz hz'
  | tmul r s =>
    let a : Γ(X, W.unop.left) := eI.hom.val.app W r
    let b : Γ(X, W.unop.left) := eJ.hom.val.app W s
    let g : Γ(X, W.unop.left) := X.presheaf.map W.unop.hom.op
      (nativeOverUnitEndomorphismCoefficient U (eI.inv ≫ (idealSheafModuleι I).over U))
    let h : Γ(X, W.unop.left) := X.presheaf.map W.unop.hom.op
      (nativeOverUnitEndomorphismCoefficient U (eJ.inv ≫ (idealSheafModuleι J).over U))
    have ht := moduleTensorLocalTrivialization_tmul (R := X.sheaf.obj) U eI eJ W r s
    change (moduleTensorLocalTrivialization (R := X.sheaf.obj) U eI eJ).hom.val.app W
      ((moduleTensorUnit (idealSheafModule I) (idealSheafModule J)).app (op W.unop.left)
        (r ⊗ₜ[Γ(X, W.unop.left)] s)) = @Mul.mul Γ(X, W.unop.left) inferInstance a b at ht
    have hp := nativeOverUnitEndomorphismCoefficient_apply U
      (eP.inv ≫ (idealSheafModuleι P).over U) W.unop (a * b)
    have hc' : X.presheaf.map W.unop.hom.op
        (nativeOverUnitEndomorphismCoefficient U (eP.inv ≫ (idealSheafModuleι P).over U)) =
        g * h := (congrArg (X.presheaf.map W.unop.hom.op) hc).trans (map_mul _ _ _)
    have hi : (show Γ(X, W.unop.left) from r.val) = a * g := nativeIdealFrame_value I U eI W.unop r
    have hj : (show Γ(X, W.unop.left) from s.val) = b * h := nativeIdealFrame_value J U eJ W.unop s
    have hm : (a * b) * (g * h) = (a * g) * (b * h) := by ac_rfl
    have hμ := nativeIdealTensorMultiply_tmul I J W.unop.left r s
    exact (congrArg (fun q : Γ(X, W.unop.left) =>
        (eP.inv ≫ (idealSheafModuleι P).over U).val.app W q) ht).trans
      (hp.trans ((congrArg (fun q : Γ(X, W.unop.left) => (a * b) * q) hc').trans
        (hm.trans ((congrArg₂ (fun q t : Γ(X, W.unop.left) => q * t) hi hj).symm.trans hμ.symm))))

end Ladic
