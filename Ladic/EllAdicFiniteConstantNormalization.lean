/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.EllAdicFiniteCoefficientPullback
import Ladic.ConstantDiagramUnit

/-! Finite coefficient pullback preserves the specified constant
sections. The statement uses the sheafification unit and the geometric
pullback, rather than defining a new coefficient map. -/
@[expose] public noncomputable section
namespace Ladic
open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable (X : Scheme.{u}) (p : ℕ) [Fact p.Prime] (n : ℕ)

theorem ellAdicFiniteCoefficientIso_unit :
    toSheafify (ProEt.topology X)
        ((Functor.const X.ProEtᵒᵖ).obj
          (AddCommGrpCat.of (ULift.{u+1} (ZMod (p ^ n))))) ≫
        (ellAdicFiniteCoefficientIso X p (op n)).hom.hom =
      Functor.whiskerRight
        (constantCoefficientMap X (ULift.{u+1} (ZMod (p ^ n))))
        (forget₂ RingCat Ab.{u+1}) := by
  letI : (ProEt.topology X).PreservesSheafification
      (forget₂ RingCat Ab.{u+1}) :=
    ringForgetAbPreservesSheafification (ProEt.topology X)
  have h := constantCommuteCompose_inv_unit (ProEt.topology X)
    (forget₂ RingCat Ab.{u+1})
    (RingCat.of (ULift.{u+1} (ZMod (p ^ n))))
  have he : (ellAdicConstantSystemForgetIso X p).inv.app (op n) =
      (constantCommuteCompose (ProEt.topology X)
        (forget₂ RingCat Ab.{u+1})).inv.app
          (RingCat.of (ULift.{u+1} (ZMod (p ^ n)))) :=
    constantDiagramComposeIso_inv_app (ProEt.topology X)
      (forget₂ RingCat Ab.{u+1}) (padicFiniteRingSystem.{u} p) (op n)
  change (_ ≫ ((ellAdicConstantSystemForgetIso X p).inv.app (op n)).hom ≫
    Functor.whiskerRight
      (discreteCoefficientConstantIso X (ULift.{u+1} (ZMod (p ^ n)))).hom.hom
      (forget₂ RingCat Ab.{u+1})) = _
  rw [he, ← Category.assoc]
  refine (congrArg (fun k => k ≫ Functor.whiskerRight
    (discreteCoefficientConstantIso X (ULift.{u+1} (ZMod (p ^ n)))).hom.hom
      (forget₂ RingCat Ab.{u+1})) h).trans ?_
  rw [Category.assoc, ← Functor.whiskerRight_comp, discreteCoefficientConstantIso_unit]
  ext U a
  rfl

theorem ellAdicFiniteCoefficientIso_constant
    (U : X.ProEtᵒᵖ) (a : ULift.{u+1} (ZMod (p ^ n))) :
    (ellAdicFiniteCoefficientIso X p (op n)).hom.hom.app U
        ((toSheafify (ProEt.topology X)
          ((Functor.const X.ProEtᵒᵖ).obj
            (AddCommGrpCat.of (ULift.{u+1} (ZMod (p ^ n)))))).app U a) =
      (ContinuousMap.const U.unop.left a :
        C(U.unop.left, ULift.{u+1} (ZMod (p ^ n)))) := by
  exact congrArg (fun k => k.app U a) (ellAdicFiniteCoefficientIso_unit X p n)

variable {X} {Y : Scheme.{u}} (f : X ⟶ Y)

theorem ellAdicFiniteBaseChange_constant
    (U : Y.ProEtᵒᵖ) (a : ULift.{u+1} (ZMod (p ^ n))) :
    (ellAdicFiniteBaseChange f p n).hom.app U
        ((toSheafify (ProEt.topology Y)
          ((Functor.const Y.ProEtᵒᵖ).obj
            (AddCommGrpCat.of (ULift.{u+1} (ZMod (p ^ n)))))).app U a) =
      (toSheafify (ProEt.topology X)
        ((Functor.const X.ProEtᵒᵖ).obj
          (AddCommGrpCat.of (ULift.{u+1} (ZMod (p ^ n)))))).app
            ((proetaleBaseChange f).op.obj U) a := by
  let V := (proetaleBaseChange f).op.obj U
  apply (ConcreteCategory.bijective_of_isIso
    ((ellAdicFiniteCoefficientIso X p (op n)).hom.hom.app V)).injective
  let c := (toSheafify (ProEt.topology Y)
    ((Functor.const Y.ProEtᵒᵖ).obj
      (AddCommGrpCat.of (ULift.{u+1} (ZMod (p ^ n)))))).app U a
  have h := congrArg (fun k : (ellAdicFiniteConstantSystem Y p).obj (op n) ⟶
      ((proetaleBaseChange f).sheafPushforwardContinuous Ab.{u+1}
        (ProEt.topology Y) (ProEt.topology X)).obj
          ((sheafCompose (ProEt.topology X) (forget₂ RingCat Ab.{u+1})).obj
            ((padicLiftedCoefficientSystem X p).obj (op n))) => k.hom.app U c)
    (ellAdicFiniteBaseChange_coordinates f p n)
  calc
    _ = (continuousCoefficientAbBaseChange f
        (ULift.{u+1} (ZMod (p ^ n)))).hom.app U
          ((ellAdicFiniteCoefficientIso Y p (op n)).hom.hom.app U c) := h
    _ = (ContinuousMap.const V.unop.left a :
        C(V.unop.left, ULift.{u+1} (ZMod (p ^ n)))) := by
      rw [show (ellAdicFiniteCoefficientIso Y p (op n)).hom.hom.app U c =
        ContinuousMap.const U.unop.left a from
          ellAdicFiniteCoefficientIso_constant Y p n U a]
      rfl
    _ = _ := (ellAdicFiniteCoefficientIso_constant X p n V a).symm

end Ladic
