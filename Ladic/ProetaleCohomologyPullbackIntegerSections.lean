/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ProetaleCohomologyPullback
public import Ladic.InverseImageConstantIntegerSections

/-! Normalization of the canonical inverse-image comparison on the
integer section 1. This is the section identity needed to map the fibers
representing H1 classes. -/

@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

theorem proetaleAbInverseImageInteger_unit_one (U : Y.ProEt) :
    (proetaleAbInverseImageIntegerIso f).hom.hom.app
        (op ((proetaleBaseChange f).obj U))
        (((proetaleAbInverseImageAdjunction f).unit.app
          (constantIntegerSheaf (J := ProEt.topology Y))).hom.app (op U)
            (constantIntegerSheafOne (op U))) =
      constantIntegerSheafOne (op ((proetaleBaseChange f).obj U)) :=
  inverseImageConstantInteger_unit_one (proetaleBaseChange f)
    (proetaleIdentityIsTerminal Y) (proetaleBaseChangeIdentityIsTerminal f)
    (proetaleAbInverseImageAdjunction f) U

theorem proetaleAbInverseImageInteger_inv_one (U : Y.ProEt) :
    ((proetaleAbInverseImageAdjunction f).unit.app
        (constantIntegerSheaf (J := ProEt.topology Y))).hom.app (op U)
        (constantIntegerSheafOne (op U)) =
      (proetaleAbInverseImageIntegerIso f).inv.hom.app
        (op ((proetaleBaseChange f).obj U))
        (constantIntegerSheafOne (op ((proetaleBaseChange f).obj U))) := by
  let e := proetaleAbInverseImageIntegerIso f
  let V := op ((proetaleBaseChange f).obj U)
  let a := ((proetaleAbInverseImageAdjunction f).unit.app
    (constantIntegerSheaf (J := ProEt.topology Y))).hom.app (op U)
      (constantIntegerSheafOne (op U))
  have hi : e.inv.hom.app V (e.hom.hom.app V a) = a :=
    congrArg (fun k => k.hom.app V a) e.hom_inv_id
  exact hi.symm.trans (congrArg (e.inv.hom.app V)
    (proetaleAbInverseImageInteger_unit_one f U))

end Ladic
