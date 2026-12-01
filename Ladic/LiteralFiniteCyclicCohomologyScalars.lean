/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.AdditiveFunctorScalarModule
import Mathlib.CategoryTheory.Sites.Abelian
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.Algebra.Module.ZMod

/-! Independent scalar actions on constant finite cyclic sheaf
cohomology. Multiplication acts on the coefficient group before constant
sheafification and cohomology; no cohomology comparison is used in
constructing these actions. -/
noncomputable section
namespace Ladic
open CategoryTheory
universe u v w
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {D : Type w} [Category D] [Preadditive D]

def additiveFunctorCoefficientEnd (E : C ⥤ D) [E.Additive]
    (M : C) : End M →+* End (E.obj M) where
  toFun := E.map
  map_one' := E.map_id M
  map_mul' a b := E.map_comp b a
  map_zero' := E.map_zero _ _
  map_add' a b := E.map_add (f := a) (g := b)

/-- Multiplication in the specified lifted cyclic coefficient ring. -/
def liftedFiniteCyclicMultiplication (m : ℕ) :
    ZMod m →+* End (AddCommGrpCat.of (ULift.{u} (ZMod m))) where
  toFun a := AddCommGrpCat.ofHom
    { toFun x := ULift.up (a * x.down)
      map_zero' := by
        change ULift.up (a * 0) = ULift.up 0
        exact congrArg ULift.up (mul_zero a)
      map_add' x y := by
        apply ULift.ext
        exact mul_add a x.down y.down }
  map_one' := by
    apply AddCommGrpCat.ext
    intro x
    change ULift.up ((1 : ZMod m) * x.down) = x
    rw [one_mul]
  map_mul' a b := by
    apply AddCommGrpCat.ext
    intro x
    change ULift.up ((a * b) * x.down) = ULift.up (a * (b * x.down))
    exact congrArg ULift.up (mul_assoc a b x.down)
  map_zero' := by
    apply AddCommGrpCat.ext
    intro x
    change ULift.up ((0 : ZMod m) * x.down) = 0
    rw [zero_mul]
    rfl
  map_add' a b := by
    apply AddCommGrpCat.ext
    intro x
    change ULift.up ((a + b) * x.down) = ULift.up (a * x.down + b * x.down)
    exact congrArg ULift.up (add_mul a b x.down)

variable {S : Type u} [Category.{v} S] (J : GrothendieckTopology S) [HasSheafify J Ab.{u+1}]

/-- The constant coefficient action, independent of a native-site comparison. -/
def literalFiniteCyclicCoefficientScalarAction (m : ℕ) :
    ZMod m →+* End ((constantSheaf J Ab.{u+1}).obj
      (AddCommGrpCat.of (ULift.{u+1} (ZMod m)))) :=
  (additiveFunctorCoefficientEnd (constantSheaf J Ab.{u+1}) _).comp
    (liftedFiniteCyclicMultiplication m)

variable [HasExt.{u+1} (Sheaf J Ab.{u+1})]

abbrev literalFiniteCyclicCohomologyModule (m i : ℕ) :
    Module (ZMod m) (Sheaf.H.{u+1,u+1}
      ((constantSheaf J Ab.{u+1}).obj
        (AddCommGrpCat.of (ULift.{u+1} (ZMod m)))) i) :=
  additiveFunctorScalarModule (Sheaf.functorH.{u+1,u+1} J i) _
    (literalFiniteCyclicCoefficientScalarAction J m)

theorem literalFiniteCyclicCohomology_smul (m i : ℕ) (a : ZMod m)
    (x : Sheaf.H.{u+1,u+1} ((constantSheaf J Ab.{u+1}).obj
      (AddCommGrpCat.of (ULift.{u+1} (ZMod m)))) i) :
    letI := literalFiniteCyclicCohomologyModule J m i
    a • x = Sheaf.H.map ((constantSheaf J Ab.{u+1}).map
      (liftedFiniteCyclicMultiplication m a)) i x := rfl

end Ladic
