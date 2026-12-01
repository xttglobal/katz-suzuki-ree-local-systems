/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.KummerSheafKernel

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite
universe u v w
namespace Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (R : Sheaf J CommRingCat.{w})

theorem ringUnitsPower_comp (m n : ℕ) :
    ringUnitsPower R m ≫ ringUnitsPower R n = ringUnitsPower R (m * n) := by
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext U
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro a
  let b : Additive ((R.obj.obj U)ˣ) := a
  change Additive.ofMul ((b.toMul ^ m) ^ n) = Additive.ofMul (b.toMul ^ (m * n))
  exact congrArg Additive.ofMul (pow_mul b.toMul m n).symm



end Ladic
