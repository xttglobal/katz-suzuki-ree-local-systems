/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ShortExactSheafFiberAddition

@[expose] public noncomputable section

universe u v
namespace Ladic
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasExt.{max u v} (Sheaf J Ab.{max u v})]

/-- Combine the three individual boundary equations while the extension
and its representatives are abstract. Concrete chosen injective lifts
need not be expanded together to establish additivity. -/
def shortExactSheafFiberAddPairingOfClasses
    (S : ShortComplex (Sheaf J Ab.{max u v})) (hS : S.ShortExact)
    (s t r : ∀ U : Cᵒᵖ, S.X₃.obj.obj U)
    (hs : ∀ {U V : Cᵒᵖ} (f : U ⟶ V), S.X₃.obj.map f (s U) = s V)
    (ht : ∀ {U V : Cᵒᵖ} (f : U ⟶ V), S.X₃.obj.map f (t U) = t V)
    (hr : ∀ {U V : Cᵒᵖ} (f : U ⟶ V), S.X₃.obj.map f (r U) = r V)
    (a b c : constantIntegerSheaf (J := J) ⟶ S.X₃)
    (ha : ∀ U, a.hom.app U (constantIntegerSheafOne U) = s U)
    (hb : ∀ U, b.hom.app U (constantIntegerSheafOne U) = t U)
    (hc : ∀ U, c.hom.app U (constantIntegerSheafOne U) = r U)
    (x y z : Ext.{max u v} (constantIntegerSheaf (J := J)) S.X₁ 1)
    (hx : (Ext.mk₀ a).comp hS.extClass (by rfl : 0 + 1 = 1) = x)
    (hy : (Ext.mk₀ b).comp hS.extClass (by rfl : 0 + 1 = 1) = y)
    (hz : (Ext.mk₀ c).comp hS.extClass (by rfl : 0 + 1 = 1) = z)
    (hxyz : x + y = z) :
    AbelianSheafTorsor.Pairing (shortExactSheafFiberTorsor S hS s hs)
      (shortExactSheafFiberTorsor S hS t ht) (shortExactSheafFiberTorsor S hS r hr) :=
  shortExactSheafFiberAddPairingOfBoundary S hS s t hs ht r hr a b c ha hb hc
    (((congrArg₂ (fun x y : Ext.{max u v} (constantIntegerSheaf (J := J)) S.X₁ 1 =>
      x + y) hx hy).trans hxyz).trans hz.symm)

end Ladic
