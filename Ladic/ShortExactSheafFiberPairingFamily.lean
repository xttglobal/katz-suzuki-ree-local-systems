/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ShortExactSheafFiberAdditionClasses

@[expose] public noncomputable section

universe u v w
namespace Ladic
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasExt.{max u v} (Sheaf J Ab.{max u v})]

/-- A whole family of representatives of an additive family of Ext classes
gives pairings of its fiber torsors. The representatives themselves need
not be additive. Keeping the family abstract also avoids expanding the
chosen injective presentation separately for every argument of a pairing. -/
def shortExactSheafFiberPairingFamily
    (S : ShortComplex (Sheaf J Ab.{max u v})) (hS : S.ShortExact)
    (A : Type w) [AddCommGroup A]
    (cl : A →+ Ext.{max u v} (constantIntegerSheaf (J := J)) S.X₁ 1)
    (s : A → ∀ U : Cᵒᵖ, S.X₃.obj.obj U)
    (hs : ∀ x {U V : Cᵒᵖ} (f : U ⟶ V), S.X₃.obj.map f (s x U) = s x V)
    (q : A → (constantIntegerSheaf (J := J) ⟶ S.X₃))
    (hq : ∀ x U, (q x).hom.app U (constantIntegerSheafOne U) = s x U)
    (hcl : ∀ x, (Ext.mk₀ (q x)).comp hS.extClass (by rfl : 0 + 1 = 1) = cl x)
    (x y : A) :
    AbelianSheafTorsor.Pairing (shortExactSheafFiberTorsor S hS (s x) (hs x))
      (shortExactSheafFiberTorsor S hS (s y) (hs y))
      (shortExactSheafFiberTorsor S hS (s (x + y)) (hs (x + y))) :=
  shortExactSheafFiberAddPairingOfClasses S hS (s x) (s y) (s (x + y))
    (hs x) (hs y) (hs (x + y)) (q x) (q y) (q (x + y))
    (hq x) (hq y) (hq (x + y)) (cl x) (cl y) (cl (x + y))
    (hcl x) (hcl y) (hcl (x + y)) (cl.map_add x y).symm

end Ladic
