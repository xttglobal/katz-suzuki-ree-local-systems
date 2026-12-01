/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.CategoryTheory.Limits.Shapes.Products

/-! Composition of two coproduct cofans with a constant inner family. -/
@[expose] public noncomputable section
namespace Ladic
open CategoryTheory Limits
universe u v w z
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {C : Type u} [Category.{v} C] {I : Type w} {J : Type z} {A B : C}

def cofanProductCompositeIsColimit (c : Cofan (fun _ : I => A)) (hc : IsColimit c)
    (d : J → (B ⟶ A)) (hd : IsColimit (Cofan.mk A d)) :
    IsColimit (Cofan.mk c.pt (fun ij : I × J => d ij.2 ≫ c.inj ij.1)) := by
  refine Cofan.IsColimit.mk _
    (fun t => Cofan.IsColimit.desc hc
      (fun i => Cofan.IsColimit.desc hd (fun j => t.inj (i, j)))) ?_ ?_
  · intro t ij
    exact (Category.assoc (d ij.2) (c.inj ij.1) _).trans
      ((congrArg (fun k => d ij.2 ≫ k)
        (Cofan.IsColimit.fac hc
          (fun i => Cofan.IsColimit.desc hd (fun j => t.inj (i, j))) ij.1)).trans
        (Cofan.IsColimit.fac hd (fun j => t.inj (ij.1, j)) ij.2))
  · intro t m hm
    apply Cofan.IsColimit.hom_ext hc
    intro i
    calc
      c.inj i ≫ m = Cofan.IsColimit.desc hd (fun j => t.inj (i, j)) := by
        apply Cofan.IsColimit.hom_ext hd
        intro j
        exact (Category.assoc (d j) (c.inj i) m).symm.trans
          ((hm (i, j)).trans (Cofan.IsColimit.fac hd (fun j => t.inj (i, j)) j).symm)
      _ = _ := (Cofan.IsColimit.fac hc
        (fun i => Cofan.IsColimit.desc hd (fun j => t.inj (i, j))) i).symm

end Ladic
