/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.CategoryTheory.Limits.Shapes.Products

/-! Coproduct universality survives component and apex isomorphisms. -/
@[expose] public noncomputable section
namespace Ladic
open CategoryTheory Limits
universe u v w
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {C : Type u} [Category.{v} C] {I : Type w} {F : I → C}

def cofanIsoTransportIsColimit (c : Cofan F) (hc : IsColimit c)
    (d : Cofan F) (e : d.pt ≅ c.pt) (s : ∀ i, F i ≅ F i)
    (h : ∀ i, d.inj i ≫ e.hom = (s i).hom ≫ c.inj i) : IsColimit d := by
  refine Cofan.IsColimit.mk d
    (fun t => e.hom ≫ Cofan.IsColimit.desc hc (fun i => (s i).inv ≫ t.inj i)) ?_ ?_
  · intro t i
    calc
      _ = (d.inj i ≫ e.hom) ≫ Cofan.IsColimit.desc hc _ := (Category.assoc _ _ _).symm
      _ = ((s i).hom ≫ c.inj i) ≫ Cofan.IsColimit.desc hc _ :=
        congrArg (fun k => k ≫ Cofan.IsColimit.desc hc _) (h i)
      _ = (s i).hom ≫ ((s i).inv ≫ t.inj i) := by
        rw [Category.assoc, Cofan.IsColimit.fac]
      _ = t.inj i := by simp
  · intro t m hm
    have he : e.inv ≫ m = Cofan.IsColimit.desc hc (fun i => (s i).inv ≫ t.inj i) := by
      apply Cofan.IsColimit.hom_ext hc
      intro i
      have hi : c.inj i ≫ e.inv = (s i).inv ≫ d.inj i := by
        apply (cancel_mono e.hom).mp
        simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, h,
          Iso.inv_hom_id_assoc]
      calc
        _ = (c.inj i ≫ e.inv) ≫ m := (Category.assoc _ _ _).symm
        _ = ((s i).inv ≫ d.inj i) ≫ m := congrArg (fun k => k ≫ m) hi
        _ = (s i).inv ≫ t.inj i := by rw [Category.assoc, hm i]
        _ = _ := (Cofan.IsColimit.fac hc (fun j => (s j).inv ≫ t.inj j) i).symm
    apply (cancel_epi e.inv).mp
    exact he.trans (by simp)

end Ladic
