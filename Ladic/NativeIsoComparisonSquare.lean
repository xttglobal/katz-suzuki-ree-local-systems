/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.CategoryTheory.HomCongr

/-! Canonical comparison of a square through two chains of isomorphisms. -/
namespace Ladic
open CategoryTheory
set_option autoImplicit false
universe u v
variable {C : Type u} [Category.{v} C]

theorem nativeIsoComparisonSquare
    {A B P Q U V E F : C}
    (c : A ≅ P) (d : B ≅ Q) (r : A ≅ U) (s : B ≅ V)
    (p : E ≅ U) (q : F ≅ V) (g : A ≅ B) (h : U ≅ V)
    (square : g.hom ≫ s.hom = r.hom ≫ h.hom) :
    (c.symm ≪≫ g ≪≫ d).hom =
      (c.symm ≪≫ r ≪≫ p.symm).hom ≫
        (p ≪≫ h ≪≫ q.symm).hom ≫ (d.symm ≪≫ s ≪≫ q.symm).inv := by
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    Category.assoc, Iso.inv_hom_id_assoc]
  have hs := congrArg (fun t => c.inv ≫ t ≫ s.inv ≫ d.hom) square
  simpa only [Category.assoc, Iso.hom_inv_id_assoc] using hs
end Ladic
