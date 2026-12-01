/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.CategoryTheory.HomCongr

/-! Matching squares are preserved by the algebraization isos. -/
noncomputable section
namespace Ladic
open CategoryTheory
set_option autoImplicit false
universe u v
variable {C : Type u} [Category.{v} C]

theorem nativeIsoConjugationMatching_iff
    {P Q S T A B D E : C}
    (a : P ≅ A) (b : Q ≅ B) (c : S ≅ D) (d : T ≅ E)
    (e : A ≅ B) (h : D ≅ E) (f : P ⟶ S) (g : Q ⟶ T) :
    f ≫ (c ≪≫ h ≪≫ d.symm).hom = (a ≪≫ e ≪≫ b.symm).hom ≫ g ↔
      (a.inv ≫ f ≫ c.hom) ≫ h.hom = e.hom ≫ (b.inv ≫ g ≫ d.hom) := by
  constructor
  · intro hf
    have ht := congrArg (fun t => a.inv ≫ t ≫ d.hom) hf
    simpa only [Iso.trans_hom, Iso.symm_hom, Category.assoc,
      Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id] using ht
  · intro hf
    have ht := congrArg (fun t => a.hom ≫ t ≫ d.inv) hf
    simpa only [Iso.trans_hom, Iso.symm_hom, Category.assoc,
      Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id] using ht
end Ladic
