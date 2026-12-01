/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.CategoryTheory.Functor.Category

/-! A clutching isomorphism and its matching equation give the same
transition through the two chosen frames. This construction works in
arbitrary categories before specializing to module sheaves. -/
namespace Ladic
open CategoryTheory
universe u₁ u₂ v₁ v₂
variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]

theorem isoClutchingFrameSquare {M N T : C}
    (p : M ≅ T) (q : N ≅ T) (a : T ≅ T) :
    (p ≪≫ a ≪≫ q.symm).hom ≫ q.hom = p.hom ≫ a.hom := by
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

theorem isoClutchingMatchingDiagram (F : C ⥤ D) {M N T : C} {X : D}
    (p : M ≅ T) (q : N ≅ T) (a : T ≅ T)
    (x : X ⟶ F.obj M) (y : X ⟶ F.obj N)
    (h : x ≫ F.map (p ≪≫ a ≪≫ q.symm).hom = y) :
    x ≫ F.map p.hom ≫ F.map a.hom = y ≫ F.map q.hom := by
  have hs : F.map (p ≪≫ a ≪≫ q.symm).hom ≫ F.map q.hom =
      F.map p.hom ≫ F.map a.hom :=
    (F.map_comp _ _).symm.trans
      ((congrArg F.map (isoClutchingFrameSquare p q a)).trans (F.map_comp _ _))
  calc
    x ≫ F.map p.hom ≫ F.map a.hom =
        x ≫ (F.map (p ≪≫ a ≪≫ q.symm).hom ≫ F.map q.hom) := congrArg (fun t => x ≫ t) hs.symm
    _ = (x ≫ F.map (p ≪≫ a ≪≫ q.symm).hom) ≫ F.map q.hom := (Category.assoc _ _ _).symm
    _ = y ≫ F.map q.hom := congrArg (fun t => t ≫ F.map q.hom) h

end Ladic
