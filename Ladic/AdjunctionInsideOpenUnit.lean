/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.CategoryTheory.Adjunction.Basic

/-! Restrict a composite adjunction unit to the first left adjoint and
then apply its counit. The result is exactly the second unit. -/

@[expose] public section
namespace Ladic
open CategoryTheory
universe u v u' v' u'' v''
variable {C : Type u} [Category.{v} C]
  {D : Type u'} [Category.{v'} D] {E : Type u''} [Category.{v''} E]
  {F : C ⥤ D} {R : D ⥤ C} {P : D ⥤ E} {Q : E ⥤ D}

theorem adjunctionInsideOpen_unit
    (a : F ⊣ R) (b : P ⊣ Q) (M : C) :
    F.map (a.unit.app M ≫ R.map (b.unit.app (F.obj M))) ≫
        a.counit.app (Q.obj (P.obj (F.obj M))) = b.unit.app (F.obj M) := by
  let t : F.obj M ⟶ Q.obj (P.obj (F.obj M)) := b.unit.app (F.obj M)
  let u : M ⟶ R.obj (F.obj M) := a.unit.app M
  change F.map (a.unit.app M ≫ R.map t) ≫ a.counit.app _ = t
  have ht : F.map (R.map t) ≫ a.counit.app (Q.obj (P.obj (F.obj M))) =
      a.counit.app (F.obj M) ≫ t := a.counit_naturality t
  have htri : F.map u ≫ a.counit.app (F.obj M) = 𝟙 (F.obj M) :=
    a.left_triangle_components M
  calc
    _ = F.map u ≫ (F.map (R.map t) ≫
        a.counit.app (Q.obj (P.obj (F.obj M)))) := by
      rw [F.map_comp, Category.assoc]
      rfl
    _ = F.map u ≫ (a.counit.app (F.obj M) ≫ t) :=
      congrArg (fun q => F.map u ≫ q) ht
    _ = (F.map u ≫ a.counit.app (F.obj M)) ≫ t :=
      (Category.assoc _ _ _).symm
    _ = t := by
      rw [htri]
      exact Category.id_comp t

end Ladic
