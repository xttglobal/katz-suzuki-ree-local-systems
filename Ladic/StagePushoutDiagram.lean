/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.CategoryTheory.Filtered.Final
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
public import Mathlib.CategoryTheory.Adjunction.Limits

@[expose] public section
open CategoryTheory CategoryTheory.Limits
universe u v
namespace Ladic
set_option backward.isDefEq.respectTransparency false
variable {C : Type v} [Category.{u} C] [HasPushouts C]
  {J : Type u} [SmallCategory J] (F : J ⥤ C) (i : J)
  {A : C} (f : F.obj i ⟶ A)

/-- Base-change a fixed stage map along every arrow out of that stage. -/
noncomputable def stagePushoutDiagram : Under i ⥤ C :=
  Under.post F ⋙ Under.pushout f ⋙ Under.forget A

/-- The base-change maps from the tail of the base diagram. -/
noncomputable def stagePushoutMap : Under.forget i ⋙ F ⟶ stagePushoutDiagram F i f where
  app j := pushout.inl (F.map j.hom) f
  naturality := by
    intro j k h
    change F.map h.right ≫ pushout.inl (F.map k.hom) f =
      pushout.inl (F.map j.hom) f ≫
        pushout.desc (F.map h.right ≫ pushout.inl (F.map k.hom) f) (pushout.inr (F.map k.hom) f) _
    simp

/-- The pushed-out tail cocone has the pushout of the limiting structure
map and the fixed stage map as its point. -/
noncomputable def stagePushoutCocone (c : Cocone F) :
    Cocone (stagePushoutDiagram F i f) :=
  (Under.pushout f ⋙ Under.forget A).mapCocone (c.underPost i)

noncomputable def stagePushoutCocone_isColimit [IsFiltered J]
    (c : Cocone F) (hc : IsColimit c) :
    IsColimit (stagePushoutCocone F i f c) := by
  haveI : IsConnected (Under i) := IsFiltered.isConnected (Under i)
  exact isColimitOfPreserves (Under.pushout f ⋙ Under.forget A) (hc.underPost i)

/-- The stage covering maps commute with their colimit map. -/
theorem stagePushoutCocone_compatibility (c : Cocone F) (j : Under i) :
    (c.whisker (Under.forget i)).ι.app j ≫ pushout.inl (c.ι.app i) f =
      (stagePushoutMap F i f).app j ≫ (stagePushoutCocone F i f c).ι.app j := by
  change c.ι.app j.right ≫ pushout.inl (c.ι.app i) f =
    pushout.inl (F.map j.hom) f ≫
      pushout.desc (c.ι.app j.right ≫ pushout.inl (c.ι.app i) f) (pushout.inr (c.ι.app i) f) _
  simp

end Ladic
