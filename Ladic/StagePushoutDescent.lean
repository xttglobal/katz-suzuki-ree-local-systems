/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.StagePushoutDiagram
public import Ladic.PushoutCechFiltered
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

@[expose] public section
open CategoryTheory CategoryTheory.Limits
universe u v
namespace Ladic
set_option backward.isDefEq.respectTransparency false
variable {C : Type v} [Category.{u} C] [HasPushouts C]
  (Q : C ⥤ Type (u + 1)) [PreservesFilteredColimitsOfSize.{u, u} Q]
  {J : Type u} [SmallCategory J] [IsFiltered J] [HasColimitsOfSize.{u, u} C]

/-- Čech descent for the base changes of a stage cover gives descent for
its base change to the limiting object. -/
noncomputable def stagePushout_descent (F : J ⥤ C)
    (c : Cocone F) (hc : IsColimit c) (i : J) {A : C} (f : F.obj i ⟶ A)
    (h : ∀ j : Under i, IsLimit (pushoutCechFork Q ((stagePushoutMap F i f).app j))) :
    IsLimit (pushoutCechFork Q (pushout.inl (c.ι.app i) f)) :=
  pushoutCechFork_isLimit_of_filtered_cocones Q (stagePushoutMap F i f)
    (c.whisker (Under.forget i)) (stagePushoutCocone F i f c)
    ((Functor.Final.isColimitWhiskerEquiv (Under.forget i) c).symm hc)
    (stagePushoutCocone_isColimit F i f c hc)
    (pushout.inl (c.ι.app i) f) (stagePushoutCocone_compatibility F i f c) h

/-- The same descent at a specified base-changed cover, with its pushout
square retained instead of a chosen target. -/
noncomputable def stagePushout_descent_of_isPushout (F : J ⥤ C)
    (c : Cocone F) (hc : IsColimit c) (i : J) {A T : C} (f : F.obj i ⟶ A)
    (g : c.pt ⟶ T) (k : A ⟶ T) (hp : IsPushout (c.ι.app i) f g k)
    (h : ∀ j : Under i, IsLimit (pushoutCechFork Q ((stagePushoutMap F i f).app j))) :
    IsLimit (pushoutCechFork Q g) := by
  exact pushoutCechFork_isoIsLimitEquiv Q (pushout.inl (c.ι.app i) f) g
    (Iso.refl _) hp.isoPushout.symm
    (by simpa only [Category.id_comp, Iso.symm_hom, Iso.refl_hom] using hp.inl_isoPushout_inv.symm)
    (stagePushout_descent Q F c hc i f h)

end Ladic
