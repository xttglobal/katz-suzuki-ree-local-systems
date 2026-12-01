/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.PushoutCechComparison
public import Ladic.CommAlgConnectedColimits
public import Ladic.TensorCechFiltered
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

@[expose] public section
open CategoryTheory CategoryTheory.Limits
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- The tensor Čech fork agrees with the categorical pushout Čech fork,
including both overlap maps. -/
noncomputable def tensorCechFork_pushoutIsLimitEquiv
    (B : Type u) [CommRing B] (Q : CommAlgCat.{u} B ⥤ Type (u + 1))
    (A : CommAlgCat.{u} B) :
    IsLimit (tensorCechFork B Q A) ≃ IsLimit (pushoutCechFork Q (commAlgUnit B A)) := by
  have hp : IsPushout (commAlgUnit B A) (commAlgUnit B A)
      ((tensorSquareLeft B).app A) ((tensorSquareRight B).app A) :=
    IsPushout.of_isColimit (isPushoutOfIsInitialIsCoproduct _ _ _ _
      CommAlgCat.isInitialSelf (CommAlgCat.binaryCofanIsColimit A A))
  let e := hp.isoPushout
  refine Fork.isLimitEquivOfIsos _ _ (Iso.refl _) (Q.mapIso e) (Iso.refl _) ?_ ?_ ?_
  · change 𝟙 _ ≫ Q.map (pushout.inl _ _) = Q.map ((tensorSquareLeft B).app A) ≫ Q.map e.hom
    rw [Category.id_comp, ← Q.map_comp]
    exact congrArg Q.map hp.inl_isoPushout_hom.symm
  · change 𝟙 _ ≫ Q.map (pushout.inr _ _) = Q.map ((tensorSquareRight B).app A) ≫ Q.map e.hom
    rw [Category.id_comp, ← Q.map_comp]
    exact congrArg Q.map hp.inr_isoPushout_hom.symm
  · simp [tensorCechFork, pushoutCechFork]

/-- Tensor descent over B can be used directly with a pushout
covering arrow over R after restricting algebra scalars. -/
noncomputable def tensorCechFork_restrictIsLimitEquiv
    (R B : Type u) [CommRing R] [CommRing B] [Algebra R B]
    (Q : CommAlgCat.{u} R ⥤ Type (u + 1)) (A : CommAlgCat.{u} B) :
    IsLimit (tensorCechFork B (commAlgRestrict R B ⋙ Q) A) ≃
      IsLimit (pushoutCechFork Q ((commAlgRestrict R B).map (commAlgUnit B A))) :=
  (tensorCechFork_pushoutIsLimitEquiv B _ A).trans
    (pushoutCechFork_mapIsLimitEquiv Q (commAlgRestrict R B) (commAlgUnit B A))

end Ladic
