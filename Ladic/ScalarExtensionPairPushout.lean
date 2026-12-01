/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ScalarExtensionPushout

@[expose] public section
open CategoryTheory CategoryTheory.Limits
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- Distinct scalar extensions have their iterated tensor extension as
overlap, by pasting scalar pushouts. -/
theorem commAlgScalarUnit_pair_isPushout (R B C : Type u)
    [CommRing R] [CommRing B] [CommRing C] [Algebra R B] [Algebra R C]
    (A : CommAlgCat.{u} R) :
    IsPushout ((commAlgBaseChangeAdjunction R B).unit.app A)
      ((commAlgBaseChangeAdjunction R C).unit.app A)
      ((commAlgBaseChangeAdjunction R C).unit.app
        ((commAlgBaseChange R B ⋙ commAlgRestrict R B).obj A))
      ((commAlgBaseChange R C ⋙ commAlgRestrict R C).map
        ((commAlgBaseChangeAdjunction R B).unit.app A)) := by
  let K := commAlgBaseChange R C ⋙ commAlgRestrict R C
  let η := (commAlgBaseChangeAdjunction R C).unit
  let f := (commAlgBaseChangeAdjunction R B).unit.app A
  have ht := commAlgUnit_comp R f
  have hl : commAlgScalarLeft R C A ≫ K.map f =
      commAlgScalarLeft R C ((commAlgBaseChange R B ⋙ commAlgRestrict R B).obj A) := by
    ext x
    rfl
  have hp := commAlgScalarUnit_isPushout R C
    ((commAlgBaseChange R B ⋙ commAlgRestrict R B).obj A)
  rw [← ht, ← hl] at hp
  exact hp.of_left (η.naturality f) (commAlgScalarUnit_isPushout R C A)

end Ladic
