/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.CommAlgBaseChange
public import Ladic.CommAlgFilteredColimit

@[expose] public section
open CategoryTheory CategoryTheory.Limits
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- Forgetting scalars preserves connected colimits, including
the pushouts used for Čech overlaps. -/
instance commAlgToRing_preservesConnectedColimits (R : Type u) [CommRing R]
    (J : Type*) [Category* J] [IsConnected J] :
    PreservesColimitsOfShape J (forget₂ (CommAlgCat.{u} R) CommRingCat.{u}) := by
  let G := (commAlgCatEquivUnder (CommRingCat.of R)).functor ⋙
    Under.forget (CommRingCat.of R)
  haveI : PreservesColimitsOfShape J G := by dsimp [G]; infer_instance
  exact preservesColimitsOfShape_of_natIso
    (show G ≅ forget₂ (CommAlgCat R) CommRingCat from Iso.refl _)

/-- Restriction of scalars preserves connected colimits. -/
instance commAlgRestrict_preservesConnectedColimits (R B : Type u)
    [CommRing R] [CommRing B] [Algebra R B]
    (J : Type*) [Category* J] [IsConnected J] :
    PreservesColimitsOfShape J (commAlgRestrict R B) := by
  let U := forget₂ (CommAlgCat R) CommRingCat
  let G := (commAlgCatEquivUnder (CommRingCat.of R)).functor ⋙
    Under.forget (CommRingCat.of R)
  haveI : ReflectsColimitsOfShape J G := by dsimp [G]; infer_instance
  haveI : ReflectsColimitsOfShape J U :=
    reflectsColimitsOfShape_of_natIso (show G ≅ U from Iso.refl _)
  haveI : PreservesColimitsOfShape J (commAlgRestrict R B ⋙ U) :=
    preservesColimitsOfShape_of_natIso
      (show forget₂ (CommAlgCat B) CommRingCat ≅ commAlgRestrict R B ⋙ U from Iso.refl _)
  exact preservesColimitsOfShape_of_reflects_of_preserves (commAlgRestrict R B) U

end Ladic
