/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.CommAlgConnectedColimits

@[expose] public section
open CategoryTheory CategoryTheory.Limits
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- A connected colimit of R-algebras can be checked on the
underlying rings, retaining the specified scalar maps. -/
instance commAlgToRing_reflectsConnectedColimits (R : Type u) [CommRing R]
    (J : Type*) [Category* J] [IsConnected J] :
    ReflectsColimitsOfShape J (forget₂ (CommAlgCat.{u} R) CommRingCat.{u}) := by
  let G := (commAlgCatEquivUnder (CommRingCat.of R)).functor ⋙
    Under.forget (CommRingCat.of R)
  haveI : ReflectsColimitsOfShape J G := by dsimp [G]; infer_instance
  exact reflectsColimitsOfShape_of_natIso
    (show G ≅ forget₂ (CommAlgCat R) CommRingCat from Iso.refl _)

end Ladic
