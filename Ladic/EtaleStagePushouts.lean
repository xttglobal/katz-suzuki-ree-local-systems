/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.StagePushoutDiagram
public import Ladic.CommAlgConnectedColimits
public import Mathlib.RingTheory.RingHom.Etale
public import Mathlib.RingTheory.RingHom.FaithfullyFlat

@[expose] public section
open CategoryTheory CategoryTheory.Limits
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- Every stage base change of a faithfully flat étale map remains
faithfully flat and étale, on the categorical algebra maps. -/
theorem stagePushoutMap_etale_faithfullyFlat (R : Type u) [CommRing R]
    {J : Type u} [SmallCategory J] (F : J ⥤ CommAlgCat.{u} R) (i : J)
    {A : CommAlgCat.{u} R} (f : F.obj i ⟶ A)
    (he : f.hom.toRingHom.Etale) (hf : f.hom.toRingHom.FaithfullyFlat)
    (j : Under i) :
    ((stagePushoutMap F i f).app j).hom.toRingHom.Etale ∧
      ((stagePushoutMap F i f).app j).hom.toRingHom.FaithfullyFlat := by
  let U := forget₂ (CommAlgCat R) CommRingCat
  have hp := U.map_isPushout (IsPushout.of_hasPushout (F.map j.hom) f)
  haveI : (RingHom.toMorphismProperty @RingHom.Etale).IsStableUnderCobaseChange :=
    RingHom.isStableUnderCobaseChange_toMorphismProperty_iff.mpr RingHom.Etale.isStableUnderBaseChange
  haveI : (RingHom.toMorphismProperty @RingHom.FaithfullyFlat).IsStableUnderCobaseChange :=
    RingHom.isStableUnderCobaseChange_toMorphismProperty_iff.mpr
      RingHom.FaithfullyFlat.isStableUnderBaseChange
  exact ⟨MorphismProperty.of_isPushout (P := RingHom.toMorphismProperty @RingHom.Etale) hp he,
    MorphismProperty.of_isPushout (P := RingHom.toMorphismProperty @RingHom.FaithfullyFlat) hp hf⟩

/-- If the base presentation is étale over R, so is every algebra
in the base-changed covering diagram. -/
theorem stagePushoutDiagram_etale (R : Type u) [CommRing R]
    {J : Type u} [SmallCategory J] (F : J ⥤ CommAlgCat.{u} R) (i : J)
    (hF : ∀ j, Algebra.Etale R (F.obj j))
    {A : CommAlgCat.{u} R} (f : F.obj i ⟶ A)
    (he : f.hom.toRingHom.Etale) (hf : f.hom.toRingHom.FaithfullyFlat)
    (j : Under i) : Algebra.Etale R ((stagePushoutDiagram F i f).obj j) := by
  have ht := (stagePushoutMap_etale_faithfullyFlat R F i f he hf j).1
  have hh := RingHom.Etale.stableUnderComposition
    (algebraMap R (F.obj j.right)) ((stagePushoutMap F i f).app j).hom.toRingHom
    (RingHom.etale_algebraMap.mpr (hF j.right)) ht
  rw [AlgHom.toRingHom_eq_coe, AlgHom.comp_algebraMap] at hh
  exact RingHom.etale_algebraMap.mp hh

end Ladic
