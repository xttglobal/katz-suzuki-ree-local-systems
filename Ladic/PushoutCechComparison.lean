/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers

@[expose] public section
open CategoryTheory CategoryTheory.Limits
universe u v w
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- The Čech equalizer fork for an arrow, using its pushout. -/
noncomputable def pushoutCechFork {C : Type u} [Category.{v} C]
    (Q : C ⥤ Type w) {A B : C} (f : A ⟶ B) [HasPushout f f] :
    Fork (Q.map (pushout.inl f f)) (Q.map (pushout.inr f f)) :=
  Fork.ofι (Q.map f) (by simp only [← Q.map_comp, pushout.condition])

/-- Čech descent is invariant under the canonical pushout comparison
for a functor preserving that pushout. Both overlap maps are retained. -/
noncomputable def pushoutCechFork_mapIsLimitEquiv
    {C : Type u} [Category.{v} C] {D : Type*} [Category* D]
    (Q : D ⥤ Type w) (G : C ⥤ D) {A B : C} (f : A ⟶ B)
    [HasPushout f f] [HasPushout (G.map f) (G.map f)]
    [PreservesColimit (span f f) G] :
    IsLimit (pushoutCechFork (G ⋙ Q) f) ≃
      IsLimit (pushoutCechFork Q (G.map f)) := by
  let e := PreservesPushout.iso G f f
  refine Fork.isLimitEquivOfIsos _ _ (Iso.refl _) (Q.mapIso e.symm) (Iso.refl _) ?_ ?_ ?_
  · change 𝟙 _ ≫ Q.map (pushout.inl (G.map f) (G.map f)) =
      Q.map (G.map (pushout.inl f f)) ≫ Q.map e.inv
    rw [Category.id_comp, ← Q.map_comp]
    exact congrArg Q.map (PreservesPushout.inl_iso_inv G f f).symm
  · change 𝟙 _ ≫ Q.map (pushout.inr (G.map f) (G.map f)) =
      Q.map (G.map (pushout.inr f f)) ≫ Q.map e.inv
    rw [Category.id_comp, ← Q.map_comp]
    exact congrArg Q.map (PreservesPushout.inr_iso_inv G f f).symm
  · simp [pushoutCechFork]

/-- Changing the chosen source and target by a commuting arrow
isomorphism preserves the full Čech equalizer property. -/
noncomputable def pushoutCechFork_isoIsLimitEquiv
    {C : Type u} [Category.{v} C] (Q : C ⥤ Type w)
    {A B A' B' : C} (f : A ⟶ B) (f' : A' ⟶ B')
    [HasPushout f f] [HasPushout f' f']
    (eA : A ≅ A') (eB : B ≅ B') (w : eA.hom ≫ f' = f ≫ eB.hom) :
    IsLimit (pushoutCechFork Q f) ≃ IsLimit (pushoutCechFork Q f') := by
  let e := asIso (pushout.map f f f' f' eB.hom eB.hom eA.hom w.symm w.symm)
  refine Fork.isLimitEquivOfIsos _ _ (Q.mapIso eB) (Q.mapIso e) (Q.mapIso eA) ?_ ?_ ?_
  · change Q.map eB.hom ≫ Q.map (pushout.inl f' f') = Q.map (pushout.inl f f) ≫ Q.map e.hom
    rw [← Q.map_comp, ← Q.map_comp]
    congr 1
    simp [e]
  · change Q.map eB.hom ≫ Q.map (pushout.inr f' f') = Q.map (pushout.inr f f) ≫ Q.map e.hom
    rw [← Q.map_comp, ← Q.map_comp]
    congr 1
    simp [e]
  · change Q.map eA.hom ≫ Q.map f' = Q.map f ≫ Q.map eB.hom
    simpa only [← Q.map_comp] using congrArg Q.map w

end Ladic
