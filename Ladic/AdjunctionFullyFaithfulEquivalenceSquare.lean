/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Equivalence
import Mathlib.CategoryTheory.Whiskering

/-! Full faithfulness of a left adjoint is invariant under a
right-adjoint square with equivalences on its vertical sides. -/
noncomputable section
namespace Ladic
open CategoryTheory
universe u₁ v₁ u₂ v₂ u₃ v₃ u₄ v₄
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

def adjunctionLeftFullyFaithful_of_equivalenceSquare
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {C' : Type u₃} [Category.{v₃} C'] {D' : Type u₄} [Category.{v₄} D']
    (e : C ≌ C') (f : D ≌ D')
    {L : C ⥤ D} {R : D ⥤ C} (a : L ⊣ R)
    {L' : C' ⥤ D'} {R' : D' ⥤ C'} (b : L' ⊣ R')
    [L'.Full] [L'.Faithful]
    (r : R ⋙ e.functor ≅ f.functor ⋙ R') : L.FullyFaithful := by
  let d := (e.symm.toAdjunction.comp a).ofNatIsoRight r
  let c := b.comp f.symm.toAdjunction
  let i : e.inverse ⋙ L ≅ L' ⋙ f.inverse := Adjunction.leftAdjointUniq d c
  let j : L ≅ e.functor ⋙ (L' ⋙ f.inverse) :=
    (Functor.leftUnitor L).symm ≪≫ Functor.isoWhiskerRight e.unitIso L ≪≫
      Functor.associator e.functor e.inverse L ≪≫ Functor.isoWhiskerLeft e.functor i
  exact (e.fullyFaithfulFunctor.comp
    ((Functor.FullyFaithful.ofFullyFaithful L').comp f.fullyFaithfulInverse)).ofIso j.symm

end Ladic
