/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Equivalence

/-! A commuting square of right adjoints and category equivalences detects
invertibility of the original counit. The proof uses the composite
adjunctions and uniqueness of left adjoints. -/
noncomputable section
namespace Ladic
open CategoryTheory
universe u₁ v₁ u₂ v₂ u₃ v₃ u₄ v₄
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem adjunctionCounit_isIso_of_equivalenceSquare
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    {C' : Type u₃} [Category.{v₃} C'] {D' : Type u₄} [Category.{v₄} D']
    (e : C ≌ C') (f : D ≌ D')
    {L : C ⥤ D} {R : D ⥤ C} (a : L ⊣ R)
    {L' : C' ⥤ D'} {R' : D' ⥤ C'} (b : L' ⊣ R')
    (r : R ⋙ e.functor ≅ f.functor ⋙ R') (N : D)
    [IsIso (b.counit.app (f.functor.obj N))] : IsIso (a.counit.app N) := by
  let ae := e.symm.toAdjunction
  let af := f.symm.toAdjunction
  let d := (ae.comp a).ofNatIsoRight r
  let c := b.comp af
  haveI hae (Y : C) : IsIso (ae.counit.app Y) := by
    change IsIso (e.unitIso.inv.app Y)
    infer_instance
  haveI haf (Y : D) : IsIso (af.counit.app Y) := by
    change IsIso (f.unitIso.inv.app Y)
    infer_instance
  haveI hb : IsIso (b.counit.app (f.symm.inverse.obj N)) := by
    change IsIso (b.counit.app (f.functor.obj N))
    infer_instance
  have hc : IsIso (c.counit.app N) := by
    dsimp only [c]
    rw [Adjunction.comp_counit_app]
    infer_instance
  letI := hc
  have hd : IsIso (d.counit.app N) := by
    rw [← Adjunction.leftAdjointUniq_hom_app_counit d c N]
    infer_instance
  change IsIso ((e.inverse ⋙ L).map (r.inv.app N) ≫
    (ae.comp a).counit.app N) at hd
  have ha : IsIso ((ae.comp a).counit.app N) :=
    (isIso_comp_left_iff _ _).mp hd
  rw [Adjunction.comp_counit_app] at ha
  exact (isIso_comp_left_iff _ _).mp ha

end Ladic
