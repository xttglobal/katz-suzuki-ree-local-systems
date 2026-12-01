/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.PresheafUniverse
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Generator
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits

@[expose] public section

/-! Separators for module presheaves and sheaves in a universe containing the site. -/
open CategoryTheory Limits
universe u v w u' v'
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace Ladic

theorem separator_leftAdjoint {C : Type u} [Category.{v} C]
    {D : Type u'} [Category.{v'} D] {L : C ⥤ D} {R : D ⥤ C}
    (adj : L ⊣ R) [R.Faithful] {G : C} (hG : IsSeparator G) :
    IsSeparator (L.obj G) := by
  rw [isSeparator_def]
  intro X Y f g h
  apply R.map_injective
  apply hG.def
  intro a
  apply (adj.homEquiv G Y).symm.injective
  simpa only [← adj.homEquiv_naturality_right_symm] using
    h ((adj.homEquiv G X).symm a)

variable {C : Type u} [Category.{v} C]

theorem modulePresheaf_hasSeparator (R : Cᵒᵖ ⥤ RingCat.{max u v w}) :
    HasSeparator (PresheafOfModules.{max u v w} R) := by
  let e := modulePresheafAsSmall.{u,v,max u v w,max u v w} R
  let R' := (AsSmall.down : AsSmall.{max u v w} C ⥤ C).op ⋙ R
  letI : HasSeparator (PresheafOfModules.{max u v w} R') :=
    ⟨⟨_, (PresheafOfModules.freeYoneda.isSeparating R').isSeparator_coproduct⟩⟩
  exact HasSeparator.of_equivalence e.symm

theorem moduleSheaf_hasSeparator {J : GrothendieckTopology C}
    (R : Sheaf J RingCat.{max u v w})
    [HasSheafify J Ab.{max u v w}] [J.WEqualsLocallyBijective Ab.{max u v w}] :
    HasSeparator (SheafOfModules.{max u v w} R) := by
  letI := modulePresheaf_hasSeparator R.obj
  let adj := PresheafOfModules.sheafificationAdjunction.{max u v w} (𝟙 R.obj)
  exact ⟨⟨_, separator_leftAdjoint adj
    (isSeparator_separator (PresheafOfModules.{max u v w} R.obj))⟩⟩
end Ladic
