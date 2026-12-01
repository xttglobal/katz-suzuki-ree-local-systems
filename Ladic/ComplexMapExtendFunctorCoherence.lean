/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ComplexExtendNaturality

/-! The extension comparison is natural in additive functor
transformations and respects composition of functors. The proofs use its
zero/present-index components. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory Limits HomologicalComplex
open scoped ZeroObject
universe u u' u'' v
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
  {D : Type u'} [Category.{v} D] [Preadditive D] [HasZeroObject D]
  {E : Type u''} [Category.{v} E] [Preadditive E] [HasZeroObject E]
  {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

private theorem mapExtendComponentIso_functor_naturality
    {F G : C ⥤ D} [F.Additive] [G.Additive] (α : F ⟶ G)
    (K : HomologicalComplex C c) (i : Option ι) :
    α.app (extend.X K i) ≫ (mapExtendComponentIso G K i).hom =
      (mapExtendComponentIso F K i).hom ≫
        extend.mapX ((α.mapHomologicalComplex c).app K) i := by
  cases i with
  | none => exact (isZero_zero D).eq_of_tgt _ _
  | some i =>
    change α.app (K.X i) ≫ 𝟙 _ = 𝟙 _ ≫ α.app (K.X i)
    rw [Category.comp_id, Category.id_comp]

theorem mapComplexExtendIso_functor_naturality
    {F G : C ⥤ D} [F.Additive] [G.Additive] (α : F ⟶ G)
    (K : HomologicalComplex C c) (e : c.Embedding c') :
    (α.mapHomologicalComplex c').app (K.extend e) ≫
        (mapComplexExtendIso G K e).hom =
      (mapComplexExtendIso F K e).hom ≫
        extendMap ((α.mapHomologicalComplex c).app K) e := by
  ext i
  exact mapExtendComponentIso_functor_naturality α K (e.r i)

private theorem mapExtendComponentIso_comp
    (F : C ⥤ D) [F.Additive] (G : D ⥤ E) [G.Additive]
    (K : HomologicalComplex C c) (i : Option ι) :
    (mapExtendComponentIso (F ⋙ G) K i).hom =
      G.map (mapExtendComponentIso F K i).hom ≫
        (mapExtendComponentIso G ((F.mapHomologicalComplex c).obj K) i).hom := by
  cases i with
  | none => exact (isZero_zero E).eq_of_tgt _ _
  | some i =>
    change 𝟙 (G.obj (F.obj (K.X i))) = G.map (𝟙 (F.obj (K.X i))) ≫ 𝟙 _
    rw [G.map_id, Category.comp_id]

theorem mapComplexExtendIso_comp
    (F : C ⥤ D) [F.Additive] (G : D ⥤ E) [G.Additive]
    (K : HomologicalComplex C c) (e : c.Embedding c') :
    (mapComplexExtendIso (F ⋙ G) K e).hom =
      (G.mapHomologicalComplex c').map (mapComplexExtendIso F K e).hom ≫
        (mapComplexExtendIso G ((F.mapHomologicalComplex c).obj K) e).hom := by
  ext i
  exact mapExtendComponentIso_comp F G K (e.r i)

end Ladic
