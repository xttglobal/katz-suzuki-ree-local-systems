/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ComplexMapExtend

/-! Functor/extension comparison components commute with the coordinate
isomorphism at every index in the embedding image. The proof first
treats the Option index and transports its equality to a present index,
without unfolding a concrete embedding. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory Limits HomologicalComplex
variable {C D : Type*} [Category* C] [Category* D]
  [Preadditive C] [Preadditive D] [HasZeroObject C] [HasZeroObject D]
  (F : C ⥤ D) [F.Additive]
  {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}
  (K : HomologicalComplex C c)
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem mapExtendComponentIso_coordinate
    {i : Option ι} {j : ι} (h : i = some j) :
    (mapExtendComponentIso F K i).hom ≫
        (extend.XIso ((F.mapHomologicalComplex c).obj K) h).hom =
      F.map (extend.XIso K h).hom := by
  subst i
  change 𝟙 (F.obj (K.X j)) ≫ 𝟙 (F.obj (K.X j)) = F.map (𝟙 (K.X j))
  exact (Category.id_comp _).trans (F.map_id _).symm

theorem mapComplexExtendIso_coordinate
    (e : c.Embedding c') {i : ι} {i' : ι'} (h : e.f i = i') :
    (mapComplexExtendIso F K e).hom.f i' ≫
        (((F.mapHomologicalComplex c).obj K).extendXIso e h).hom =
      F.map (K.extendXIso e h).hom := by
  change (mapExtendComponentIso F K (e.r i')).hom ≫
      (extend.XIso ((F.mapHomologicalComplex c).obj K) (e.r_eq_some h)).hom =
    F.map (extend.XIso K (e.r_eq_some h)).hom
  exact mapExtendComponentIso_coordinate F K (e.r_eq_some h)

end Ladic
