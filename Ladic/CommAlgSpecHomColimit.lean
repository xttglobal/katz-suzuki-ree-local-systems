/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.CommAlgSpecLimit

@[expose] public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- Maps from a filtered algebra limit to a locally finitely presented
scheme form the filtered colimit of maps from the stages. The colimit is
in types, and all maps retain their scalar compatibility. -/
noncomputable def commAlgSpecHom_isColimit (R : Type u) [CommRing R]
    {J : Type u} [SmallCategory J] [IsFiltered J]
    {F : J ⥤ CommAlgCat.{u} R} (c : Cocone F) (hc : IsColimit c)
    (X : Over (Scheme.Spec.obj (.op (.of R)))) [LocallyOfFinitePresentation X.hom] :
    IsColimit ((yoneda.obj X).mapCocone ((commAlgSpecOver R).mapCone c.op).op) := by
  let D := F.op ⋙ commAlgSpecOver R
  haveI (i : Jᵒᵖ) : IsAffine (D.obj i).left :=
    commAlgSpecOver_isAffine R (F.op.obj i)
  haveI {i j : Jᵒᵖ} (f : i ⟶ j) : IsAffineHom (D.map f).left := by
    infer_instance
  haveI : PreservesColimit D.op (yoneda.obj X) := Scheme.preservesColimit_yoneda D X
  exact isColimitOfPreserves (yoneda.obj X) (commAlgSpecOver_isLimit R c hc).op

end Ladic
