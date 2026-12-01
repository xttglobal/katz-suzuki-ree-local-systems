/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.CommAlgFilteredColimit
public import Mathlib.AlgebraicGeometry.AffineTransitionLimit

@[expose] public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- Forgetting the scalar structure preserves filtered colimits. -/
instance commAlgToRing_preservesFilteredColimits (R : Type u) [CommRing R] :
    PreservesFilteredColimits (forget₂ (CommAlgCat.{u} R) CommRingCat.{u}) where
  preserves_filtered_colimits J _ _ := by
    haveI : IsConnected J := IsFiltered.isConnected J
    let G := (commAlgCatEquivUnder (CommRingCat.of R)).functor ⋙
      Under.forget (CommRingCat.of R)
    haveI : PreservesColimitsOfShape J G := by dsimp [G]; infer_instance
    exact preservesColimitsOfShape_of_natIso
      (show G ≅ forget₂ (CommAlgCat R) CommRingCat from Iso.refl _)

/-- Relative spectrum, retaining the map to Spec(R). -/
noncomputable def commAlgSpecOver (R : Type u) [CommRing R] :
    (CommAlgCat.{u} R)ᵒᵖ ⥤ Over (Scheme.Spec.obj (.op (.of R))) :=
  (commAlgCatEquivUnder (CommRingCat.of R)).functor.op ⋙
    (Over.opEquivOpUnder (CommRingCat.of R)).inverse ⋙ Over.post Scheme.Spec

instance commAlgSpecOver_isAffine (R : Type u) [CommRing R]
    (A : (CommAlgCat.{u} R)ᵒᵖ) : IsAffine ((commAlgSpecOver R).obj A).left :=
  inferInstanceAs (IsAffine (Scheme.Spec.obj (.op (.of A.unop))))

/-- A filtered algebra colimit gives an inverse limit over Spec(R). -/
noncomputable def commAlgSpecOver_isLimit (R : Type u) [CommRing R]
    {J : Type u} [SmallCategory J] [IsFiltered J]
    {F : J ⥤ CommAlgCat.{u} R} (c : Cocone F) (hc : IsColimit c) :
    IsLimit ((commAlgSpecOver R).mapCone c.op) := by
  haveI : IsConnected Jᵒᵖ := IsCofiltered.isConnected Jᵒᵖ
  apply isLimitOfReflects (Over.forget (Scheme.Spec.obj (.op (.of R))))
  exact isLimitOfPreserves Scheme.Spec
    (isColimitOfPreserves (forget₂ (CommAlgCat R) CommRingCat) hc).op

end Ladic
