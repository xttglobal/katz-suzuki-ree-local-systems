/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.CompactLeftKanColimit
public import Ladic.EtalePresentationKanFormula

@[expose] public section
open CategoryTheory CategoryTheory.Limits
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- The affine étale presheaf extension preserves filtered colimit
cocones of arbitrary commutative R-algebras. -/
noncomputable def etaleKan_isColimit (R : Type u) [CommRing R]
    (P : EtaleAlgebra R ⥤ Type (u + 1))
    {J : Type u} [SmallCategory J] [IsFiltered J]
    {F : J ⥤ CommAlgCat.{u} R} (c : Cocone F) (hc : IsColimit c) :
    IsColimit (((etaleAlgebraInclusion R).leftKanExtension P).mapCocone c) := by
  haveI (N : EtaleAlgebra R) : IsFinitelyPresentable.{u}
      ((etaleAlgebraInclusion R).obj N) := commAlg_isFinitelyPresentable R N.obj
  exact pointwiseLeftKan_isColimit_of_finitelyPresentable
    (etaleAlgebraInclusion R) P _ ((etaleAlgebraInclusion R).leftKanExtensionUnit P)
    (Functor.isPointwiseLeftKanExtensionLeftKanExtensionUnit _ _) c hc

instance etaleKan_preservesFilteredColimits (R : Type u) [CommRing R]
    (P : EtaleAlgebra R ⥤ Type (u + 1)) :
    PreservesFilteredColimitsOfSize.{u, u} ((etaleAlgebraInclusion R).leftKanExtension P) where
  preserves_filtered_colimits J _ _ :=
    { preservesColimit := { preserves := fun hc => ⟨etaleKan_isColimit R P _ hc⟩ } }

/-- Canonical filtered-colimit comparison for the étale presheaf
extension, with no ind-étale restriction on the diagram. -/
noncomputable def etaleKanFilteredColimitIso (R : Type u) [CommRing R]
    (P : EtaleAlgebra R ⥤ Type (u + 1))
    {J : Type u} [SmallCategory J] [IsFiltered J] (F : J ⥤ CommAlgCat.{u} R) :
    ((etaleAlgebraInclusion R).leftKanExtension P).obj (colimit F) ≅
      colimit (F ⋙ (etaleAlgebraInclusion R).leftKanExtension P) :=
  preservesColimitIso _ F

end Ladic
