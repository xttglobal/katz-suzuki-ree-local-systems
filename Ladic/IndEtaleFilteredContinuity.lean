/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.EtalePresentationContinuity

@[expose] public section
open CategoryTheory CategoryTheory.Limits
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- The canonical étale presentation formula implies preservation of
every small filtered algebra colimit inside ind-étale algebras. -/
noncomputable def EtalePresentationContinuous.isColimit (R : Type u) [CommRing R]
    (P : IndEtaleAlgebra R ⥤ Type (u + 1)) (h : EtalePresentationContinuous R P)
    {J : Type u} [SmallCategory J] [IsFiltered J]
    {F : J ⥤ IndEtaleAlgebra R} (c : Cocone F)
    (hc : IsColimit ((indEtaleAlgebraInclusion R).mapCocone c)) :
    IsColimit (P.mapCocone c) := by
  let I := indEtaleAlgebraInclusion R
  let H := etaleToIndEtale R
  let Q := I ⋙ (etaleAlgebraInclusion R).leftKanExtension (H ⋙ P)
  let β := Q.descOfIsLeftKanExtension (etaleIndKanUnit R (H ⋙ P)) P (𝟙 _)
  haveI : IsIso β := etaleKan_desc_isIso_of_presentationContinuous R P h
  haveI : I.Full := by unfold I indEtaleAlgebraInclusion; infer_instance
  haveI : I.Faithful := by unfold I indEtaleAlgebraInclusion; infer_instance
  have hc' := isColimitOfReflects I hc
  haveI : PreservesColimit F Q := preservesColimit_of_preserves_colimit_cocone hc'
    (etaleKan_isColimit R (H ⋙ P) _ hc)
  haveI : PreservesColimit F P := preservesColimit_of_natIso F (asIso β)
  exact isColimitOfPreserves P hc'

end Ladic
