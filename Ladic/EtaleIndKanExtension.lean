/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.EtaleKanIndAlgebraSheaf
public import Mathlib.CategoryTheory.Limits.Final

@[expose] public section
open CategoryTheory CategoryTheory.Limits
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- The inclusion of étale algebras among ind-étale algebras. -/
noncomputable def etaleToIndEtale (R : Type u) [CommRing R] :
    EtaleAlgebra R ⥤ IndEtaleAlgebra R :=
  ObjectProperty.ιOfLE (fun A h => by
    haveI := h
    exact etale_isIndEtale R A)

/-- The ambient Kan unit, restricted to its ind-étale target. -/
noncomputable def etaleIndKanUnit (R : Type u) [CommRing R]
    (P : EtaleAlgebra R ⥤ Type (u + 1)) :
    P ⟶ etaleToIndEtale R ⋙ indEtaleAlgebraInclusion R ⋙
      (etaleAlgebraInclusion R).leftKanExtension P :=
  (etaleAlgebraInclusion R).leftKanExtensionUnit P

/-- Full faithfulness of the algebra inclusion identifies the
neighborhood categories, so the restricted extension is pointwise Kan. -/
noncomputable def etaleIndKan_isPointwise (R : Type u) [CommRing R]
    (P : EtaleAlgebra R ⥤ Type (u + 1)) :
    (Functor.LeftExtension.mk _ (etaleIndKanUnit R P)).IsPointwiseLeftKanExtension := by
  haveI : (indEtaleAlgebraInclusion R).Full := by
    unfold indEtaleAlgebraInclusion
    infer_instance
  haveI : (indEtaleAlgebraInclusion R).Faithful := by
    unfold indEtaleAlgebraInclusion
    infer_instance
  intro B
  let F := CostructuredArrow.post (etaleToIndEtale R) (indEtaleAlgebraInclusion R) B
  have h := Functor.isPointwiseLeftKanExtensionLeftKanExtensionUnit
    (etaleAlgebraInclusion R) P B.obj
  exact (Functor.Final.isColimitWhiskerEquiv F _).symm h

/-- The restricted extension has the full Kan universal property. -/
instance etaleIndKan_isLeftKanExtension (R : Type u) [CommRing R]
    (P : EtaleAlgebra R ⥤ Type (u + 1)) :
    (indEtaleAlgebraInclusion R ⋙ (etaleAlgebraInclusion R).leftKanExtension P).IsLeftKanExtension
      (etaleIndKanUnit R P) := (etaleIndKan_isPointwise R P).isLeftKanExtension

end Ladic
