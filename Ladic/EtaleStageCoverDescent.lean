/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.StagePushoutDescent
public import Ladic.EtaleStagePushouts
public import Ladic.EtaleKanFilteredCovers

@[expose] public section
open CategoryTheory CategoryTheory.Limits
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- A faithfully flat étale stage model gives descent for its specified
limiting base change, assuming descent on the classical étale R-algebras
for the presheaf extension. -/
noncomputable def etaleKan_stage_cover_descent
    (R : Type u) [CommRing R] (P : EtaleAlgebra R ⥤ Type (u + 1))
    {J : Type u} [SmallCategory J] [IsFiltered J]
    (F : J ⥤ CommAlgCat.{u} R) (hF : ∀ j, Algebra.Etale R (F.obj j))
    (c : Cocone F) (hc : IsColimit c) (i : J)
    {A T : CommAlgCat.{u} R} (f : F.obj i ⟶ A)
    (he : f.hom.toRingHom.Etale) (hf : f.hom.toRingHom.FaithfullyFlat)
    (g : c.pt ⟶ T) (k : A ⟶ T) (hp : IsPushout (c.ι.app i) f g k)
    (h : ∀ (X Y : CommAlgCat.{u} R), Algebra.Etale R X → Algebra.Etale R Y →
      ∀ q : X ⟶ Y, q.hom.toRingHom.Etale → q.hom.toRingHom.FaithfullyFlat →
        IsLimit (pushoutCechFork ((etaleAlgebraInclusion R).leftKanExtension P) q)) :
    IsLimit (pushoutCechFork ((etaleAlgebraInclusion R).leftKanExtension P) g) := by
  apply stagePushout_descent_of_isPushout _ F c hc i f g k hp
  intro j
  exact h (F.obj j.right) ((stagePushoutDiagram F i f).obj j) (hF j.right)
    (stagePushoutDiagram_etale R F i hF f he hf j) ((stagePushoutMap F i f).app j)
    (stagePushoutMap_etale_faithfullyFlat R F i f he hf j).1
    (stagePushoutMap_etale_faithfullyFlat R F i f he hf j).2

end Ladic
