/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.EtaleFiniteStagePushout
public import Ladic.EtaleStageCoverDescent
public import Ladic.IndEtale

@[expose] public section
open CategoryTheory CategoryTheory.Limits
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- Faithfully flat étale covering descent for an algebra presentation
reduces to descent on its classical étale R-stages. -/
noncomputable def etaleKan_etale_cover_isLimit
    (R : Type u) [CommRing R] (P : EtaleAlgebra R ⥤ Type (u + 1))
    {J : Type u} [SmallCategory J] [IsFiltered J]
    (F : J ⥤ CommAlgCat.{u} R) (hF : ∀ j, Algebra.Etale R (F.obj j))
    (c : Cocone F) (hc : IsColimit c)
    (T : CommAlgCat.{u} R) (g : c.pt ⟶ T)
    (he : g.hom.toRingHom.Etale) (hf : g.hom.toRingHom.FaithfullyFlat)
    (h : ∀ (X Y : CommAlgCat.{u} R), Algebra.Etale R X → Algebra.Etale R Y →
      ∀ q : X ⟶ Y, q.hom.toRingHom.Etale → q.hom.toRingHom.FaithfullyFlat →
        IsLimit (pushoutCechFork ((etaleAlgebraInclusion R).leftKanExtension P) q)) :
    IsLimit (pushoutCechFork ((etaleAlgebraInclusion R).leftKanExtension P) g) := by
  apply Classical.choice
  obtain ⟨i, A, f, k, he', hf', hp⟩ :=
    etale_exists_faithfullyFlat_stage_pushout R F c hc T g he hf
  exact ⟨etaleKan_stage_cover_descent R P F hF c hc i f he' hf' g k hp h⟩

/-- The concrete étale-cover reduction for an arbitrary ind-étale base
algebra, without choosing a presentation in the interface. -/
noncomputable def etaleKan_indBase_etale_cover_isLimit
    (R : Type u) [CommRing R] (P : EtaleAlgebra R ⥤ Type (u + 1))
    (B T : CommAlgCat.{u} R) (hB : IsIndEtale R B) (g : B ⟶ T)
    (he : g.hom.toRingHom.Etale) (hf : g.hom.toRingHom.FaithfullyFlat)
    (h : ∀ (X Y : CommAlgCat.{u} R), Algebra.Etale R X → Algebra.Etale R Y →
      ∀ q : X ⟶ Y, q.hom.toRingHom.Etale → q.hom.toRingHom.FaithfullyFlat →
        IsLimit (pushoutCechFork ((etaleAlgebraInclusion R).leftKanExtension P) q)) :
    IsLimit (pushoutCechFork ((etaleAlgebraInclusion R).leftKanExtension P) g) := by
  apply Classical.choice
  obtain ⟨J, hJ, hj, F, hF, ⟨e⟩⟩ := hB
  letI := hJ
  haveI := hj
  exact ⟨etaleKan_etale_cover_isLimit R P F hF ((colimit.cocone F).extend e.hom)
    (IsColimit.extendIso e.hom (colimit.isColimit F)) T g he hf h⟩

end Ladic
