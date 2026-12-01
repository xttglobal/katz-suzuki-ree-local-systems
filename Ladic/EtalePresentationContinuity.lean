/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.EtaleIndKanUnitIso
public import Ladic.EtaleKanFilteredColimit

@[expose] public section
open CategoryTheory CategoryTheory.Limits
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- A functor on ind-étale algebras computes every filtered étale
presentation by its canonical colimit cocone. -/
def EtalePresentationContinuous (R : Type u) [CommRing R]
    (P : IndEtaleAlgebra R ⥤ Type (u + 1)) : Prop :=
  ∀ {J : Type u} [SmallCategory J] [IsFiltered J]
    (F : J ⥤ EtaleAlgebra R) (c : Cocone (F ⋙ etaleToIndEtale R)),
    IsColimit ((indEtaleAlgebraInclusion R).mapCocone c) →
      Nonempty (IsColimit (P.mapCocone c))

theorem EtalePresentationContinuous.of_iso (R : Type u) [CommRing R]
    {P P' : IndEtaleAlgebra R ⥤ Type (u + 1)} (e : P ≅ P')
    (h : EtalePresentationContinuous R P) : EtalePresentationContinuous R P' := by
  intro J _ _ F c hc
  haveI : (indEtaleAlgebraInclusion R).Full := by unfold indEtaleAlgebraInclusion; infer_instance
  haveI : (indEtaleAlgebraInclusion R).Faithful := by unfold indEtaleAlgebraInclusion; infer_instance
  have hc' := isColimitOfReflects (indEtaleAlgebraInclusion R) hc
  haveI := preservesColimit_of_preserves_colimit_cocone hc' (h F c hc).some
  haveI := preservesColimit_of_natIso (F ⋙ etaleToIndEtale R) e
  exact ⟨isColimitOfPreserves P' hc'⟩

theorem etaleKan_presentationContinuous (R : Type u) [CommRing R]
    (P : EtaleAlgebra R ⥤ Type (u + 1)) :
    EtalePresentationContinuous R
      (indEtaleAlgebraInclusion R ⋙ (etaleAlgebraInclusion R).leftKanExtension P) := by
  intro J _ _ F c hc
  exact ⟨etaleKan_isColimit R P _ hc⟩

/-- A functor satisfying the canonical presentation formula is the
left Kan extension of its restriction to étale algebras. -/
theorem etaleKan_desc_isIso_of_presentationContinuous (R : Type u) [CommRing R]
    (P : IndEtaleAlgebra R ⥤ Type (u + 1)) (h : EtalePresentationContinuous R P) :
    IsIso ((indEtaleAlgebraInclusion R ⋙ (etaleAlgebraInclusion R).leftKanExtension
        (etaleToIndEtale R ⋙ P)).descOfIsLeftKanExtension
      (etaleIndKanUnit R (etaleToIndEtale R ⋙ P)) P (𝟙 _)) := by
  let H := etaleToIndEtale R
  let I := indEtaleAlgebraInclusion R
  let Q := I ⋙ (etaleAlgebraInclusion R).leftKanExtension (H ⋙ P)
  let η := etaleIndKanUnit R (H ⋙ P)
  let β := Q.descOfIsLeftKanExtension η P (𝟙 _)
  haveI : IsIso (η ≫ Functor.whiskerLeft H β) := by
    rw [Functor.descOfIsLeftKanExtension_fac]
    infer_instance
  haveI : IsIso (Functor.whiskerLeft H β) := IsIso.of_isIso_comp_left η _
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ β ?_
  intro B
  obtain ⟨J, hJ, hfiltered, F, hF, ⟨e⟩⟩ := B.property
  letI := hJ
  letI := hfiltered
  let E : J ⥤ EtaleAlgebra R := ObjectProperty.lift _ F hF
  let c : Cocone (E ⋙ H) :=
    { pt := B
      ι := { app := fun j => ObjectProperty.homMk (colimit.ι F j ≫ e.hom)
             naturality := fun i j f => by
               apply ObjectProperty.hom_ext
               exact colimit.w_assoc F f e.hom } }
  have hc : IsColimit (I.mapCocone c) :=
    (colimit.isColimit F).ofIsoColimit (Cocone.ext e)
  haveI : I.Full := by unfold I indEtaleAlgebraInclusion; infer_instance
  haveI : I.Faithful := by unfold I indEtaleAlgebraInclusion; infer_instance
  have hc' := isColimitOfReflects I hc
  haveI : PreservesColimit (E ⋙ H) Q :=
    preservesColimit_of_preserves_colimit_cocone hc'
      (etaleKan_isColimit R (H ⋙ P) _ hc)
  haveI : PreservesColimit (E ⋙ H) P :=
    preservesColimit_of_preserves_colimit_cocone hc' (h E c hc).some
  haveI : IsIso (Functor.whiskerLeft (E ⋙ H) β) :=
    inferInstanceAs (IsIso (Functor.whiskerLeft E (Functor.whiskerLeft H β)))
  exact isIso_app_coconePt_of_preservesColimit (E ⋙ H) β c hc'

end Ladic
