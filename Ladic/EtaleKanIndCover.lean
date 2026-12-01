/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.TensorCechFiltered
public import Ladic.EtaleKanFilteredColimit
public import Ladic.IndEtaleComposition
public import Ladic.IndEtaleFaithfulStages

@[expose] public section
open CategoryTheory CategoryTheory.Limits
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- Reduction of faithfully flat ind-étale Čech descent to faithfully
flat étale descent for the affine étale presheaf extension. The
remaining étale-cover hypothesis is deliberately explicit. -/
noncomputable def etaleKan_indEtale_cover_isLimit
    (R B : Type u) [CommRing R] [CommRing B] [Algebra R B]
    (P : EtaleAlgebra R ⥤ Type (u + 1))
    (C : CommAlgCat.{u} B) [Module.FaithfullyFlat B C]
    (hC : IsIndEtale B C)
    (h : ∀ A : CommAlgCat.{u} B, Algebra.Etale B A → Module.FaithfullyFlat B A →
      IsLimit (tensorCechFork B (commAlgRestrict R B ⋙
        (etaleAlgebraInclusion R).leftKanExtension P) A)) :
    IsLimit (tensorCechFork B (commAlgRestrict R B ⋙
      (etaleAlgebraInclusion R).leftKanExtension P) C) := by
  apply Classical.choice
  obtain ⟨J, hJ, hf, F, hF, ⟨e⟩⟩ :=
    indEtale_exists_faithfullyFlat_presentation B C hC
  letI := hJ
  haveI := hf
  exact ⟨tensorCechFork_isLimit_of_filtered B _
    ((colimit.cocone F).extend e.hom)
    (IsColimit.extendIso e.hom (colimit.isColimit F))
    (fun j => h (F.obj j) (hF j).1 (hF j).2)⟩

end Ladic
