/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.PushoutCechFiltered
public import Ladic.EtaleKanFilteredColimit
public import Ladic.TensorCechPushout

@[expose] public section
open CategoryTheory CategoryTheory.Limits
universe u
namespace Ladic

/-- For the affine étale presheaf extension, stage covering equalizers
pass to a filtered colimit of arrows with varying bases. The stage
descent hypothesis is supplied by the original sheaf separately. -/
noncomputable def etaleKan_filtered_cover_isLimit (R : Type u) [CommRing R]
    (P : EtaleAlgebra R ⥤ Type (u + 1))
    {J : Type u} [SmallCategory J] [IsFiltered J]
    {F₀ F₁ : J ⥤ CommAlgCat.{u} R} (α : F₀ ⟶ F₁)
    (h : ∀ j, IsLimit (pushoutCechFork
      ((etaleAlgebraInclusion R).leftKanExtension P) (α.app j))) :
    IsLimit (pushoutCechFork ((etaleAlgebraInclusion R).leftKanExtension P)
      (colimMap α)) :=
  pushoutCechFork_isLimit_of_filtered _ α h

/-- The same reduction at specified R-algebras and their covering arrow.
Both base and cover may vary across the stages. -/
noncomputable def etaleKan_filtered_cover_isLimit_of_cocones
    (R : Type u) [CommRing R] (P : EtaleAlgebra R ⥤ Type (u + 1))
    {J : Type u} [SmallCategory J] [IsFiltered J]
    {F₀ F₁ : J ⥤ CommAlgCat.{u} R} (α : F₀ ⟶ F₁)
    (c₀ : Cocone F₀) (c₁ : Cocone F₁) (hc₀ : IsColimit c₀) (hc₁ : IsColimit c₁)
    (f : c₀.pt ⟶ c₁.pt) (hf : ∀ j, c₀.ι.app j ≫ f = α.app j ≫ c₁.ι.app j)
    (h : ∀ j, IsLimit (pushoutCechFork
      ((etaleAlgebraInclusion R).leftKanExtension P) (α.app j))) :
    IsLimit (pushoutCechFork ((etaleAlgebraInclusion R).leftKanExtension P) f) :=
  pushoutCechFork_isLimit_of_filtered_cocones _ α c₀ c₁ hc₀ hc₁ f hf h

end Ladic
