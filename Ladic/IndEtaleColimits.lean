/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.IndEtaleEvaluationSection

@[expose] public section
open CategoryTheory CategoryTheory.Limits
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- Ind-étale algebras are closed under arbitrary small colimits in commutative
algebras. The ambient colimit has a filtered étale presentation. -/
theorem indEtale_colimit (R : Type u) [CommRing R]
    {J : Type u} [SmallCategory J] (F : J ⥤ CommAlgCat.{u} R)
    (hF : ∀ j, IsIndEtale R (F.obj j)) : IsIndEtale R ↑(colimit F) := by
  classical
  let S := colimit F
  let ev := etaleNeighborhoodEvaluation R S
  choose g hg using fun j => (indEtaleNeighborhoodEvaluation_bijective R S
    (F.obj j) (hF j)).surjective (colimit.ι F j)
  change ∀ j, g j ≫ ev = colimit.ι F j at hg
  let c : Cocone F :=
    { pt := etaleNeighborhoodColimit R S
      ι :=
        { app := g
          naturality := by
            intro i j f
            have hh : F.map f ≫ g j = g i := by
              apply (indEtaleNeighborhoodEvaluation_bijective R S (F.obj i) (hF i)).injective
              change (F.map f ≫ g j) ≫ ev = g i ≫ ev
              rw [Category.assoc, hg j, hg i]
              exact colimit.w F f
            exact hh.trans (Category.comp_id _).symm } }
  have he : colimit.desc F c ≫ ev = 𝟙 S := by
    apply colimit.hom_ext
    intro j
    rw [← Category.assoc, colimit.ι_desc]
    exact (hg j).trans (Category.comp_id _).symm
  apply indEtale_of_evaluation_section R S (colimit.desc F c).hom
  exact congrArg CommAlgCat.Hom.hom he

end Ladic
