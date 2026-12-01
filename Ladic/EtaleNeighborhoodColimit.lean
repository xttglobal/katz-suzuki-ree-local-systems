/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.EtaleNeighborhoods
public import Ladic.IndEtaleWeaklyEtale

@[expose] public section
open CategoryTheory CategoryTheory.Limits
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false
variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]

abbrev SmallEtaleNeighborhood := SmallModel.{u} (EtaleNeighborhood R S)

instance smallEtaleNeighborhood_isFiltered : IsFiltered (SmallEtaleNeighborhood R S) :=
  IsFiltered.of_equivalence (equivSmallModel (EtaleNeighborhood R S))

/-- A small diagram containing all étale neighborhoods up to equivalence. -/
noncomputable def etaleNeighborhoodDiagram : SmallEtaleNeighborhood R S ⥤ CommAlgCat.{u} R :=
  (equivSmallModel (EtaleNeighborhood R S)).inverse ⋙
    CostructuredArrow.proj (etaleAlgebraInclusion R) (CommAlgCat.of R S) ⋙
    etaleAlgebraInclusion R

instance etaleNeighborhoodDiagram_etale (j : SmallEtaleNeighborhood R S) :
    Algebra.Etale R ((etaleNeighborhoodDiagram R S).obj j) :=
  ((equivSmallModel (EtaleNeighborhood R S)).inverse.obj j).left.property

/-- The small filtered colimit in the formula of Bhatt–Scholze Definition 2.2.10. Its
right-adjoint universal property requires a separate proof. -/
noncomputable def etaleNeighborhoodColimit : CommAlgCat.{u} R :=
  colimit (etaleNeighborhoodDiagram R S)

theorem etaleNeighborhoodColimit_isIndEtale :
    IsIndEtale R ↑(etaleNeighborhoodColimit R S) := by
  exact ⟨SmallEtaleNeighborhood R S, inferInstance, inferInstance,
    etaleNeighborhoodDiagram R S, fun _ => inferInstance, ⟨Iso.refl _⟩⟩

noncomputable def etaleNeighborhoodCocone : Cocone (etaleNeighborhoodDiagram R S) where
  pt := CommAlgCat.of R S
  ι :=
    { app := fun j => ((equivSmallModel (EtaleNeighborhood R S)).inverse.obj j).hom
      naturality := by
        intro i j f
        exact (CostructuredArrow.w
          ((equivSmallModel (EtaleNeighborhood R S)).inverse.map f)).trans
            (Category.comp_id _).symm }

/-- The canonical evaluation from the neighborhood colimit to the original algebra. -/
noncomputable def etaleNeighborhoodEvaluation :
    etaleNeighborhoodColimit R S ⟶ CommAlgCat.of R S :=
  colimit.desc (etaleNeighborhoodDiagram R S) (etaleNeighborhoodCocone R S)

theorem etaleNeighborhoodEvaluation_fac (j : SmallEtaleNeighborhood R S) :
    colimit.ι (etaleNeighborhoodDiagram R S) j ≫ etaleNeighborhoodEvaluation R S =
      ((equivSmallModel (EtaleNeighborhood R S)).inverse.obj j).hom :=
  colimit.ι_desc _ j

end Ladic
