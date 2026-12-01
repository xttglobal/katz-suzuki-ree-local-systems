/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.EtaleNeighborhoodUniversal

@[expose] public section
open CategoryTheory CategoryTheory.Limits
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false
variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]

/-- Unique factorization extends from étale algebras to their filtered colimits. -/
theorem etaleNeighborhoodEvaluation_colimit_bijective
    {J : Type u} [SmallCategory J] [IsFiltered J]
    (F : J ⥤ CommAlgCat.{u} R) [∀ j, Algebra.Etale R (F.obj j)] :
    Function.Bijective (fun f : colimit F ⟶ etaleNeighborhoodColimit R S =>
      f ≫ etaleNeighborhoodEvaluation R S) := by
  constructor
  · intro f g hfg
    apply colimit.hom_ext
    intro j
    apply (etaleNeighborhoodEvaluation_bijective R S (F.obj j)).injective
    simpa only [Category.assoc] using congrArg (colimit.ι F j ≫ ·) hfg
  · intro f
    choose g hg using fun j => (etaleNeighborhoodEvaluation_bijective R S (F.obj j)).surjective
      (colimit.ι F j ≫ f)
    let c : Cocone F :=
      { pt := etaleNeighborhoodColimit R S
        ι :=
          { app := g
            naturality := by
              intro i j a
              have hh : F.map a ≫ g j = g i := by
                apply (etaleNeighborhoodEvaluation_bijective R S (F.obj i)).injective
                calc
                  (F.map a ≫ g j) ≫ etaleNeighborhoodEvaluation R S =
                      F.map a ≫ colimit.ι F j ≫ f := (Category.assoc _ _ _).trans
                        (congrArg (F.map a ≫ ·) (hg j))
                  _ = colimit.ι F i ≫ f := by rw [← Category.assoc, colimit.w F a]
                  _ = g i ≫ etaleNeighborhoodEvaluation R S := (hg i).symm
              exact hh.trans (Category.comp_id _).symm } }
    refine ⟨colimit.desc F c, ?_⟩
    apply colimit.hom_ext
    intro j
    rw [← Category.assoc, colimit.ι_desc c j]
    exact hg j

/-- Every map from an ind-étale algebra factors uniquely through evaluation. -/
theorem indEtaleNeighborhoodEvaluation_bijective (A : CommAlgCat.{u} R)
    (h : IsIndEtale R A) :
    Function.Bijective (fun f : A ⟶ etaleNeighborhoodColimit R S =>
      f ≫ etaleNeighborhoodEvaluation R S) := by
  obtain ⟨J, hJ, hfiltered, F, hF, ⟨e⟩⟩ := h
  letI := hJ
  haveI := hfiltered
  haveI := hF
  constructor
  · intro f g hfg
    apply (cancel_epi e.hom).mp
    apply (etaleNeighborhoodEvaluation_colimit_bijective R S F).injective
    simpa only [Category.assoc] using congrArg (e.hom ≫ ·) hfg
  · intro f
    obtain ⟨g, hg⟩ := (etaleNeighborhoodEvaluation_colimit_bijective R S F).surjective
      (e.hom ≫ f)
    refine ⟨e.inv ≫ g, ?_⟩
    exact (Category.assoc _ _ _).trans
      ((congrArg (e.inv ≫ ·) hg).trans (e.inv_hom_id_assoc f))

end Ladic
