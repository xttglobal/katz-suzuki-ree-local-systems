/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ColimitPostcompBijective
public import Ladic.HenselianEtaleCriterion
public import Ladic.IndEtaleNeighborhoodUniversal

@[expose] public section
open CategoryTheory CategoryTheory.Limits IsLocalRing
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false
variable (R : Type u) [CommRing R]

/-- The residue map as a morphism of R-algebras. -/
def localResidueMorphism [IsLocalRing R] : CommAlgCat.of R R ⟶ CommAlgCat.of R (ResidueField R) :=
  CommAlgCat.ofHom (Ideal.Quotient.mkₐ R (maximalIdeal R))

theorem henselianLocal_etale_postcomp_bijective [HenselianLocalRing R]
    (A : CommAlgCat.{u} R) [Algebra.Etale R A] :
    Function.Bijective (fun f : A ⟶ CommAlgCat.of R R => f ≫ localResidueMorphism R) := by
  constructor
  · intro f g hfg
    apply CommAlgCat.hom_ext
    apply (henselianLocal_etale_comp_bijective R A).injective
    exact congrArg CommAlgCat.Hom.hom hfg
  · intro f
    obtain ⟨g, hg⟩ := (henselianLocal_etale_comp_bijective R A).surjective f.hom
    exact ⟨CommAlgCat.ofHom g, CommAlgCat.hom_ext hg⟩

/-- Unique residue-point lifting holds for any colimit of étale algebras. -/
theorem henselianLocal_etale_colimit_postcomp_bijective [HenselianLocalRing R]
    {J : Type u} [SmallCategory J] (F : J ⥤ CommAlgCat.{u} R)
    [HasColimit F] [∀ j, Algebra.Etale R (F.obj j)] :
    Function.Bijective (fun f : colimit F ⟶ CommAlgCat.of R R =>
      f ≫ localResidueMorphism R) :=
  colimit_postcomp_bijective F (localResidueMorphism R)
    (fun j => henselianLocal_etale_postcomp_bijective R (F.obj j))

/-- Ind-étale algebras inherit unique residue-point lifting. -/
theorem henselianLocal_indEtale_postcomp_bijective [HenselianLocalRing R]
    (A : CommAlgCat.{u} R) (h : IsIndEtale R A) :
    Function.Bijective (fun f : A ⟶ CommAlgCat.of R R => f ≫ localResidueMorphism R) := by
  obtain ⟨J, hJ, hfiltered, F, hF, ⟨e⟩⟩ := h
  letI := hJ
  haveI := hfiltered
  haveI := hF
  constructor
  · intro f g hfg
    apply (cancel_epi e.hom).mp
    apply (henselianLocal_etale_colimit_postcomp_bijective R F).injective
    simpa only [Category.assoc] using congrArg (e.hom ≫ ·) hfg
  · intro f
    obtain ⟨g, hg⟩ := (henselianLocal_etale_colimit_postcomp_bijective R F).surjective (e.hom ≫ f)
    refine ⟨e.inv ≫ g, ?_⟩
    exact (Category.assoc _ _ _).trans
      ((congrArg (e.inv ≫ ·) hg).trans (e.inv_hom_id_assoc f))

end Ladic
