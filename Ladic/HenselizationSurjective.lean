/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.EtaleSurjectiveLift
public import Ladic.IndEtaleHenselization

@[expose] public section
open CategoryTheory CategoryTheory.Limits Algebra TensorProduct
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- Every element of an ind-étale algebra comes from an étale stage. -/
theorem indEtale_element_stage (S B : Type u) [CommRing S] [CommRing B] [Algebra S B]
    (h : IsIndEtale S B) (b : B) :
    ∃ (A : CommAlgCat.{u} S), Algebra.Etale S A ∧
      ∃ (f : A ⟶ CommAlgCat.of S B) (a : A), f.hom a = b := by
  obtain ⟨J, hJ, hfiltered, F, hF, ⟨e⟩⟩ := h
  letI := hJ
  haveI := hfiltered
  obtain ⟨j, a, ha⟩ := Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves (forget (CommAlgCat S)) (colimit.isColimit F)) (e.inv.hom b)
  refine ⟨F.obj j, hF j, colimit.ι F j ≫ e.hom, a, ?_⟩
  change e.hom.hom ((colimit.ι F j).hom a) = b
  change (colimit.ι F j).hom a = e.inv.hom b at ha
  rw [ha]
  exact congrArg (fun t : CommAlgCat.of S B ⟶ CommAlgCat.of S B => t.hom b) e.inv_hom_id

/-- Under a surjective base map, every element is in the image of an étale
algebra over the original base. -/
theorem indEtale_element_etale_lift (R S B : Type u)
    [CommRing R] [CommRing S] [CommRing B]
    [Algebra R S] [Algebra S B] [Algebra R B] [IsScalarTower R S B]
    (hs : Function.Surjective (algebraMap R S)) (h : IsIndEtale S B) (b : B) :
    ∃ (A : CommAlgCat.{u} R), Algebra.Etale R A ∧
      ∃ (f : A ⟶ CommAlgCat.of R B) (a : A), f.hom a = b := by
  obtain ⟨C, hC, f, c, hc⟩ := indEtale_element_stage S B h b
  haveI := hC
  letI : Algebra R C := Algebra.compHom C (algebraMap R S)
  haveI : IsScalarTower R S C := .of_algebraMap_eq' rfl
  obtain ⟨A, hA, hRA, hE, ⟨e⟩⟩ := etale_exists_lift_of_surjective R S C hs
  letI := hA
  letI := hRA
  let g : A →ₐ[R] B := (f.hom.restrictScalars R).comp
    ((e.toAlgHom.restrictScalars R).comp Algebra.TensorProduct.includeRight)
  obtain ⟨a, ha⟩ := (e.surjective.comp
    (Algebra.TensorProduct.includeRight_surjective A hs)) c
  refine ⟨CommAlgCat.of R A, hE, CommAlgCat.ofHom g, a, ?_⟩
  exact (congrArg f.hom ha).trans hc

/-- The henselization evaluation is surjective for ind-étale algebras over a
quotient base. This is the surjectivity step in Bhatt–Scholze Lemma 2.2.12. -/
theorem etaleNeighborhoodEvaluation_surjective (R S B : Type u)
    [CommRing R] [CommRing S] [CommRing B]
    [Algebra R S] [Algebra S B] [Algebra R B] [IsScalarTower R S B]
    (hs : Function.Surjective (algebraMap R S)) (h : IsIndEtale S B) :
    Function.Surjective (etaleNeighborhoodEvaluation R B).hom := by
  intro b
  obtain ⟨A, hA, f, a, ha⟩ := indEtale_element_etale_lift R S B hs h b
  haveI := hA
  obtain ⟨g, hg⟩ := (etaleNeighborhoodEvaluation_bijective R B A).surjective f
  refine ⟨g.hom a, ?_⟩
  exact (congrArg (fun t : A ⟶ CommAlgCat.of R B => t.hom a) hg).trans ha

end Ladic
