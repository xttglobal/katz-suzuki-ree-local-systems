/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.HenselianLocalQuotient
public import Ladic.HenselianIndEtale

@[expose] public section
open CategoryTheory CategoryTheory.Limits IsLocalRing
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false
variable (R : Type u) [CommRing R] (I : Ideal R)

/-- The quotient map as a morphism of R-algebras. -/
def quotientMorphism : CommAlgCat.of R R ⟶ CommAlgCat.of R (R ⧸ I) :=
  CommAlgCat.ofHom (Ideal.Quotient.mkₐ R I)

/-- The structure map to the quotient-neighborhood colimit. -/
noncomputable def quotientNeighborhoodStructureMap :
    CommAlgCat.of R R ⟶ etaleNeighborhoodColimit R (R ⧸ I) :=
  ConcreteCategory.ofHom (C := CommAlgCat R) (Algebra.ofId R _)

variable [HenselianLocalRing R] (hI : I ≠ ⊤)
include hI

/-- Ind-étale points lift uniquely over any proper quotient of a henselian local ring. -/
theorem henselianLocal_indEtale_quotient_postcomp_bijective
    (A : CommAlgCat.{u} R) (h : IsIndEtale R A) :
    Function.Bijective (fun f : A ⟶ CommAlgCat.of R R => f ≫ quotientMorphism R I) := by
  obtain ⟨J, hJ, hfiltered, F, hF, ⟨e⟩⟩ := h
  letI := hJ
  haveI := hfiltered
  haveI := hF
  have hcol : Function.Bijective (fun f : colimit F ⟶ CommAlgCat.of R R =>
      f ≫ quotientMorphism R I) := by
    apply colimit_postcomp_bijective
    intro j
    constructor
    · intro f g hfg
      apply CommAlgCat.hom_ext
      apply (henselianLocal_etale_quotient_comp_bijective R (F.obj j) I hI).injective
      exact congrArg CommAlgCat.Hom.hom hfg
    · intro f
      obtain ⟨g, hg⟩ :=
        (henselianLocal_etale_quotient_comp_bijective R (F.obj j) I hI).surjective f.hom
      exact ⟨CommAlgCat.ofHom g, CommAlgCat.hom_ext hg⟩
  constructor
  · intro f g hfg
    apply (cancel_epi e.hom).mp
    apply hcol.injective
    simpa only [Category.assoc] using congrArg (e.hom ≫ ·) hfg
  · intro f
    obtain ⟨g, hg⟩ := hcol.surjective (e.hom ≫ f)
    refine ⟨e.inv ≫ g, ?_⟩
    exact (Category.assoc _ _ _).trans
      ((congrArg (e.inv ≫ ·) hg).trans (e.inv_hom_id_assoc f))

/-- Evaluation of quotient neighborhoods lifts uniquely to the henselian local base. -/
noncomputable def henselianQuotientNeighborhoodLift :
    etaleNeighborhoodColimit R (R ⧸ I) ⟶ CommAlgCat.of R R :=
  (henselianLocal_indEtale_quotient_postcomp_bijective R I hI _
    (etaleNeighborhoodColimit_isIndEtale R (R ⧸ I))).surjective
      (etaleNeighborhoodEvaluation R (R ⧸ I)) |>.choose

theorem henselianQuotientNeighborhoodLift_fac :
    henselianQuotientNeighborhoodLift R I hI ≫ quotientMorphism R I =
      etaleNeighborhoodEvaluation R (R ⧸ I) :=
  (henselianLocal_indEtale_quotient_postcomp_bijective R I hI _
    (etaleNeighborhoodColimit_isIndEtale R (R ⧸ I))).surjective
      (etaleNeighborhoodEvaluation R (R ⧸ I)) |>.choose_spec

/-- Hens_R(R/I) is R for every proper ideal of a henselian local ring.
The source is the filtered étale-neighborhood colimit. -/
noncomputable def henselianQuotientNeighborhoodIso :
    etaleNeighborhoodColimit R (R ⧸ I) ≅ CommAlgCat.of R R where
  hom := henselianQuotientNeighborhoodLift R I hI
  inv := quotientNeighborhoodStructureMap R I
  hom_inv_id := by
    apply (indEtaleNeighborhoodEvaluation_bijective R (R ⧸ I) _
      (etaleNeighborhoodColimit_isIndEtale R (R ⧸ I))).injective
    dsimp only
    rw [Category.assoc, Category.id_comp]
    have h : quotientNeighborhoodStructureMap R I ≫
        etaleNeighborhoodEvaluation R (R ⧸ I) = quotientMorphism R I :=
      CommAlgCat.hom_ext (Subsingleton.elim _ _)
    rw [h]
    exact henselianQuotientNeighborhoodLift_fac R I hI
  inv_hom_id := CommAlgCat.hom_ext (Subsingleton.elim _ _)

noncomputable def henselianQuotientNeighborhoodAlgEquiv :
    etaleNeighborhoodColimit R (R ⧸ I) ≃ₐ[R] R :=
  CommAlgCat.algEquivOfIso (henselianQuotientNeighborhoodIso R I hI)

theorem henselianQuotientNeighborhoodAlgEquiv_quotient
    (x : etaleNeighborhoodColimit R (R ⧸ I)) :
    Ideal.Quotient.mk I (henselianQuotientNeighborhoodAlgEquiv R I hI x) =
      (etaleNeighborhoodEvaluation R (R ⧸ I)).hom x :=
  DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom (henselianQuotientNeighborhoodLift_fac R I hI)) x

end Ladic
