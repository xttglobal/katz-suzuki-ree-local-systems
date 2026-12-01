/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.WeaklyEtaleSplitCover
public import Ladic.HenselizationQuotient
public import Ladic.HenselianWStrictComparison
public import Ladic.HenselianQuotientNeighborhood

@[expose] public section
open CategoryTheory CategoryTheory.Limits
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- Every algebra retraction of the quotient neighborhood is automatically
compatible with evaluation, because evaluation has exactly the extended ideal
as its kernel. This is not an assumption on the chosen splitting. -/
theorem quotientNeighborhood_retraction_compatible (R : Type u) [CommRing R]
    (I : Ideal R) (r : etaleNeighborhoodColimit R (R ⧸ I) →ₐ[R] R) :
    (Ideal.Quotient.mkₐ R I).comp r = (etaleNeighborhoodEvaluation R (R ⧸ I)).hom := by
  let H := etaleNeighborhoodColimit R (R ⧸ I)
  let ev := (etaleNeighborhoodEvaluation R (R ⧸ I)).hom
  let q := (Ideal.Quotient.mkₐ R I).comp r
  have hker : I.map (algebraMap R H) ≤ RingHom.ker q.toRingHom := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    change Ideal.Quotient.mk I (r (algebraMap R H a)) = 0
    rw [r.commutes]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ha
  ext x
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (ev x)
  have hx : x - algebraMap R H a ∈ I.map (algebraMap R H) := by
    rw [← etaleNeighborhoodEvaluation_kernel R I (R ⧸ I)
      (etale_isIndEtale (R ⧸ I) (R ⧸ I))]
    change ev (x - algebraMap R H a) = 0
    rw [map_sub, ev.commutes]
    exact sub_eq_zero.mpr ha.symm
  have hq := hker hx
  change q (x - algebraMap R H a) = 0 at hq
  rw [map_sub, q.commutes] at hq
  exact (sub_eq_zero.mp hq).trans ha

/-- A split-cover affine ring is already its ind-étale neighborhood ring
along any Jacobson ideal. This is the algebraic input to the closed
inverse-image comparison of Stacks 61.25.5 (09AC). -/
noncomputable def splitCoverQuotientNeighborhoodIso (R : Type u) [CommRing R]
    (hR : HasSplitWeaklyEtaleCovers R) (I : Ideal R) (hI : I ≤ Ideal.jacobson ⊥) :
    etaleNeighborhoodColimit R (R ⧸ I) ≅ CommAlgCat.of R R := by
  apply Classical.choice
  let H := etaleNeighborhoodColimit R (R ⧸ I)
  have hi := etaleNeighborhoodColimit_isIndEtale R (R ⧸ I)
  haveI : Algebra.WeaklyEtale R H := indEtale_weaklyEtale R H hi
  haveI : Module.FaithfullyFlat R H :=
    faithfullyFlat_of_map_to_jacobson_quotient R H (R ⧸ I) I hI
      (etaleNeighborhoodEvaluation R (R ⧸ I)).hom
  obtain ⟨r⟩ := hR H
  let f : H ⟶ CommAlgCat.of R R := CommAlgCat.ofHom r
  let g := quotientNeighborhoodStructureMap R I
  have hfg : f ≫ g = 𝟙 H := by
    apply (indEtaleNeighborhoodEvaluation_bijective R (R ⧸ I) H hi).injective
    change (f ≫ g) ≫ etaleNeighborhoodEvaluation R (R ⧸ I) =
      (𝟙 H) ≫ etaleNeighborhoodEvaluation R (R ⧸ I)
    rw [Category.assoc, Category.id_comp]
    have hg : g ≫ etaleNeighborhoodEvaluation R (R ⧸ I) = quotientMorphism R I :=
      CommAlgCat.hom_ext (Subsingleton.elim _ _)
    rw [hg]
    exact CommAlgCat.hom_ext (quotientNeighborhood_retraction_compatible R I r)
  exact ⟨{
    hom := f
    inv := g
    hom_inv_id := hfg
    inv_hom_id := CommAlgCat.hom_ext (Subsingleton.elim _ _) }⟩

/-- Ind-étale maps from a Jacobson closed subscheme lift uniquely over a
split-cover ring. Both the existence and compatibility of the lift are proved. -/
theorem splitCover_indEtale_quotient_postcomp_bijective
    (R : Type u) [CommRing R] (hR : HasSplitWeaklyEtaleCovers R)
    (I : Ideal R) (hI : I ≤ Ideal.jacobson ⊥)
    (B : CommAlgCat.{u} R) (hB : IsIndEtale R B) :
    Function.Bijective (fun f : B ⟶ CommAlgCat.of R R => f ≫ quotientMorphism R I) := by
  let e := splitCoverQuotientNeighborhoodIso R hR I hI
  have he : e.hom ≫ quotientMorphism R I = etaleNeighborhoodEvaluation R (R ⧸ I) :=
    CommAlgCat.hom_ext (quotientNeighborhood_retraction_compatible R I e.hom.hom)
  have hi : e.inv ≫ etaleNeighborhoodEvaluation R (R ⧸ I) = quotientMorphism R I :=
    CommAlgCat.hom_ext (Subsingleton.elim _ _)
  have hb := indEtaleNeighborhoodEvaluation_bijective R (R ⧸ I) B hB
  constructor
  · intro f g hfg
    apply (cancel_mono e.inv).mp
    apply hb.injective
    simpa only [Category.assoc, hi] using hfg
  · intro f
    obtain ⟨g, hg⟩ := hb.surjective f
    refine ⟨g ≫ e.hom, ?_⟩
    change (g ≫ e.hom) ≫ quotientMorphism R I = f
    rw [Category.assoc, he]
    exact hg

end Ladic
