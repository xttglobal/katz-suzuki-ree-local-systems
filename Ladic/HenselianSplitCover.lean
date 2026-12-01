/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.WeaklyEtaleSplitCover
public import Ladic.WStrictQuotient
public import Ladic.HenselianWStrictComparison
public import Ladic.HenselianQuotientNeighborhood

@[expose] public section
open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- A ring splitting weakly étale covers is w-strictly local: its specified
w-strict cover retracts onto it, and w-strict locality passes to quotients. -/
theorem splitCovers_wStrictLocal (R : Type u) [CommRing R]
    (hR : HasSplitWeaklyEtaleCovers R) : IsWStrictLocalRing R := by
  haveI : Algebra.WeaklyEtale R (wStrictCover R) :=
    indEtale_weaklyEtale R _ (wStrictCover_properties R).1
  haveI : Module.FaithfullyFlat R (wStrictCover R) := (wStrictCover_properties R).2.1
  obtain ⟨r⟩ := hR (wStrictCover R)
  apply wStrictLocal_of_surjective (wStrictCover R) R
    (wStrictCover_properties R).2.2 r.toRingHom
  intro x
  exact ⟨algebraMap R (wStrictCover R) x, r.commutes x⟩

/-- The henselian-pair lifting theorem extends from étale to ind-étale
algebras by the universal property of their filtered colimit. -/
theorem henselianPair_wLocal_indEtale_postcomp_bijective
    (R : Type u) [CommRing R] (I : Ideal R) [HenselianRing R I]
    (hI : IsWLocalRing (R ⧸ I)) (A : CommAlgCat.{u} R) (hA : IsIndEtale R A) :
    Function.Bijective (fun f : A ⟶ CommAlgCat.of R R => f ≫ quotientMorphism R I) := by
  obtain ⟨J, hJ, hfiltered, F, hF, ⟨e⟩⟩ := hA
  letI := hJ
  haveI := hfiltered
  haveI := hF
  have hc : Function.Bijective (fun f : colimit F ⟶ CommAlgCat.of R R =>
      f ≫ quotientMorphism R I) := by
    apply colimit_postcomp_bijective
    intro j
    constructor
    · intro f g hfg
      apply CommAlgCat.hom_ext
      apply (henselianPair_wLocal_etale_comp_bijective R (F.obj j) I hI).injective
      exact congrArg CommAlgCat.Hom.hom hfg
    · intro f
      obtain ⟨g, hg⟩ :=
        (henselianPair_wLocal_etale_comp_bijective R (F.obj j) I hI).surjective f.hom
      exact ⟨CommAlgCat.ofHom g, CommAlgCat.hom_ext hg⟩
  constructor
  · intro f g hfg
    apply (cancel_epi e.hom).mp
    apply hc.injective
    simpa only [Category.assoc] using congrArg (e.hom ≫ ·) hfg
  · intro f
    obtain ⟨g, hg⟩ := hc.surjective (e.hom ≫ f)
    refine ⟨e.inv ≫ g, ?_⟩
    exact (Category.assoc _ _ _).trans
      ((congrArg (e.inv ≫ ·) hg).trans (e.inv_hom_id_assoc f))

/-- Henselian ascent of weak contractibility, Bhatt–Scholze Lemma 2.4.3.
The quotient's w-locality is deduced. -/
theorem henselianPair_splitCovers_of_quotient (R : Type u) [CommRing R]
    (I : Ideal R) [HenselianRing R I] (h : HasSplitWeaklyEtaleCovers (R ⧸ I)) :
    HasSplitWeaklyEtaleCovers R := by
  intro B _ _ _ _
  obtain ⟨T, hring, hRT, hBT, htower, hiT, _, hflat, _⟩ :=
    weaklyEtale_exists_faithfullyFlat_indEtale R B
  letI := hring
  letI := hRT
  letI := hBT
  haveI := htower
  haveI := hflat
  haveI : Module.FaithfullyFlat R T := Module.FaithfullyFlat.trans R B T
  haveI : Algebra.WeaklyEtale R T := indEtale_weaklyEtale R T hiT
  obtain ⟨f⟩ := h ((R ⧸ I) ⊗[R] T)
  let p : T →ₐ[R] R ⧸ I :=
    (f.restrictScalars R).comp Algebra.TensorProduct.includeRight
  obtain ⟨g, _⟩ := (henselianPair_wLocal_indEtale_postcomp_bijective R I
    (splitCovers_wStrictLocal (R ⧸ I) h).1 (CommAlgCat.of R T) hiT).surjective
      (CommAlgCat.ofHom p)
  exact ⟨g.hom.comp (IsScalarTower.toAlgHom R B T)⟩

/-- Weak contractibility descends through every Jacobson quotient. Lifting the
ind-étale refinement by its neighborhood ring supplies the section. -/
theorem splitCovers_quotient_of_le_jacobson (R : Type u) [CommRing R]
    (hR : HasSplitWeaklyEtaleCovers R) (I : Ideal R) (hI : I ≤ Ideal.jacobson ⊥) :
    HasSplitWeaklyEtaleCovers (R ⧸ I) := by
  intro B _ _ _ _
  obtain ⟨T, hring, hQT, hBT, htower, hiT, _, hflat, _⟩ :=
    weaklyEtale_exists_faithfullyFlat_indEtale (R ⧸ I) B
  letI := hring
  letI := hQT
  letI := hBT
  haveI := htower
  haveI := hflat
  haveI : Module.FaithfullyFlat (R ⧸ I) T :=
    Module.FaithfullyFlat.trans (R ⧸ I) B T
  letI : Algebra R T := Algebra.compHom T (algebraMap R (R ⧸ I))
  haveI : IsScalarTower R (R ⧸ I) T := .of_algebraMap_eq (fun _ => rfl)
  let H := etaleNeighborhoodColimit R T
  have hiH := etaleNeighborhoodColimit_isIndEtale R T
  haveI : Algebra.WeaklyEtale R H := indEtale_weaklyEtale R H hiH
  haveI : Module.FaithfullyFlat R H :=
    faithfullyFlat_of_map_to_jacobson_quotient R H T I hI
      (etaleNeighborhoodEvaluation R T).hom
  obtain ⟨r⟩ := hR H
  let g : (R ⧸ I) ⊗[R] H →ₐ[R ⧸ I] R ⧸ I :=
    Algebra.TensorProduct.lift (Algebra.ofId _ _)
      ((Ideal.Quotient.mkₐ R I).comp r) (fun _ _ => Commute.all _ _)
  exact ⟨(g.comp (henselizationQuotientBaseChangeEquiv R I T hiT).symm.toAlgHom).comp
    (IsScalarTower.toAlgHom (R ⧸ I) B T)⟩

/-- Bhatt–Scholze Lemma 2.4.3, with arbitrary weakly étale covers and
neighborhood and refinement constructions on both sides. -/
theorem henselianPair_splitCovers_iff_quotient (R : Type u) [CommRing R]
    (I : Ideal R) [HenselianRing R I] :
    HasSplitWeaklyEtaleCovers R ↔ HasSplitWeaklyEtaleCovers (R ⧸ I) :=
  ⟨fun h => splitCovers_quotient_of_le_jacobson R h I HenselianRing.jac,
    henselianPair_splitCovers_of_quotient R I⟩

end Ladic
