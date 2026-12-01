/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.WLocalLocalizationQuotient
public import Ladic.WStrictClosedPointSection
public import Ladic.StrictHenselianSectionCriterion
public import Ladic.WLocalSections

@[expose] public section
open scoped TensorProduct
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- The maximal localizations of a w-strictly local ring are strictly
henselian. Surjectivity of the localization map supplies étale lifts. -/
theorem wStrictLocal_strictHenselian_maximal (R : Type u) [CommRing R]
    (hR : IsWStrictLocalRing R) (m : Ideal R) [m.IsMaximal] :
    StrictHenselianLocalRing (Localization.AtPrime m) := by
  apply (strictHenselianLocal_iff_etale_retractions (Localization.AtPrime m)).mpr
  intro B _ _ _ _
  let S := Localization.AtPrime m
  letI : Algebra R B := Algebra.compHom B (algebraMap R S)
  haveI : IsScalarTower R S B := .of_algebraMap_eq (fun _ => rfl)
  obtain ⟨A, hA, hRA, hE, ⟨e⟩⟩ := etale_exists_lift_of_surjective R S B
    (splitOpenCovers_localization_surjective R hR.1.2 m)
  letI := hA
  letI := hRA
  haveI := hE
  let f : A →ₐ[R] B := (e.toAlgHom.restrictScalars R).comp Algebra.TensorProduct.includeRight
  obtain ⟨p, hp⟩ := (PrimeSpectrum.comap_surjective_of_faithfullyFlat (A := S) (B := B))
    (⟨IsLocalRing.maximalIdeal S, inferInstance⟩ : PrimeSpectrum S)
  have hpoint : (⟨m, inferInstance⟩ : PrimeSpectrum R) ∈
      Set.range (PrimeSpectrum.comap (algebraMap R A)) := by
    refine ⟨PrimeSpectrum.comap f.toRingHom p, ?_⟩
    have hf : f.toRingHom.comp (algebraMap R A) = algebraMap R B := by
      ext r
      exact f.commutes r
    rw [← PrimeSpectrum.comap_comp_apply, hf, IsScalarTower.algebraMap_eq R S B,
      PrimeSpectrum.comap_comp_apply, hp]
    apply PrimeSpectrum.ext
    exact IsLocalization.AtPrime.under_maximalIdeal S m
  obtain ⟨g⟩ := wStrictLocal_closedPoint_etale_point R A hR m hpoint
  let G : (S ⊗[R] A) →ₐ[S] S :=
    Algebra.TensorProduct.lift (Algebra.ofId _ _) g (fun _ _ => Commute.all _ _)
  exact ⟨G.comp e.symm.toAlgHom⟩

/-- Bhatt–Scholze Lemma 2.2.9: a w-local ring is w-strictly local
exactly when all its local rings at closed points are strictly henselian. -/
theorem wStrictLocal_iff_strictHenselian_maximal (R : Type u) [CommRing R]
    (hR : IsWLocalRing R) :
    IsWStrictLocalRing R ↔
      ∀ (m : Ideal R) [m.IsMaximal], StrictHenselianLocalRing (Localization.AtPrime m) :=
  ⟨fun h m _ => wStrictLocal_strictHenselian_maximal R h m,
    wStrictLocal_of_strictHenselian_maximal R hR⟩

end Ladic
