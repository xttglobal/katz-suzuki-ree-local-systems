/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.IndEtaleSchemePresentation
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

@[expose] public section
open CategoryTheory CategoryTheory.Limits
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- A flat algebra mapping to a faithfully flat algebra is faithfully
flat: surjectivity of the composite spectrum map forces surjectivity
of the first scalar extension. -/
theorem faithfullyFlat_of_flat_algHom (R A B : Type u)
    [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    [Module.Flat R A] [Module.FaithfullyFlat R B] (f : A →ₐ[R] B) :
    Module.FaithfullyFlat R A := by
  apply Module.FaithfullyFlat.of_comap_surjective
  intro p
  obtain ⟨q, hq⟩ := (PrimeSpectrum.comap_surjective_of_faithfullyFlat
    (A := R) (B := B)) p
  refine ⟨PrimeSpectrum.comap f.toRingHom q, ?_⟩
  rw [AlgHom.toRingHom_eq_coe, ← PrimeSpectrum.comap_comp_apply, f.comp_algebraMap]
  exact hq

/-- Every ind-étale presentation of a faithfully flat algebra has
faithfully flat étale stages. This supplies the stage covers used in the
faithfully flat equalizer step of BS Lemma 5.1.1. -/
theorem indEtale_exists_faithfullyFlat_presentation (R B : Type u)
    [CommRing R] [CommRing B] [Algebra R B] [Module.FaithfullyFlat R B]
    (h : IsIndEtale R B) :
    ∃ (J : Type u) (_ : SmallCategory J) (_ : IsFiltered J)
      (F : J ⥤ CommAlgCat.{u} R),
      (∀ j, Algebra.Etale R (F.obj j) ∧ Module.FaithfullyFlat R (F.obj j)) ∧
      Nonempty (colimit F ≅ CommAlgCat.of R B) := by
  obtain ⟨J, hJ, hf, F, hF, ⟨e⟩⟩ := h
  letI := hJ
  haveI := hf
  refine ⟨J, hJ, hf, F, fun j => ⟨hF j, ?_⟩, ⟨e⟩⟩
  haveI := hF j
  exact faithfullyFlat_of_flat_algHom R (F.obj j) B ((colimit.ι F j ≫ e.hom).hom)

end Ladic
