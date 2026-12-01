/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.NeighborhoodStrictFieldProduct
public import Ladic.WLocalCover
public import Mathlib.FieldTheory.SeparableClosure

@[expose] public section
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- A specified strict cover for every ring, formed from étale neighborhoods
of the product of separable closures of all its prime residue fields. -/
noncomputable def wStrictCover (R : Type u) [CommRing R] : CommAlgCat.{u} R :=
  let K (p : PrimeSpectrum R) := SeparableClosure p.asIdeal.ResidueField
  letI (p : PrimeSpectrum R) : Algebra R (K p) :=
    Algebra.compHom (K p) (algebraMap R p.asIdeal.ResidueField)
  etaleNeighborhoodColimit R (∀ p, K p)

/-- Bhatt–Scholze Corollary 2.2.14: every ring has a faithfully flat
ind-étale w-strictly local cover. -/
theorem wStrictCover_properties (R : Type u) [CommRing R] :
    IsIndEtale R (wStrictCover R) ∧ Module.FaithfullyFlat R (wStrictCover R) ∧
      IsWStrictLocalRing (wStrictCover R) := by
  let K (p : PrimeSpectrum R) := SeparableClosure p.asIdeal.ResidueField
  letI (p : PrimeSpectrum R) : Algebra R (K p) :=
    Algebra.compHom (K p) (algebraMap R p.asIdeal.ResidueField)
  haveI (p : PrimeSpectrum R) : IsScalarTower R p.asIdeal.ResidueField (K p) :=
    .of_algebraMap_eq (fun _ => rfl)
  let S := ∀ p, K p
  have hi := etaleNeighborhoodColimit_isIndEtale R S
  haveI := indEtale_flat R (wStrictCover R) hi
  refine ⟨hi, ?_, etaleNeighborhoodColimit_fieldProduct_wStrictLocal R K⟩
  apply Module.FaithfullyFlat.of_comap_surjective
  intro p
  let f : wStrictCover R →ₐ[R] K p :=
    (Pi.evalAlgHom R K p).comp (etaleNeighborhoodEvaluation R S).hom
  obtain ⟨q, hq⟩ : p ∈ Set.range (PrimeSpectrum.comap (algebraMap R p.asIdeal.ResidueField)) := by
    rw [PrimeSpectrum.residueField_comap]
    exact Set.mem_singleton p
  obtain ⟨q', hq'⟩ :=
    (PrimeSpectrum.comap_surjective_of_faithfullyFlat
      (A := p.asIdeal.ResidueField) (B := K p)) q
  have hqp : PrimeSpectrum.comap (algebraMap R (K p)) q' = p := by
    rw [IsScalarTower.algebraMap_eq R p.asIdeal.ResidueField (K p),
      PrimeSpectrum.comap_comp_apply, hq']
    exact hq
  refine ⟨PrimeSpectrum.comap f.toRingHom q', ?_⟩
  have hf : f.toRingHom.comp (algebraMap R (wStrictCover R)) = algebraMap R (K p) :=
    RingHom.ext (fun r => f.commutes r)
  rw [← PrimeSpectrum.comap_comp_apply, hf]
  exact hqp

end Ladic
