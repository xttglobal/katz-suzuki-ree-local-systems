/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.NeighborhoodAbsoluteTarget
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import Mathlib.RingTheory.Spectrum.Prime.RingHom

@[expose] public section
open CategoryTheory
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- A target for the neighborhood construction, with one field for each
prime of the base. -/
abbrev residueFieldProduct (R : Type u) [CommRing R] :=
  ∀ p : PrimeSpectrum R, p.asIdeal.ResidueField

/-- The initial w-local cover is a filtered colimit of étale algebras
mapping to the residue-field product. -/
noncomputable def wLocalCover (R : Type u) [CommRing R] : CommAlgCat.{u} R :=
  etaleNeighborhoodColimit R (residueFieldProduct R)

/-- The residue-field product is absolutely flat by coordinatewise inverses. -/
theorem residueFieldProduct_generalized_inverses (R : Type u) [CommRing R]
    (a : residueFieldProduct R) : ∃ b : residueFieldProduct R, a * a * b = a := by
  refine ⟨fun p => (a p)⁻¹, ?_⟩
  funext p
  change a p * a p * (a p)⁻¹ = a p
  by_cases hp : a p = 0
  · simp only [hp, mul_zero, zero_mul]
  · rw [mul_assoc, mul_inv_cancel₀ hp, mul_one]

/-- Every ring has a specified faithfully flat ind-étale w-local cover. -/
theorem wLocalCover_properties (R : Type u) [CommRing R] :
    IsIndEtale R (wLocalCover R) ∧ Module.FaithfullyFlat R (wLocalCover R) ∧
      IsWLocalRing (wLocalCover R) := by
  have hi := etaleNeighborhoodColimit_isIndEtale R (residueFieldProduct R)
  haveI := indEtale_flat R (wLocalCover R) hi
  refine ⟨hi, ?_, etaleNeighborhoodColimit_wLocal_of_generalized_inverses R _
    (residueFieldProduct_generalized_inverses R)⟩
  apply Module.FaithfullyFlat.of_comap_surjective
  intro p
  let f : wLocalCover R →ₐ[R] p.asIdeal.ResidueField :=
    (Pi.evalAlgHom R (fun q : PrimeSpectrum R => q.asIdeal.ResidueField) p).comp
      (etaleNeighborhoodEvaluation R (residueFieldProduct R)).hom
  obtain ⟨q, hq⟩ : p ∈ Set.range (PrimeSpectrum.comap (algebraMap R p.asIdeal.ResidueField)) := by
    rw [PrimeSpectrum.residueField_comap]
    exact Set.mem_singleton p
  refine ⟨PrimeSpectrum.comap f.toRingHom q, ?_⟩
  have hf : f.toRingHom.comp (algebraMap R (wLocalCover R)) =
      algebraMap R p.asIdeal.ResidueField := by
    ext r
    exact f.commutes r
  rw [← PrimeSpectrum.comap_comp_apply, hf]
  exact hq

end Ladic
