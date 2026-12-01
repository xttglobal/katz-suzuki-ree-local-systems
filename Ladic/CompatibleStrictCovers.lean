/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.CompatibleResidueFields
public import Ladic.NeighborhoodChangeBase
public import Ladic.NeighborhoodMaximal
public import Ladic.AffineSpectralMap

@[expose] public section
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- The source cover for a compatible pair of strict covers. -/
noncomputable def compatibleStrictSource (R B : Type u) [CommRing R] [CommRing B]
    [Algebra R B] : CommAlgCat.{u} R :=
  etaleNeighborhoodColimit R (∀ i, compatibleResidueField R B i)

/-- The enlarged source coordinate family still gives a faithfully flat
ind-étale strict cover, because it contains every source prime coordinate. -/
theorem compatibleStrictSource_properties (R B : Type u) [CommRing R] [CommRing B]
    [Algebra R B] : IsIndEtale R (compatibleStrictSource R B) ∧
      Module.FaithfullyFlat R (compatibleStrictSource R B) ∧
        IsWStrictLocalRing (compatibleStrictSource R B) := by
  let K := compatibleResidueField R B
  letI (i : PrimeSpectrum R ⊕ PrimeSpectrum B) : Algebra R (K i) :=
    compatibleResidueField_algebra R B i
  let S := ∀ i, K i
  have hi := etaleNeighborhoodColimit_isIndEtale R S
  haveI := indEtale_flat R (compatibleStrictSource R B) hi
  refine ⟨hi, ?_, etaleNeighborhoodColimit_fieldProduct_wStrictLocal R K⟩
  apply Module.FaithfullyFlat.of_comap_surjective
  intro p
  letI : Algebra p.asIdeal.ResidueField (K (.inl p)) :=
    inferInstanceAs (Algebra p.asIdeal.ResidueField (SeparableClosure p.asIdeal.ResidueField))
  haveI : Module.FaithfullyFlat p.asIdeal.ResidueField (K (.inl p)) :=
    inferInstanceAs (Module.FaithfullyFlat p.asIdeal.ResidueField
      (SeparableClosure p.asIdeal.ResidueField))
  haveI : IsScalarTower R p.asIdeal.ResidueField (K (.inl p)) :=
    .of_algebraMap_eq (fun _ => rfl)
  let f : compatibleStrictSource R B →ₐ[R] K (.inl p) :=
    (Pi.evalAlgHom R K (.inl p)).comp (etaleNeighborhoodEvaluation R S).hom
  obtain ⟨q, hq⟩ : p ∈ Set.range (PrimeSpectrum.comap (algebraMap R p.asIdeal.ResidueField)) := by
    rw [PrimeSpectrum.residueField_comap]
    exact Set.mem_singleton p
  obtain ⟨q', hq'⟩ :=
    (PrimeSpectrum.comap_surjective_of_faithfullyFlat
      (A := p.asIdeal.ResidueField) (B := K (.inl p))) q
  have hqp : PrimeSpectrum.comap (algebraMap R (K (.inl p))) q' = p := by
    rw [IsScalarTower.algebraMap_eq R p.asIdeal.ResidueField (K (.inl p)),
      PrimeSpectrum.comap_comp_apply, hq']
    exact hq
  refine ⟨PrimeSpectrum.comap f.toRingHom q', ?_⟩
  have hf : f.toRingHom.comp (algebraMap R (compatibleStrictSource R B)) =
      algebraMap R (K (.inl p)) := RingHom.ext (fun r => f.commutes r)
  rw [← PrimeSpectrum.comap_comp_apply, hf]
  exact hqp

/-- Bhatt–Scholze Lemma 2.3.7's compatible diagram: the source and target
are the specified strict covers, and the vertical map preserves maximal
ideals. Its existence does not assert functorial choices of covers. -/
theorem compatibleStrictCover_map (R B : Type u) [CommRing R] [CommRing B]
    [Algebra R B] :
    ∃ g : compatibleStrictSource R B →+* wStrictCover B,
      g.comp (algebraMap R (compatibleStrictSource R B)) =
        (algebraMap B (wStrictCover B)).comp (algebraMap R B) ∧
      ∀ m : Ideal (wStrictCover B), m.IsMaximal → (m.comap g).IsMaximal := by
  let K := compatibleResidueField R B
  letI (i : PrimeSpectrum R ⊕ PrimeSpectrum B) : Algebra R (K i) :=
    compatibleResidueField_algebra R B i
  let S := ∀ i, K i
  let L (q : PrimeSpectrum B) := SeparableClosure q.asIdeal.ResidueField
  letI (q : PrimeSpectrum B) : Algebra B (L q) :=
    Algebra.compHom (L q) (algebraMap B q.asIdeal.ResidueField)
  letI (q : PrimeSpectrum B) : Algebra R (L q) :=
    Algebra.compHom (L q) (algebraMap R B)
  haveI (q : PrimeSpectrum B) : IsScalarTower R B (L q) :=
    .of_algebraMap_eq (fun _ => rfl)
  let T := ∀ q, L q
  haveI : IsScalarTower R B T := inferInstance
  let f : S →ₐ[R] T :=
    { toRingHom := RingHom.pi (fun q => Pi.evalRingHom K (.inr q))
      commutes' := fun _ => rfl }
  obtain ⟨g, hg, hbase⟩ := etaleNeighborhood_changeBase_map R S B T f
  refine ⟨g, hbase, ?_⟩
  intro m hm
  haveI := hm
  exact etaleNeighborhood_map_maximal_of_evaluation_square R S B T
    (fieldProduct_generalized_inverses K) f.toRingHom g hg m

/-- The full compatible-cover statement, including spectrality and
closed-point preservation as required in BS Definition 2.1.1 and Lemma
2.3.7. Both horizontal covers retain ind-étale presentations. -/
theorem compatibleStrictCovers_properties (R B : Type u) [CommRing R] [CommRing B]
    [Algebra R B] :
    IsIndEtale R (compatibleStrictSource R B) ∧
    Module.FaithfullyFlat R (compatibleStrictSource R B) ∧
    IsWStrictLocalRing (compatibleStrictSource R B) ∧
    IsIndEtale B (wStrictCover B) ∧ Module.FaithfullyFlat B (wStrictCover B) ∧
    IsWStrictLocalRing (wStrictCover B) ∧
    ∃ g : compatibleStrictSource R B →+* wStrictCover B,
      g.comp (algebraMap R (compatibleStrictSource R B)) =
        (algebraMap B (wStrictCover B)).comp (algebraMap R B) ∧
      IsSpectralMap (PrimeSpectrum.comap g) ∧
      ∀ x : PrimeSpectrum (wStrictCover B), IsClosed ({x} : Set _) →
        IsClosed ({PrimeSpectrum.comap g x} : Set _) := by
  obtain ⟨hI, hF, hW⟩ := compatibleStrictSource_properties R B
  obtain ⟨hI', hF', hW'⟩ := wStrictCover_properties B
  obtain ⟨g, hg, hm⟩ := compatibleStrictCover_map R B
  refine ⟨hI, hF, hW, hI', hF', hW', g, hg,
    primeSpectrum_comap_isSpectralMap _ _ g, ?_⟩
  intro x hx
  apply (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mpr
  exact hm x.asIdeal ((PrimeSpectrum.isClosed_singleton_iff_isMaximal x).mp hx)

end Ladic
