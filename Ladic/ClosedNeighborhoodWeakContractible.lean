/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.AffineWeakContractible

/-! # Weak contractibility of closed neighborhoods

Ordinary localization around a finitely generated closed subset preserves
affine weak contractibility. Given an affine weakly étale cover of the
neighborhood, add the complementary principal opens and split the resulting
cover of the base. Restriction to the neighborhood factors through the
original cover, producing its section. This is Stacks Lemma 61.11.7
(tag 0987). Existence of weakly contractible covers is a separate result.
-/

@[expose] public section
open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme

noncomputable section

universe u

namespace Ladic

variable {A : Type u} [CommRing A] {ι : Type u} (f : ι → A)
    (Y : Scheme.{u})

/-- Replace the neighborhood member of its principal-open cover by a scheme over it. -/
def closedNeighborhoodLiftCoverScheme : Option ι → Scheme.{u}
  | none => Y
  | some i => Spec (CommRingCat.of (Localization.Away (f i)))

instance closedNeighborhoodLiftCoverScheme_isAffine [IsAffine Y] (i : Option ι) :
    IsAffine (closedNeighborhoodLiftCoverScheme f Y i) := by
  cases i with
  | none => exact inferInstanceAs (IsAffine Y)
  | some i => exact inferInstanceAs (IsAffine (Spec (CommRingCat.of (Localization.Away (f i)))))

variable {Y} (p : Y ⟶ closedNeighborhoodScheme (Ideal.span (Set.range f)))

def closedNeighborhoodLiftCoverMap :
    ∀ i, closedNeighborhoodLiftCoverScheme f Y i ⟶ Spec (CommRingCat.of A)
  | none => p ≫ closedNeighborhoodInclusion (Ideal.span (Set.range f))
  | some i => Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away (f i))))

instance closedNeighborhoodLiftCoverMap_weaklyEtale [WeaklyEtale p] (i : Option ι) :
    WeaklyEtale (closedNeighborhoodLiftCoverMap f p i) := by
  cases i with
  | none =>
    change WeaklyEtale (p ≫ closedNeighborhoodInclusion (Ideal.span (Set.range f)))
    infer_instance
  | some i =>
    change WeaklyEtale (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away (f i)))))
    infer_instance

theorem closedNeighborhoodLiftCoverMap_jointlySurjective (hp : Function.Surjective p)
    (x : Spec (CommRingCat.of A)) :
    ∃ i, x ∈ Set.range (closedNeighborhoodLiftCoverMap f p i) := by
  obtain ⟨i, y, hy⟩ := closedNeighborhoodCoverMap_jointlySurjective f x
  cases i with
  | none =>
    obtain ⟨z, hz⟩ := hp y
    exact ⟨none, z, by change closedNeighborhoodInclusion _ (p z) = x; rw [hz]; exact hy⟩
  | some i => exact ⟨some i, y, hy⟩

/-- A section of the enlarged cover restricts to a section of the original neighborhood cover. -/
theorem closedNeighborhood_section_of_liftCover_section
    (s : Spec (CommRingCat.of A) ⟶ ∐ (closedNeighborhoodLiftCoverScheme f Y))
    (hs : s ≫ Sigma.desc (closedNeighborhoodLiftCoverMap f p) = 𝟙 _) :
    ∃ t : closedNeighborhoodScheme (Ideal.span (Set.range f)) ⟶ Y, t ≫ p = 𝟙 _ := by
  let I := Ideal.span (Set.range f)
  let W := closedNeighborhoodLiftCoverScheme f Y
  let a := closedNeighborhoodLiftCoverMap f p
  let j := closedNeighborhoodInclusion I
  have hs' : s ≫ Sigma.desc a = 𝟙 _ := hs
  haveI : IsOpenImmersion (Sigma.ι W none) :=
    inferInstanceAs (IsOpenImmersion ((sigmaOpenCover W).f none))
  have hZ : ∀ q ∈ PrimeSpectrum.zeroLocus
      (I.map (algebraMap A (ClosedNeighborhood I)) : Set (ClosedNeighborhood I)),
      (j ≫ s) q ∈ Set.range (Sigma.ι W none) := by
    intro q hq
    obtain ⟨⟨i, x⟩, hx⟩ := (AlgebraicGeometry.sigmaMk W).surjective ((j ≫ s) q)
    rw [AlgebraicGeometry.sigmaMk_mk] at hx
    cases i with
    | none => exact ⟨x, hx⟩
    | some i =>
      have he : a (some i) x = j q := by
        have h := congrArg (fun z => Sigma.desc a z) hx
        simpa only [← Scheme.Hom.comp_apply, Sigma.ι_desc, Category.assoc, hs',
          Category.comp_id] using h
      have hnot : f i ∉ (a (some i) x).asIdeal := by
        have hr : a (some i) x ∈ Set.range
            (PrimeSpectrum.comap (algebraMap A (Localization.Away (f i)))) := ⟨x, rfl⟩
        rw [PrimeSpectrum.localization_away_comap_range (Localization.Away (f i)) (f i)] at hr
        exact hr
      have hq' : I ≤ (j q).asIdeal := Ideal.map_le_iff_le_comap.mp hq
      exact False.elim (hnot (he.symm ▸ hq' (Ideal.subset_span ⟨i, rfl⟩)))
  obtain ⟨t, ht, _⟩ := exists_unique_factor_open_of_specializes (j ≫ s) (Sigma.ι W none)
    (PrimeSpectrum.zeroLocus (I.map (algebraMap A (ClosedNeighborhood I)) : Set (ClosedNeighborhood I)))
    (closedNeighborhood_specializes_to_closed I) hZ
  refine ⟨t, ?_⟩
  apply (cancel_mono j).mp
  have h := congrArg (fun z => z ≫ Sigma.desc a) ht
  have h' : t ≫ a none = j := by
    simpa only [Category.assoc, Sigma.ι_desc, hs', Category.comp_id] using h
  change t ≫ (p ≫ j) = j at h'
  rw [Category.assoc, Category.id_comp]
  exact h'

/-- Stacks Lemma 61.11.7: a finitely generated closed neighborhood of a
weakly contractible affine scheme is weakly contractible. -/
theorem closedNeighborhood_affineWeaklyContractible [Finite ι]
    [AffineWeaklyContractible (Spec (CommRingCat.of A))] :
    AffineWeaklyContractible (closedNeighborhoodScheme (Ideal.span (Set.range f))) where
  section_exists := by
    intro Y hY p hp hsurj
    obtain ⟨s, hs⟩ := affineWeaklyContractible_split_finite_cover
      (closedNeighborhoodLiftCoverScheme f Y) (closedNeighborhoodLiftCoverMap f p)
      (closedNeighborhoodLiftCoverMap_jointlySurjective f p hsurj)
    exact closedNeighborhood_section_of_liftCover_section f p s hs

/-- The preservation statement for an arbitrary finitely generated ideal. -/
theorem closedNeighborhood_affineWeaklyContractible_of_fg (I : Ideal A) (hI : I.FG)
    [AffineWeaklyContractible (Spec (CommRingCat.of A))] :
    AffineWeaklyContractible (closedNeighborhoodScheme I) := by
  classical
  obtain ⟨s, hs⟩ := hI
  let g : ↥(s : Set A) → A := Subtype.val
  have hg : Ideal.span (Set.range g) = I := by
    simpa only [g, Subtype.range_coe_subtype, Set.setOf_mem_eq] using hs
  rw [← hg]
  exact closedNeighborhood_affineWeaklyContractible g

end Ladic
