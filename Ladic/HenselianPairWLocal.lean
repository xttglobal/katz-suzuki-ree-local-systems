/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.SplitOpenCovers
public import Ladic.HenselianPairClopens

@[expose] public section
open TopologicalSpace Set
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- W-locality of an affine spectrum: its closed points form a closed set and
every open cover splits, as in Bhatt–Scholze Definition 2.1.1. -/
def IsWLocalRing (R : Type u) [CommRing R] : Prop :=
  IsClosed {x : PrimeSpectrum R | x.asIdeal.IsMaximal} ∧ HasSplitOpenCovers (PrimeSpectrum R)

/-- A Jacobson quotient contains exactly the same closed points as the original spectrum. -/
theorem jacobson_quotient_image_maximals (R : Type u) [CommRing R]
    (I : Ideal R) (hI : I ≤ Ideal.jacobson ⊥) :
    PrimeSpectrum.comap (Ideal.Quotient.mk I) ''
      {x : PrimeSpectrum (R ⧸ I) | x.asIdeal.IsMaximal} =
        {x : PrimeSpectrum R | x.asIdeal.IsMaximal} := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    haveI : y.asIdeal.IsMaximal := hy
    exact Ideal.comap_isMaximal_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  · intro hx
    haveI : x.asIdeal.IsMaximal := hx
    have hIx : I ≤ x.asIdeal := hI.trans (sInf_le (show (⊥ : Ideal R) ≤ x.asIdeal ∧
      x.asIdeal.IsMaximal from ⟨bot_le, hx⟩))
    have hk : RingHom.ker (Ideal.Quotient.mk I) ≤ x.asIdeal := by simpa using hIx
    let J := x.asIdeal.map (Ideal.Quotient.mk I)
    haveI : J.IsMaximal := Ideal.IsMaximal.map_of_surjective_of_ker_le
      Ideal.Quotient.mk_surjective hk
    refine ⟨⟨J, inferInstance⟩, show J.IsMaximal from inferInstance, ?_⟩
    apply PrimeSpectrum.ext
    exact (Ideal.comap_map_of_surjective (Ideal.Quotient.mk I)
      Ideal.Quotient.mk_surjective x.asIdeal).trans (sup_eq_left.mpr hk)

/-- W-locality ascends across a henselian ideal, with no locality assumption on the ring. -/
theorem henselianPair_wLocal_of_quotient (R : Type u) [CommRing R]
    (I : Ideal R) [HenselianRing R I] (h : IsWLocalRing (R ⧸ I)) : IsWLocalRing R := by
  let f := PrimeSpectrum.comap (Ideal.Quotient.mk I)
  have hf := PrimeSpectrum.isClosedEmbedding_comap_of_surjective (R ⧸ I)
    (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  have hmax := jacobson_quotient_image_maximals R I HenselianRing.jac
  refine ⟨?_, (hasSplitOpenCovers_iff_clopenRefinements _).mpr ?_⟩
  · rw [← hmax]
    exact hf.isClosedMap _ h.1
  · intro ι U hU hc
    obtain ⟨V, hd, hv, hsub⟩ := (hasSplitOpenCovers_iff_clopenRefinements _).mp h.2
      ι (fun i => f ⁻¹' U i) (fun i => (hU i).preimage hf.continuous) (fun x => hc (f x))
    let E := henselianPairClopensOrderIso R I
    let W (i : ι) := E.symm (V i)
    have hpre (i : ι) : f ⁻¹' (W i : Set (PrimeSpectrum R)) = V i :=
      (henselianPairClopensOrderIso_apply R I (W i)).symm.trans
        (congrArg SetLike.coe (E.apply_symm_apply (V i)))
    have hclosedPoint (x : PrimeSpectrum R) :
        ∃ y : PrimeSpectrum (R ⧸ I), x ⤳ f y := by
      obtain ⟨M, hM, hxM⟩ := Ideal.exists_le_maximal x.asIdeal x.isPrime.ne_top
      haveI := hM
      have hm : (⟨M, inferInstance⟩ : PrimeSpectrum R) ∈
          f '' {y : PrimeSpectrum (R ⧸ I) | y.asIdeal.IsMaximal} := by
        change (⟨M, inferInstance⟩ : PrimeSpectrum R) ∈
          PrimeSpectrum.comap (Ideal.Quotient.mk I) ''
            {y : PrimeSpectrum (R ⧸ I) | y.asIdeal.IsMaximal}
        rw [hmax]
        exact hM
      obtain ⟨y, _, hy⟩ := hm
      refine ⟨y, ?_⟩
      rw [hy]
      exact (PrimeSpectrum.le_iff_specializes _ _).mp hxM
    refine ⟨W, ?_, ?_, ?_⟩
    · intro i j hij
      rw [disjoint_iff]
      apply E.injective
      rw [E.map_inf, E.map_bot]
      simpa only [W, E.apply_symm_apply] using disjoint_iff.mp (hd hij)
    · intro x
      obtain ⟨y, hxy⟩ := hclosedPoint x
      obtain ⟨i, hi⟩ := hv y
      have hy : f y ∈ W i := show y ∈ f ⁻¹' (W i : Set (PrimeSpectrum R)) from (hpre i).symm ▸ hi
      exact ⟨i, hxy.mem_open (W i).isOpen hy⟩
    · intro i x hx
      obtain ⟨y, hxy⟩ := hclosedPoint x
      have hy : f y ∈ W i := hxy.mem_closed (W i).isClosed hx
      have hvy : y ∈ V i := by
        change y ∈ (V i : Set (PrimeSpectrum (R ⧸ I)))
        rw [← hpre i]
        exact hy
      exact hxy.mem_open (hU i) (hsub i hvy)

/-- W-locality is unchanged by a henselian quotient (the topological part of BS2.2.13). -/
theorem henselianPair_wLocal_iff_quotient (R : Type u) [CommRing R]
    (I : Ideal R) [HenselianRing R I] : IsWLocalRing R ↔ IsWLocalRing (R ⧸ I) := by
  refine ⟨?_, henselianPair_wLocal_of_quotient R I⟩
  intro h
  have hf := PrimeSpectrum.isClosedEmbedding_comap_of_surjective (R ⧸ I)
    (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  refine ⟨?_, h.2.of_isClosedEmbedding _ hf⟩
  have hm := congrArg (Set.preimage (PrimeSpectrum.comap (Ideal.Quotient.mk I)))
    (jacobson_quotient_image_maximals R I HenselianRing.jac)
  rw [Set.preimage_image_eq _ hf.injective] at hm
  rw [hm]
  exact h.1.preimage hf.continuous

end Ladic
