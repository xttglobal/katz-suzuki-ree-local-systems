/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.WStrictLocalCriterion
public import Ladic.HenselianSurjective

@[expose] public section
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- W-locality passes through arbitrary surjective ring maps: the affine
closed-subspace case of Bhatt–Scholze Lemma 2.1.3. -/
theorem wLocal_of_surjective (R S : Type u) [CommRing R] [CommRing S]
    (hR : IsWLocalRing R) (f : R →+* S) (hf : Function.Surjective f) :
    IsWLocalRing S := by
  have he := PrimeSpectrum.isClosedEmbedding_comap_of_surjective S f hf
  refine ⟨?_, hR.2.of_isClosedEmbedding _ he⟩
  have hmax : {x : PrimeSpectrum S | x.asIdeal.IsMaximal} =
      PrimeSpectrum.comap f ⁻¹' {x : PrimeSpectrum R | x.asIdeal.IsMaximal} := by
    ext x
    constructor
    · intro hx
      haveI : x.asIdeal.IsMaximal := hx
      exact Ideal.comap_isMaximal_of_surjective f hf
    · intro hx
      change x.asIdeal.IsMaximal
      haveI : (x.asIdeal.comap f).IsMaximal := hx
      have hk : RingHom.ker f ≤ x.asIdeal.comap f := Ideal.comap_mono bot_le
      have hm := Ideal.IsMaximal.map_of_surjective_of_ker_le hf hk
      simpa only [Ideal.map_comap_of_surjective f hf] using hm
  rw [hmax]
  exact hR.1.preimage he.continuous

/-- W-strict locality passes through arbitrary surjective ring maps. Maximal
localizations are quotients and strict henselianity descends. -/
theorem wStrictLocal_of_surjective (R S : Type u) [CommRing R] [CommRing S]
    (hR : IsWStrictLocalRing R) (f : R →+* S) (hf : Function.Surjective f) :
    IsWStrictLocalRing S := by
  have hS := wLocal_of_surjective R S hR.1 f hf
  apply wStrictLocal_of_strictHenselian_maximal S hS
  intro n hn
  let m := n.comap f
  haveI : m.IsMaximal := Ideal.comap_isMaximal_of_surjective f hf
  haveI : StrictHenselianLocalRing (Localization.AtPrime m) :=
    wStrictLocal_strictHenselian_maximal R hR m
  let g := Localization.localRingHom m n f rfl
  apply strictHenselianLocal_of_surjective (Localization.AtPrime m)
    (Localization.AtPrime n) g
  intro z
  obtain ⟨s, rfl⟩ := splitOpenCovers_localization_surjective S hS.2 n z
  obtain ⟨r, rfl⟩ := hf s
  exact ⟨algebraMap R (Localization.AtPrime m) r,
    Localization.localRingHom_to_map m n f rfl r⟩

/-- Bhatt–Scholze Lemma 2.2.15, including the zero quotient:
every quotient of a w-strictly local ring is w-strictly local. -/
theorem wStrictLocal_quotient (R : Type u) [CommRing R]
    (hR : IsWStrictLocalRing R) (I : Ideal R) : IsWStrictLocalRing (R ⧸ I) :=
  wStrictLocal_of_surjective R (R ⧸ I) hR (Ideal.Quotient.mk I)
    Ideal.Quotient.mk_surjective

end Ladic
