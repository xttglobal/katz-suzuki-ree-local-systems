/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.StrictHenselianLocal
public import Mathlib.Algebra.Polynomial.Lifts

@[expose] public section
open IsLocalRing Polynomial
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- Henselian local rings remain henselian under surjective local-ring maps. -/
theorem henselianLocal_of_surjective (R S : Type u) [CommRing R] [CommRing S]
    [HenselianLocalRing R] [IsLocalRing S] (f : R →+* S) (hf : Function.Surjective f) :
    HenselianLocalRing S := by
  haveI : IsLocalHom f := hf.isLocalHom
  constructor
  intro p hp b hb hd
  obtain ⟨q, hq, _, hqm⟩ :=
    lifts_and_degree_eq_and_monic (mem_lifts_of_surjective hf p) hp
  obtain ⟨a, rfl⟩ := hf b
  have hv (q : R[X]) (a : R) : (q.map f).eval (f a) = f (q.eval a) := by
    rw [eval_map, eval₂_at_apply]
  have hr : q.eval a ∈ maximalIdeal R := by
    rw [← maximalIdeal_comap f]
    change f (q.eval a) ∈ maximalIdeal S
    simpa only [← hv, hq] using hb
  have hu : IsUnit (q.derivative.eval a) := by
    apply IsUnit.of_map f
    simpa only [← hv, ← derivative_map, hq] using hd
  obtain ⟨c, hc, hca⟩ := HenselianLocalRing.is_henselian q hqm a hr hu
  refine ⟨f c, ?_, ?_⟩
  · change p.eval (f c) = 0
    rw [← hq, hv, hc, map_zero]
  · simpa only [map_sub] using map_nonunit f (c - a) hca

/-- Separably closed fields transport across field isomorphisms. -/
theorem isSepClosed_of_ringEquiv (K L : Type u) [Field K] [Field L] [IsSepClosed K]
    (e : K ≃+* L) : IsSepClosed L := by
  constructor
  intro p hp
  have h := (IsSepClosed.splits_of_separable (p.map e.symm.toRingHom) hp.map).map e.toRingHom
  have he : e.toRingHom.comp e.symm.toRingHom = RingHom.id L :=
    RingHom.ext (fun x => e.apply_symm_apply x)
  simpa only [Polynomial.map_map, he, Polynomial.map_id] using h

/-- A surjection of local rings induces a surjection on residue fields. -/
theorem residueField_map_surjective (R S : Type u) [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (f : R →+* S) [IsLocalHom f]
    (hf : Function.Surjective f) : Function.Surjective (ResidueField.map f) := by
  intro b
  obtain ⟨s, rfl⟩ := residue_surjective b
  obtain ⟨r, rfl⟩ := hf s
  exact ⟨residue R r, ResidueField.map_residue f r⟩

/-- Strictly henselian local rings remain strictly henselian under surjective
maps to nonzero local rings. -/
theorem strictHenselianLocal_of_surjective (R S : Type u) [CommRing R] [CommRing S]
    [StrictHenselianLocalRing R] [IsLocalRing S] (f : R →+* S)
    (hf : Function.Surjective f) : StrictHenselianLocalRing S := by
  haveI : HenselianLocalRing S := henselianLocal_of_surjective R S f hf
  haveI : IsLocalHom f := hf.isLocalHom
  refine { residue_isSepClosed := ?_ }
  exact isSepClosed_of_ringEquiv (ResidueField R) (ResidueField S)
    (RingEquiv.ofBijective (ResidueField.map f)
      ⟨(ResidueField.map f).injective, residueField_map_surjective R S f hf⟩)

end Ladic
