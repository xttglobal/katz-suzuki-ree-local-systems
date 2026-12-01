/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.LocalRing.Basic
public import Mathlib.RingTheory.Ideal.Pure

@[expose] public section
namespace Ladic
open Polynomial

/-- Idempotents are integral, being roots of X(X-1). -/
theorem idempotent_isIntegral (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
    {e : S} (he : IsIdempotentElem e) : IsIntegral R e := by
  refine ⟨X * (X - C 1), monic_X.mul (monic_X_sub_C 1), ?_⟩
  simp [mul_sub, he.eq]

/-- A local ring has no nontrivial idempotents. -/
theorem local_idempotent_eq_zero_or_one (R : Type*) [CommRing R] [IsLocalRing R]
    {e : R} (he : IsIdempotentElem e) : e = 0 ∨ e = 1 := by
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self e with h | h
  · right
    have hz : 1 - e = 0 := h.mul_left_eq_zero.mp he.one_sub_mul_self
    exact (sub_eq_zero.mp hz).symm
  · left
    exact h.mul_left_eq_zero.mp he.mul_one_sub_self

/-- Idempotents in an integral-closure extension of a local ring
descend and must be zero or one. -/
theorem integrallyClosed_local_idempotent (R S : Type*)
    [CommRing R] [CommRing S] [Algebra R S] [IsLocalRing R]
    [IsIntegrallyClosedIn R S] {e : S} (he : IsIdempotentElem e) : e = 0 ∨ e = 1 := by
  obtain ⟨r, hr⟩ := IsIntegrallyClosedIn.algebraMap_eq_of_integral
    (idempotent_isIntegral R S he)
  have hri : IsIdempotentElem r := by
    apply IsIntegralClosure.algebraMap_injective R R S
    simpa only [map_mul, hr] using he.eq
  rcases local_idempotent_eq_zero_or_one R hri with h | h
  · left
    simpa [h] using hr.symm
  · right
    simpa [h] using hr.symm

/-- A nontrivial ring with pure ideals and only trivial idempotents is
a field. Apply the idempotent-generator theorem to each principal ideal. -/
theorem isField_of_pure_ideals_of_trivial_idempotents (R : Type*)
    [CommRing R] [Nontrivial R] (hp : ∀ I : Ideal R, I.Pure)
    (he : ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1) : IsField R := by
  refine ⟨⟨0, 1, zero_ne_one⟩, mul_comm, ?_⟩
  intro x hx
  let I : Ideal R := Ideal.span {x}
  haveI : I.Pure := hp I
  obtain ⟨e, hei, hI⟩ := (Ideal.isIdempotentElem_iff_of_fg I (Submodule.fg_span_singleton x)).mp
    (Ideal.isIdempotentElem_of_pure I)
  rcases he e hei with h | h
  · have hzero : I = ⊥ := by simpa [h] using hI
    have hmem : x ∈ I := Ideal.subset_span rfl
    rw [hzero] at hmem
    exact (hx hmem).elim
  · have htop : I = ⊤ := by simpa [h] using hI
    exact (Ideal.span_singleton_eq_top.mp htop).exists_right_inv

end Ladic
