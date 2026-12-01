/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.HenselianFiniteIdempotent
public import Mathlib.RingTheory.Spectrum.Maximal.Basic

@[expose] public section
open IsLocalRing
universe u v
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- Quotienting by the complement of an isolating idempotent gives a
local ring. This purely algebraic step does not require henselianity. -/
theorem idempotent_quotient_isLocalRing (S : Type v) [CommRing S]
    (M : Ideal S) [M.IsMaximal] (e : S) (he : IsIdempotentElem e) (heM : e ∉ M)
    (hiso : ∀ N : Ideal S, N.IsMaximal → e ∉ N → N = M) :
    IsLocalRing (S ⧸ Ideal.span {1 - e}) := by
  let J : Ideal S := Ideal.span {1 - e}
  have hJ : J ≤ M := by
    apply (Ideal.span_singleton_le_iff_mem M).mpr
    have hz : e * (1 - e) = 0 := by rw [mul_sub, mul_one, he.eq, sub_self]
    exact ((inferInstance : M.IsPrime).mem_or_mem (hz ▸ M.zero_mem)).resolve_left heM
  have hne : J ≠ ⊤ := fun h => (inferInstance : M.IsMaximal).ne_top
    (top_le_iff.mp (h ▸ hJ))
  haveI : Nontrivial (S ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr hne
  have hN (N : MaximalSpectrum (S ⧸ J)) :
      N.asIdeal.comap (Ideal.Quotient.mk J) = M := by
    haveI := Ideal.comap_isMaximal_of_surjective (Ideal.Quotient.mk J)
      Ideal.Quotient.mk_surjective (K := N.asIdeal)
    apply hiso _ inferInstance
    intro hen
    have hc : 1 - e ∈ N.asIdeal.comap (Ideal.Quotient.mk J) := by
      change Ideal.Quotient.mk J (1 - e) ∈ N.asIdeal
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))]
      exact N.asIdeal.zero_mem
    have hone := (N.asIdeal.comap (Ideal.Quotient.mk J)).add_mem hc hen
    exact (inferInstance : (N.asIdeal.comap (Ideal.Quotient.mk J)).IsPrime).one_notMem
      (by simpa using hone)
  haveI : Subsingleton (MaximalSpectrum (S ⧸ J)) := ⟨fun N N' => by
    apply MaximalSpectrum.ext
    exact Ideal.comap_injective_of_surjective (Ideal.Quotient.mk J)
      Ideal.Quotient.mk_surjective ((hN N).trans (hN N').symm)⟩
  exact IsLocalRing.of_singleton_maximalSpectrum

/-- Every maximal ideal in a finite algebra over a henselian local ring
has an explicit finite local quotient factor and a complementary factor. -/
theorem henselian_finite_local_factor (R : Type u) (S : Type v)
    [CommRing R] [HenselianLocalRing R] [CommRing S] [Algebra R S] [Module.Finite R S]
    (M : Ideal S) [M.IsMaximal] :
    ∃ e : S, IsIdempotentElem e ∧ e ∉ M ∧
      IsLocalRing (S ⧸ Ideal.span {1 - e}) ∧
      Module.Finite R (S ⧸ Ideal.span {1 - e}) ∧
      Nonempty (S ≃ₐ[R] (S ⧸ Ideal.span {1 - e}) × (S ⧸ Ideal.span {e})) := by
  obtain ⟨e, he, hem, hi⟩ := henselian_finite_isolating_idempotent R S M
  refine ⟨e, he, hem, idempotent_quotient_isLocalRing S M e he hem hi,
    inferInstance, ⟨AlgEquiv.prodQuotientOfIsIdempotentElem R he.one_sub he
      (by simp) ?_⟩⟩
  rw [sub_mul, one_mul, he.eq, sub_self]

end Ladic
