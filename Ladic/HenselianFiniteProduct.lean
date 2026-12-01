/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.HenselianFiniteLocalFactor
public import Mathlib.RingTheory.Jacobson.Ideal

@[expose] public section
open IsLocalRing
universe u v
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- A finite algebra over a local ring has finitely many maximal ideals. -/
theorem finite_maximalSpectrum_of_finite_local (R : Type u) (S : Type v)
    [CommRing R] [IsLocalRing R] [CommRing S] [Algebra R S] [Module.Finite R S] :
    Finite (MaximalSpectrum S) := by
  haveI : Finite ((maximalIdeal R).primesOver S) :=
    (Algebra.QuasiFinite.finite_primesOver (R := R) (S := S) (maximalIdeal R)).to_subtype
  let f : MaximalSpectrum S → (maximalIdeal R).primesOver S := fun M =>
    ⟨M.asIdeal, M.isMaximal.isPrime,
      ⟨(eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal M.asIdeal)).symm⟩⟩
  exact Finite.of_injective f (fun M N h => MaximalSpectrum.ext (congrArg Subtype.val h))

/-- An idempotent lying in every maximal ideal vanishes. -/
theorem idempotent_eq_zero_of_mem_all_maximal {S : Type v} [CommRing S]
    (e : S) (he : IsIdempotentElem e) (h : ∀ M : MaximalSpectrum S, e ∈ M.asIdeal) : e = 0 := by
  have hj : e ∈ Ideal.jacobson (⊥ : Ideal S) := by
    rw [Ideal.jacobson, Ideal.mem_sInf]
    intro M hM
    exact h ⟨M, hM.2⟩
  have hu : IsUnit (1 - e) := by
    simpa [sub_eq_add_neg, add_comm] using (Ideal.mem_jacobson_bot.mp hj) (-1)
  apply hu.mul_left_eq_zero.mp
  rw [mul_sub, mul_one, he.eq, sub_self]

/-- A finite family of idempotents, each isolating its own maximal ideal,
is complete orthogonal. -/
theorem completeOrthogonalIdempotents_of_isolating {S : Type v} [CommRing S]
    [Fintype (MaximalSpectrum S)] (e : MaximalSpectrum S → S)
    (he : ∀ M, IsIdempotentElem (e M)) (hem : ∀ M, e M ∉ M.asIdeal)
    (hi : ∀ M N : MaximalSpectrum S, e M ∉ N.asIdeal → N = M) :
    CompleteOrthogonalIdempotents e := by
  classical
  have hmem (M N : MaximalSpectrum S) (h : M ≠ N) : e M ∈ N.asIdeal := by
    by_contra hn
    exact h (hi M N hn).symm
  have ho : OrthogonalIdempotents e := ⟨he, fun M N hMN => by
    apply idempotent_eq_zero_of_mem_all_maximal _ ((he M).mul (he N))
    intro Q
    by_cases hMQ : M = Q
    · subst Q
      exact M.asIdeal.mul_mem_left _ (hmem N M hMN.symm)
    · exact Q.asIdeal.mul_mem_right _ (hmem M Q hMQ)⟩
  refine ⟨ho, ?_⟩
  have hz : 1 - ∑ M, e M = 0 := by
    apply idempotent_eq_zero_of_mem_all_maximal _ ho.isIdempotentElem_sum.one_sub
    intro M
    have hc : 1 - e M ∈ M.asIdeal := by
      have hzero : e M * (1 - e M) = 0 := by
        rw [mul_sub, mul_one, (he M).eq, sub_self]
      exact (M.isMaximal.isPrime.mem_or_mem (hzero ▸ M.asIdeal.zero_mem)).resolve_left (hem M)
    have hval : ∀ N, Ideal.Quotient.mk M.asIdeal (e N) = if N = M then 1 else 0 := by
      intro N
      by_cases hNM : N = M
      · subst N
        rw [if_pos rfl]
        have hz : 1 - Ideal.Quotient.mk M.asIdeal (e M) = 0 := by
          simpa only [map_sub, map_one] using Ideal.Quotient.eq_zero_iff_mem.mpr hc
        exact (sub_eq_zero.mp hz).symm
      · rw [if_neg hNM]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (hmem N M hNM)
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    simp only [map_sub, map_one, map_sum, hval]
    simp
  exact (sub_eq_zero.mp hz).symm

/-- Stacks 04GG (1) ⇒ (10): a finite algebra over a henselian local ring
is a finite product of local rings, each finite over the base. -/
theorem henselian_finite_product_local (R : Type u) (S : Type v)
    [CommRing R] [HenselianLocalRing R] [CommRing S] [Algebra R S] [Module.Finite R S] :
    ∃ (_ : Fintype (MaximalSpectrum S)) (e : MaximalSpectrum S → S),
      (∀ M, IsLocalRing (S ⧸ Ideal.span {1 - e M})) ∧
      (∀ M, Module.Finite R (S ⧸ Ideal.span {1 - e M})) ∧
      Nonempty (S ≃ₐ[R] ∀ M, S ⧸ Ideal.span {1 - e M}) := by
  classical
  haveI := finite_maximalSpectrum_of_finite_local R S
  letI : Fintype (MaximalSpectrum S) := Fintype.ofFinite _
  choose e he hem hi using fun M : MaximalSpectrum S =>
    henselian_finite_isolating_idempotent R S M.asIdeal
  have hc := completeOrthogonalIdempotents_of_isolating e he hem
    (fun M N hn => MaximalSpectrum.ext (hi M N.asIdeal N.isMaximal hn))
  refine ⟨inferInstance, e,
    fun M => idempotent_quotient_isLocalRing S M.asIdeal (e M) (he M) (hem M) (hi M),
    fun _ => inferInstance, ?_⟩
  exact ⟨AlgEquiv.ofBijective
    (AlgHom.pi fun M => Ideal.Quotient.mkₐ R (Ideal.span {1 - e M})) hc.bijective_pi⟩

end Ladic
