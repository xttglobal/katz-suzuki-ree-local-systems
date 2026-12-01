/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.Ideal.Pure
public import Mathlib.RingTheory.Smooth.Fiber

@[expose] public section
namespace Ladic
open scoped TensorProduct

/-- A surjective flat ring map has a pure kernel, by the first isomorphism theorem. -/
theorem pure_kernel_of_flat_surjective {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : f.Flat) (hs : Function.Surjective f) : (RingHom.ker f).Pure := by
  have hq : (Ideal.Quotient.mk (RingHom.ker f)).Flat := by
    rw [← RingHom.quotientKerEquivOfSurjective_symm_comp hs]
    exact hf.comp (.of_bijective (f.quotientKerEquivOfSurjective hs).symm.bijective)
  exact (RingHom.flat_algebraMap_iff).mp hq

/-- The diagonal ideal of a weakly étale algebra is pure. -/
theorem weaklyEtale_diagonal_ideal_pure (R S : Type*) [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.WeaklyEtale R S] : (KaehlerDifferential.ideal R S).Pure := by
  have hs : Function.Surjective (Algebra.TensorProduct.lmul' R (S := S)) :=
    fun s => ⟨s ⊗ₜ[R] 1, by simp⟩
  exact pure_kernel_of_flat_surjective (Algebra.TensorProduct.lmul' R (S := S)).toRingHom
    (Algebra.WeaklyEtale.flat_lmul' R S) hs

/-- Weakly étale algebras have zero Kähler differentials.
This is the formally unramified consequence of Bhatt–Scholze, Proposition 2.3.3(2). -/
theorem weaklyEtale_formallyUnramified (R S : Type*) [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.WeaklyEtale R S] : Algebra.FormallyUnramified R S := by
  haveI := weaklyEtale_diagonal_ideal_pure R S
  exact ⟨(Ideal.cotangent_subsingleton_iff _).mpr
    (Ideal.isIdempotentElem_of_pure (KaehlerDifferential.ideal R S))⟩

/-- Bhatt–Scholze, Proposition 2.3.3(3): finite presentation upgrades weak étaleness. -/
theorem weaklyEtale_etale_of_finitePresentation (R S : Type*) [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.WeaklyEtale R S] [Algebra.FinitePresentation R S] :
    Algebra.Etale R S := by
  haveI := weaklyEtale_formallyUnramified R S
  exact Algebra.Etale.of_formallyUnramified_of_flat

theorem etale_iff_weaklyEtale_and_finitePresentation (R S : Type*) [CommRing R] [CommRing S]
    [Algebra R S] : Algebra.Etale R S ↔
      Algebra.WeaklyEtale R S ∧ Algebra.FinitePresentation R S := by
  constructor
  · intro h
    exact ⟨inferInstance, inferInstance⟩
  · rintro ⟨h, hp⟩
    exact weaklyEtale_etale_of_finitePresentation R S

end Ladic
