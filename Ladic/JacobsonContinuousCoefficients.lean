/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.HenselianPairWLocal
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.Separation.Basic

@[expose] public section
open TopologicalSpace Set
universe u v
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- A closed point in a space with split open covers has arbitrarily small
clopen neighborhoods. This is the elementary topological part of w-locality. -/
theorem splitOpenCovers_clopen_at_closedPoint {X : Type u} [TopologicalSpace X]
    (hX : HasSplitOpenCovers X) (x : X) (hx : IsClosed ({x} : Set X))
    (U : Set X) (hU : IsOpen U) (hxu : x ∈ U) :
    ∃ V : Clopens X, x ∈ V ∧ (V : Set X) ⊆ U := by
  classical
  let W (i : ULift.{u} Bool) : Set X := cond i.down ({x} : Set X)ᶜ U
  have hW (i) : IsOpen (W i) := by
    rcases i with ⟨b⟩
    cases b
    · exact hU
    · exact hx.isOpen_compl
  have hc (y : X) : ∃ i, y ∈ W i := by
    by_cases hy : y = x
    · exact ⟨⟨false⟩, hy ▸ hxu⟩
    · exact ⟨⟨true⟩, hy⟩
  obtain ⟨V, _, hv, hsub⟩ := (hasSplitOpenCovers_iff_clopenRefinements X).mp hX
    (ULift.{u} Bool) W hW hc
  obtain ⟨i, hi⟩ := hv x
  have hif : i.down = false := by
    cases hb : i.down
    · rfl
    · have hh := hsub i hi
      exact False.elim ((show x ≠ x from by simpa [W, hb] using hh) rfl)
  exact ⟨V i, hi, by simpa only [W, hif, cond_false] using hsub i⟩

/-- The maximal specialization exists for every prime of an arbitrary ring. -/
noncomputable def spectrumMaximalSpecialization (R : Type u) [CommRing R]
    (p : PrimeSpectrum R) : PrimeSpectrum R :=
  ⟨(Ideal.exists_le_maximal p.asIdeal p.isPrime.ne_top).choose,
    (Ideal.exists_le_maximal p.asIdeal p.isPrime.ne_top).choose_spec.1.isPrime⟩

theorem spectrumMaximalSpecialization_isMaximal (R : Type u) [CommRing R]
    (p : PrimeSpectrum R) : (spectrumMaximalSpecialization R p).asIdeal.IsMaximal :=
  (Ideal.exists_le_maximal p.asIdeal p.isPrime.ne_top).choose_spec.1

theorem specializes_spectrumMaximalSpecialization (R : Type u) [CommRing R]
    (p : PrimeSpectrum R) : p ⤳ spectrumMaximalSpecialization R p :=
  (PrimeSpectrum.le_iff_specializes _ _).mp
    (Ideal.exists_le_maximal p.asIdeal p.isPrime.ne_top).choose_spec.2

/-- On a spectrum with split open covers, taking a maximal specialization
is continuous. In particular continuous functions into a T1 space factor
through the closed points. -/
theorem spectrumMaximalSpecialization_continuous (R : Type u) [CommRing R]
    (hR : HasSplitOpenCovers (PrimeSpectrum R)) :
    Continuous (spectrumMaximalSpecialization R) := by
  rw [continuous_def]
  intro U hU
  rw [isOpen_iff_forall_mem_open]
  intro p hp
  obtain ⟨V, hm, hVU⟩ := splitOpenCovers_clopen_at_closedPoint hR
    (spectrumMaximalSpecialization R p)
    ((PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mpr
      (spectrumMaximalSpecialization_isMaximal R p)) U hU hp
  refine ⟨V, ?_, V.isOpen,
    (specializes_spectrumMaximalSpecialization R p).mem_open V.isOpen hm⟩
  intro q hq
  exact hVU ((specializes_spectrumMaximalSpecialization R q).mem_closed V.isClosed hq)

/-- The maximal-specialization map lifts continuously to every Jacobson
closed subscheme. No henselian assumption is needed for this topological fact. -/
noncomputable def jacobsonClosedSpecialization (R : Type u) [CommRing R]
    (I : Ideal R) (hI : I ≤ Ideal.jacobson ⊥) (p : PrimeSpectrum R) :
    PrimeSpectrum (R ⧸ I) := by
  have hm : spectrumMaximalSpecialization R p ∈
      PrimeSpectrum.comap (Ideal.Quotient.mk I) ''
        {x : PrimeSpectrum (R ⧸ I) | x.asIdeal.IsMaximal} := by
    rw [jacobson_quotient_image_maximals R I hI]
    exact spectrumMaximalSpecialization_isMaximal R p
  exact hm.choose

theorem jacobsonClosedSpecialization_comap (R : Type u) [CommRing R]
    (I : Ideal R) (hI : I ≤ Ideal.jacobson ⊥) (p : PrimeSpectrum R) :
    PrimeSpectrum.comap (Ideal.Quotient.mk I) (jacobsonClosedSpecialization R I hI p) =
      spectrumMaximalSpecialization R p := by
  exact (show spectrumMaximalSpecialization R p ∈
      PrimeSpectrum.comap (Ideal.Quotient.mk I) ''
        {x : PrimeSpectrum (R ⧸ I) | x.asIdeal.IsMaximal} from by
      rw [jacobson_quotient_image_maximals R I hI]
      exact spectrumMaximalSpecialization_isMaximal R p).choose_spec.2

theorem jacobsonClosedSpecialization_continuous (R : Type u) [CommRing R]
    (hR : HasSplitOpenCovers (PrimeSpectrum R))
    (I : Ideal R) (hI : I ≤ Ideal.jacobson ⊥) :
    Continuous (jacobsonClosedSpecialization R I hI) := by
  apply (PrimeSpectrum.isClosedEmbedding_comap_of_surjective (R ⧸ I)
    (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective).isEmbedding.isInducing.continuous_iff.mpr
  have he : PrimeSpectrum.comap (Ideal.Quotient.mk I) ∘
      jacobsonClosedSpecialization R I hI = spectrumMaximalSpecialization R :=
    funext (jacobsonClosedSpecialization_comap R I hI)
  rw [he]
  exact spectrumMaximalSpecialization_continuous R hR

/-- Restriction of continuous coefficients to a Jacobson quotient of a
split-open-cover ring is a ring isomorphism for T1 coefficients. Its
inverse extends a function along maximal specialization. This applies to
Hausdorff adic coefficient rings and does not assume discreteness. -/
noncomputable def jacobsonContinuousCoefficientsEquiv (R : Type u) [CommRing R]
    (hR : HasSplitOpenCovers (PrimeSpectrum R))
    (I : Ideal R) (hI : I ≤ Ideal.jacobson ⊥)
    (K : Type v) [CommRing K] [TopologicalSpace K] [IsTopologicalRing K] [T1Space K] :
    C(PrimeSpectrum R, K) ≃+* C(PrimeSpectrum (R ⧸ I), K) where
  toFun f := f.comp ⟨PrimeSpectrum.comap (Ideal.Quotient.mk I), PrimeSpectrum.continuous_comap _⟩
  invFun f := f.comp ⟨jacobsonClosedSpecialization R I hI,
    jacobsonClosedSpecialization_continuous R hR I hI⟩
  left_inv f := by
    ext p
    change f (PrimeSpectrum.comap (Ideal.Quotient.mk I)
      (jacobsonClosedSpecialization R I hI p)) = f p
    rw [jacobsonClosedSpecialization_comap]
    exact ((specializes_spectrumMaximalSpecialization R p).map f.continuous).eq.symm
  right_inv f := by
    ext p
    change f (jacobsonClosedSpecialization R I hI
      (PrimeSpectrum.comap (Ideal.Quotient.mk I) p)) = f p
    have hs : p ⤳ jacobsonClosedSpecialization R I hI
        (PrimeSpectrum.comap (Ideal.Quotient.mk I) p) := by
      apply (PrimeSpectrum.isClosedEmbedding_comap_of_surjective (R ⧸ I)
        (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective).isEmbedding.isInducing.specializes_iff.mp
      rw [jacobsonClosedSpecialization_comap]
      exact specializes_spectrumMaximalSpecialization R _
    exact (hs.map f.continuous).eq.symm
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

end Ladic
