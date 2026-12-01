/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.HenselianPairWLocal
public import Ladic.HenselianPairFactors
public import Ladic.HenselianPairDecomposition

@[expose] public section
open TopologicalSpace Set
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- Compact spaces with split covers have finite disjoint clopen refinements. -/
theorem HasSplitOpenCovers.finite_clopen_refinement {X : Type u}
    [TopologicalSpace X] [CompactSpace X] (h : HasSplitOpenCovers X)
    {ι : Type u} (U : ι → Set X) (hU : ∀ i, IsOpen (U i))
    (hc : ∀ x, ∃ i, x ∈ U i) :
    ∃ t : Finset ι, ∃ V : t → Clopens X,
      Pairwise (fun i j => Disjoint (V i) (V j)) ∧
      (∀ x, ∃ i, x ∈ V i) ∧ ∀ i, (V i : Set X) ⊆ U i.1 := by
  classical
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hU
    (fun x _ => Set.mem_iUnion.mpr (hc x))
  have htc (x : X) : ∃ i : t, x ∈ U i.1 := by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (ht (Set.mem_univ x))
    obtain ⟨hit, hx⟩ := Set.mem_iUnion.mp hi
    exact ⟨⟨i, hit⟩, hx⟩
  exact ⟨t, (hasSplitOpenCovers_iff_clopenRefinements X).mp h
    t (fun i => U i.1) (fun i => hU i.1) htc⟩

/-- A finite disjoint clopen cover is a complete orthogonal family of idempotents. -/
theorem clopen_cover_completeOrthogonal (R : Type u) [CommRing R]
    {ι : Type u} [Fintype ι] (V : ι → Clopens (PrimeSpectrum R))
    (hd : Pairwise (fun i j => Disjoint (V i) (V j)))
    (hc : ∀ x, ∃ i, x ∈ V i) :
    CompleteOrthogonalIdempotents
      (fun i => (PrimeSpectrum.isIdempotentElemEquivClopens.symm (V i)).1) := by
  classical
  let E := PrimeSpectrum.isIdempotentElemEquivClopens (R := R)
  let e (i : ι) := (E.symm (V i)).1
  have he (i : ι) : IsIdempotentElem (e i) := (E.symm (V i)).2
  have ho : OrthogonalIdempotents e := ⟨he, by
    intro i j hij
    have hh := congrArg (fun s : Clopens (PrimeSpectrum R) => (E.symm s).1)
      (disjoint_iff.mp (hd hij))
    simpa only [E, PrimeSpectrum.isIdempotentElemEquivClopens_symm_inf,
      PrimeSpectrum.isIdempotentElemEquivClopens_symm_bot] using hh⟩
  refine ⟨ho, ?_⟩
  apply PrimeSpectrum.basicOpen_injOn_isIdempotentElem ho.isIdempotentElem_sum IsIdempotentElem.one
  rw [PrimeSpectrum.basicOpen_one]
  apply top_unique
  intro x _ hx
  obtain ⟨i, hi⟩ := hc x
  have hn : e i ∉ x.asIdeal := by
    have hh := PrimeSpectrum.basicOpen_isIdempotentElemEquivClopens_symm (V i)
    exact show x ∈ PrimeSpectrum.basicOpen (e i) from hh.symm ▸ hi
  apply hn
  have hs := x.asIdeal.mul_mem_left (e i) hx
  simpa only [ho.mul_sum_of_mem (Finset.mem_univ i)] using hs

/-- A split affine open cover has a finite algebraic partition subordinate to it. -/
theorem splitCover_idempotent_refinement (R : Type u) [CommRing R]
    (h : HasSplitOpenCovers (PrimeSpectrum R)) {ι : Type u}
    (U : ι → Set (PrimeSpectrum R)) (hU : ∀ i, IsOpen (U i))
    (hc : ∀ x, ∃ i, x ∈ U i) :
    ∃ t : Finset ι, ∃ e : t → R, CompleteOrthogonalIdempotents e ∧
      ∀ i, (PrimeSpectrum.basicOpen (e i) : Set (PrimeSpectrum R)) ⊆ U i.1 := by
  obtain ⟨t, V, hd, hv, hs⟩ := h.finite_clopen_refinement U hU hc
  refine ⟨t, _, clopen_cover_completeOrthogonal R V hd hv, ?_⟩
  intro i
  rw [show (PrimeSpectrum.basicOpen
    (PrimeSpectrum.isIdempotentElemEquivClopens.symm (V i)).1 : Set (PrimeSpectrum R)) =
      (V i : Set (PrimeSpectrum R)) from congrArg SetLike.coe
        (PrimeSpectrum.basicOpen_isIdempotentElemEquivClopens_symm (V i))]
  exact hs i

/-- A basic-open containment makes the denominator invertible on the corresponding factor. -/
theorem isUnit_quotient_one_sub_of_basicOpen_le (R : Type u) [CommRing R] (e s : R)
    (h : PrimeSpectrum.basicOpen e ≤ PrimeSpectrum.basicOpen s) :
    IsUnit (Ideal.Quotient.mk (Ideal.span {1 - e}) s) := by
  let q := Ideal.Quotient.mk (Ideal.span {1 - e})
  have he : q e = 1 := by
    have hz : q (1 - e) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.subset_span (Set.mem_singleton _))
    exact (sub_eq_zero.mp (by simpa only [map_sub, map_one] using hz)).symm
  obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp
    ((PrimeSpectrum.basicOpen_le_basicOpen_iff e s).mp h)
  have hd : s ∣ e ^ n := Ideal.mem_span_singleton.mp hn
  apply isUnit_iff_dvd_one.mpr
  simpa only [map_pow, he, one_pow] using map_dvd q hd

/-- The canonical product decomposition is an algebra equivalence with the quotient maps. -/
noncomputable def completeOrthogonal_factorAlgEquiv (R : Type u) [CommRing R]
    {ι : Type u} [Fintype ι] (e : ι → R) (he : CompleteOrthogonalIdempotents e) :
    R ≃ₐ[R] ∀ i, R ⧸ Ideal.span {1 - e i} :=
  AlgEquiv.ofBijective (AlgHom.pi (fun i => Ideal.Quotient.mkₐ R (Ideal.span {1 - e i})))
    he.bijective_pi

/-- Covers on a w-local henselian quotient lift to a finite partition by henselian factors. -/
theorem henselianPair_cover_factors (R : Type u) [CommRing R] (I : Ideal R)
    [HenselianRing R I] (h : IsWLocalRing (R ⧸ I)) {ι : Type u}
    (U : ι → Set (PrimeSpectrum (R ⧸ I))) (hU : ∀ i, IsOpen (U i))
    (hc : ∀ x, ∃ i, x ∈ U i) :
    ∃ t : Finset ι, ∃ d : t → R, CompleteOrthogonalIdempotents d ∧
      (∀ i, (PrimeSpectrum.basicOpen (Ideal.Quotient.mk I (d i)) :
        Set (PrimeSpectrum (R ⧸ I))) ⊆ U i.1) ∧
      ∀ i, HenselianRing (R ⧸ Ideal.span {1 - d i})
        (I.map (Ideal.Quotient.mk (Ideal.span {1 - d i}))) := by
  obtain ⟨t, e, he, hs⟩ := splitCover_idempotent_refinement (R ⧸ I) h.2 U hU hc
  obtain ⟨d, ⟨hd, hmap⟩, _⟩ := henselianPair_completeOrthogonal_lift R I e he
  refine ⟨t, d, hd, ?_, ?_⟩
  · intro i
    rw [hmap]
    exact hs i
  · intro i
    exact henselianPair_idempotent_quotient R I (1 - d i) (hd.idem i).one_sub

end Ladic
