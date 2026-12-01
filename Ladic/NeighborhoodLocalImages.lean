/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.IdempotentLocalEquality
public import Ladic.NeighborhoodPartitions
public import Ladic.IndEtaleEvaluationSection

@[expose] public section
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- Local representability through an ind-étale algebra makes
neighborhood evaluation surjective when the target has split covers. -/
theorem etaleNeighborhoodEvaluation_surjective_of_local_images
    (R C T : Type u) [CommRing R] [CommRing C] [CommRing T]
    [Algebra R C] [Algebra R T] (hC : IsIndEtale R C)
    (hT : HasSplitOpenCovers (PrimeSpectrum T)) (f : C →ₐ[R] T)
    (hloc : ∀ b : T, ∀ q : Ideal T, q.IsMaximal →
      ∃ c : C, ∃ t : T, t ∉ q ∧ t * (b - f c) = 0) :
    Function.Surjective (etaleNeighborhoodEvaluation R T).hom := by
  classical
  let ev := (etaleNeighborhoodEvaluation R T).hom
  obtain ⟨g, hg⟩ := (indEtaleNeighborhoodEvaluation_algHom_bijective R T C hC).surjective f
  intro b
  let I := {ct : C × T // ct.2 * (b - f ct.1) = 0}
  let U (i : I) : Set (PrimeSpectrum T) := PrimeSpectrum.basicOpen i.1.2
  have hc (x : PrimeSpectrum T) : ∃ i, x ∈ U i := by
    obtain ⟨q, hq, hxq⟩ := Ideal.exists_le_maximal x.asIdeal x.isPrime.ne_top
    obtain ⟨c, t, ht, heq⟩ := hloc b q hq
    exact ⟨⟨(c, t), heq⟩, fun hx => ht (hxq hx)⟩
  obtain ⟨s, d, hd, hsub⟩ := etaleNeighborhoodEvaluation_cover_partition R T hT U
    (fun i => (PrimeSpectrum.basicOpen i.1.2).isOpen) hc
  have hpiece (i : s) : ev (d i) * f i.1.1.1 = ev (d i) * b := by
    exact (idempotent_mul_eq_of_basicOpen_le T (ev (d i)) i.1.1.2 b (f i.1.1.1)
      ((hd.idem i).map ev.toRingHom) (hsub i) i.1.2).symm
  refine ⟨∑ i, d i * g i.1.1.1, ?_⟩
  change ev (∑ i, d i * g i.1.1.1) = b
  have hge (c : C) : ev (g c) = f c := DFunLike.congr_fun hg c
  simp only [map_sum, map_mul, hge, hpiece]
  rw [← Finset.sum_mul, ← map_sum, hd.complete, map_one, one_mul]

end Ladic
