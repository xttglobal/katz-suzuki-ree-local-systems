/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GaussChartResidueSpecialization

/-! Functoriality of the specialization on analytic points, including
continuous changes of coordinates that preserve the radical of the ideal
of definition rather than the chosen parameter. -/
noncomputable section
namespace Katz.FormalSpecialization
open ValuationSpectrum Topology
set_option backward.isDefEq.respectTransparency false
variable {R S : Type*} [CommRing R] [CommRing S] [TopologicalSpace R] [TopologicalSpace S]
  (π : R) (ϖ : S)

theorem center_mem_iff (w : genericPoints π) (r : R) :
    r ∈ centerIdeal π w ↔ ¬w.val.vle 1 r := by
  letI := w.val.toValuativeRel
  change ValuativeRel.valuation R r < 1 ↔ _
  rw [lt_iff_not_ge, ← map_one (ValuativeRel.valuation R), ← (ValuativeRel.valuation R).vle_iff_le]

private theorem radical_mem_prime {A : Type*} [CommRing A] {a b : A}
    {P : Ideal A} [P.IsPrime] (ha : a ∈ (Ideal.span {b}).radical) (hb : b ∈ P) : a ∈ P :=
  (Ideal.IsPrime.radical_le_iff (inferInstance : P.IsPrime)).mpr
    ((Ideal.span_singleton_le_iff_mem _).mpr hb) ha

def genericPullback (f : R →+* S) (hf : Continuous f)
    (small : f π ∈ (Ideal.span {ϖ}).radical) (invert : ϖ ∈ (Ideal.span {f π}).radical) :
    ContinuousMap (genericPoints ϖ) (genericPoints π) where
  toFun w := ⟨comap f w.val, ⟨comap_isContinuous hf w.property.1.1, fun a _ => by
    change w.val.vle (f a) (f 1)
    rw [map_one]
    exact w.property.1.2 _ trivial⟩, (by
      intro z
      change w.val.vle (f π) (f 0) at z
      rw [map_zero] at z
      exact w.property.2.1 ((mem_supp_iff w.val ϖ).mp (radical_mem_prime invert ((mem_supp_iff w.val _).mpr z)))),
    (by
      change ¬w.val.vle (f 1) (f π)
      rw [map_one]
      exact (center_mem_iff ϖ w _).mp (radical_mem_prime small (parameterInCenter ϖ w)))⟩
  continuous_toFun := Continuous.subtype_mk ((comap_continuous f).comp continuous_subtype_val) _

theorem genericPullback_center (f : R →+* S) (hf : Continuous f) (small invert)
    (w : genericPoints ϖ) :
    center π (genericPullback π ϖ f hf small invert w) = PrimeSpectrum.comap f (center ϖ w) := by
  apply PrimeSpectrum.ext
  ext x
  change x ∈ centerIdeal π _ ↔ f x ∈ centerIdeal ϖ _
  rw [center_mem_iff,center_mem_iff]
  change (¬w.val.vle (f 1) (f x)) ↔ _
  rw [map_one]

section Reduction
variable {D : Type*} [CommRing D] (q : R →+* D) (onto : Function.Surjective q)
    (ker : RingHom.ker q ≤ (Ideal.span {π}).radical)

include onto ker in
private theorem reduction_lift (w : genericPoints π) :
    ∃ p, PrimeSpectrum.comap q p = center π w := by
  change center π w ∈ Set.range (PrimeSpectrum.comap q)
  rw [range_comap_of_surjective _ q onto]
  intro a ha
  exact radical_mem_prime (ker ha) (parameterInCenter π w)

/-- The point of Spec D above the valuation center, characterized by
contraction along the specified reduction homomorphism. -/
def residuePoint (w : genericPoints π) : PrimeSpectrum D :=
  (reduction_lift π q onto ker w).choose

theorem residuePoint_contract (w : genericPoints π) :
    PrimeSpectrum.comap q (residuePoint π q onto ker w) = center π w :=
  (reduction_lift π q onto ker w).choose_spec

theorem residuePoint_continuous : Continuous (residuePoint π q onto ker) := by
  apply (PrimeSpectrum.isClosedEmbedding_comap_of_surjective _ _ onto).isEmbedding.isInducing.continuous_iff.mpr
  convert center_continuous π using 1
  exact funext (residuePoint_contract π q onto ker)

end Reduction
variable {D D' : Type*} [CommRing D] [CommRing D']
theorem residuePoint_naturality (f : R →+* S) (hf : Continuous f) (small invert)
    (q : R →+* D) (q' : S →+* D') (u : D →+* D') (square : u.comp q = q'.comp f)
    (onto onto' ker ker') (w : genericPoints ϖ) :
    residuePoint π q onto ker (genericPullback π ϖ f hf small invert w) =
      PrimeSpectrum.comap u (residuePoint ϖ q' onto' ker' w) := by
  apply PrimeSpectrum.comap_injective_of_surjective q onto
  rw [residuePoint_contract, genericPullback_center, ← PrimeSpectrum.comap_comp_apply,
    square, PrimeSpectrum.comap_comp_apply, residuePoint_contract]

end Katz.FormalSpecialization
