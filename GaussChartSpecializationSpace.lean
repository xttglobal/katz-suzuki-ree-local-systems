/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GaussChartFormalScheme
import GaussChartAdicDomains

/-! Underlying specialization map of the generic fiber of an affine
formal scheme with principal ideal of definition. The center is the
prime of elements of value strictly less than one. Its inverse image of
a residue basic open is the rational open |1| ≤ |f|. -/
noncomputable section
namespace Katz.FormalSpecialization
open ValuationSpectrum Topology
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
variable {R : Type*} [CommRing R] [TopologicalSpace R] (π : R)
local notation "Iπ" => Ideal.span {π}

/-- The generic locus of Spa(R,R) for the principal ideal of definition. -/
abbrev genericPoints := {w : ValuationSpectrum R //
  w ∈ Spa R ⊤ ∧ ¬ w.vle π 0 ∧ ¬ w.vle 1 π}

private abbrev centerVal (w : genericPoints π) := @ValuativeRel.valuation R _ w.val.toValuativeRel

private theorem bounded (w : genericPoints π) (r : R) : centerVal π w r ≤ 1 := by
  letI := w.val.toValuativeRel
  change ValuativeRel.valuation R r ≤ 1
  have h : w.val.vle r 1 := w.property.1.2 r trivial
  simpa only [map_one] using ((ValuativeRel.valuation R).vle_iff_le.mp h)

def centerIdeal (w : genericPoints π) : Ideal R where
  carrier := {r | centerVal π w r < 1}
  zero_mem' := by simp [centerVal]
  add_mem' := fun hx hy => ((centerVal π w).map_add _ _).trans_lt (max_lt hx hy)
  smul_mem' := fun t x hx => by
    change centerVal π w (t*x)<1
    rw [map_mul]
    exact (mul_le_of_le_one_left zero_le (bounded π w t)).trans_lt hx

instance centerIdeal_prime (w : genericPoints π) : (centerIdeal π w).IsPrime := by
  refine ⟨?_, fun {x y} h => ?_⟩
  · exact (Ideal.ne_top_iff_one _).mpr (by change ¬centerVal π w 1<1; simp [centerVal])
  · change centerVal π w x < 1 ∨ centerVal π w y < 1
    change centerVal π w (x*y)<1 at h
    contrapose! h
    rw [map_mul]
    exact one_le_mul_of_one_le_of_one_le h.1 h.2

def center (w : genericPoints π) : PrimeSpectrum R := ⟨centerIdeal π w, inferInstance⟩

theorem center_basicOpen (f : R) :
    center π ⁻¹' (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum R)) =
      Subtype.val ⁻¹' ValuationSpectrum.basicOpen 1 f := by
  ext w
  letI := w.val.toValuativeRel
  change (¬ centerVal π w f < 1) ↔ w.val.vle 1 f ∧ ¬w.val.vle f 0
  have le : w.val.vle 1 f ↔ 1 ≤ centerVal π w f := by
    simpa only [map_one,centerVal] using (ValuativeRel.valuation R).vle_iff_le (x := 1) (y := f)
  refine ⟨fun h => ⟨le.mpr (le_of_not_gt h), fun z => w.val.not_vle_one_zero (w.val.vle_trans (le.mpr (le_of_not_gt h)) z)⟩,
    fun h => not_lt.mpr (le.mp h.1)⟩

theorem center_continuous : Continuous (center π) := by
  apply PrimeSpectrum.isTopologicalBasis_basic_opens.continuous_iff.mpr
  rintro _ ⟨f,rfl⟩
  rw [center_basicOpen]
  apply continuous_subtype_val.isOpen_preimage
  exact TopologicalSpace.GenerateOpen.basic _ ⟨_,_,rfl⟩

theorem parameterInCenter (w : genericPoints π) : π ∈ centerIdeal π w := by
  letI := w.val.toValuativeRel
  change ValuativeRel.valuation R π < 1
  rw [lt_iff_not_ge, ← map_one (ValuativeRel.valuation R), ← (ValuativeRel.valuation R).vle_iff_le]
  exact w.property.2.2

variable [IsAdicRing (Ideal.span {π})]

private theorem exists_formalCenter (w : genericPoints π) :
    ∃ p : FormalSpectrum Iπ, FormalSpectrum.toPrimeSpectrum Iπ p = center π w := by
  change center π w ∈ Set.range (FormalSpectrum.toPrimeSpectrum Iπ)
  rw [FormalSpectrum.range_toPrimeSpectrum]
  exact (Ideal.span_singleton_le_iff_mem _).mpr (parameterInCenter π w)

def specialization (w : genericPoints π) : FormalSpectrum Iπ := (exists_formalCenter π w).choose

theorem specialization_center (w : genericPoints π) :
    FormalSpectrum.toPrimeSpectrum Iπ (specialization π w) = center π w :=
  (exists_formalCenter π w).choose_spec

theorem specialization_continuous : Continuous (specialization π) := by
  apply (FormalSpectrum.isClosedEmbedding_toPrimeSpectrum Iπ).isEmbedding.isInducing.continuous_iff.mpr
  convert center_continuous π using 1
  exact funext (specialization_center π)

end Katz.FormalSpecialization
