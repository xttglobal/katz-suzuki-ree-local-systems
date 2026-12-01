/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GaussChartSpecializationTransport

/-! The generic locus is the rational open where the parameter is nonzero.
Continuity forces its value to be strictly less than one in every rank. -/
noncomputable section
namespace Katz.FormalSpecialization
open ValuationSpectrum Topology
variable {R : Type*} [CommRing R] [TopologicalSpace R] (π : R)

theorem continuous_parameter_small (adic : IsAdic (Ideal.span {π}))
    (w : ValuationSpectrum R) (cont : w.IsContinuous) : ¬w.vle 1 π := by
  letI := w.toValuativeRel
  let v := ValuativeRel.valuation R
  have ball : IsOpen {x : R | v x < 1} := cont 1
  have zero : (0 : R) ∈ {x : R | v x < 1} := by simp
  obtain ⟨n, _, incl⟩ := adic.hasBasis_nhds_zero.mem_iff.mp (ball.mem_nhds zero)
  have lt : v (π^n) < 1 := incl (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_singleton π)) n)
  intro h
  have ge : 1 ≤ v π := by simpa only [map_one] using v.vle_iff_le.mp h
  rw [map_pow] at lt
  exact (not_lt_of_ge (one_le_pow₀ ge)) lt

theorem generic_mem_iff (adic : IsAdic (Ideal.span {π})) (w : ValuationSpectrum R) :
    (w ∈ Spa R ⊤ ∧ ¬w.vle π 0 ∧ ¬w.vle 1 π) ↔ w ∈ Spa R ⊤ ∧ w ∈ basicOpen π π :=
  ⟨fun h => ⟨h.1,w.vle_refl _,h.2.1⟩,
    fun h => ⟨h.1,h.2.2,continuous_parameter_small π adic _ h.1.1⟩⟩

def genericInclusion : genericPoints π → (Spa R ⊤) := fun w => ⟨w.val,w.property.1⟩

theorem genericInclusion_range (adic : IsAdic (Ideal.span {π})) :
    Set.range (genericInclusion π) = Subtype.val ⁻¹' basicOpen π π := by
  ext w
  exact ⟨fun ⟨x,h⟩ => h ▸ ((generic_mem_iff π adic x.val).mp x.property).2,
    fun h => ⟨⟨w.val,(generic_mem_iff π adic _).mpr ⟨w.property,h⟩⟩, rfl⟩⟩

theorem genericInclusion_openEmbedding (adic : IsAdic (Ideal.span {π})) :
    IsOpenEmbedding (genericInclusion π) := by
  refine ⟨?_, ?_⟩
  · exact IsEmbedding.of_comp (continuous_subtype_val.subtype_mk _) continuous_subtype_val
      IsEmbedding.subtypeVal
  · rw [genericInclusion_range π adic]
    apply continuous_subtype_val.isOpen_preimage
    exact TopologicalSpace.GenerateOpen.basic _ ⟨_,_,rfl⟩

end Katz.FormalSpecialization
