/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
public import Mathlib.RingTheory.Valuation.ValuationSubring

/-! An injective local embedding of a DVR into a valuation subring of its
own fraction field identifies the whole valuation subring. Both the field
inclusion and locality are explicit, so this cannot replace a stalk map
by an unrelated coordinate. -/
@[expose] public noncomputable section
namespace Ladic

theorem dvr_dominating_valuationSubring_ne_top
    {A K : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field K] [Algebra A K] [IsFractionRing A K]
    (B : ValuationSubring K) (f : A →+* B) [IsLocalHom f]
    (hf : B.subtype.comp f = algebraMap A K) : B ≠ ⊤ := by
  intro hB
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible A
  have hp : (f π).val ≠ 0 := by
    rw [show (f π).val = algebraMap A K π from RingHom.congr_fun hf π]
    exact fun he => hπ.ne_zero
      (IsFractionRing.injective A K (he.trans (map_zero (algebraMap A K)).symm))
  have hu : IsUnit (f π) := by
    apply isUnit_iff_exists_inv.mpr
    refine ⟨⟨(f π).val⁻¹, ?_⟩, ?_⟩
    · exact (congrArg (fun C : ValuationSubring K => (f π).val⁻¹ ∈ C) hB).mpr
        (show (f π).val⁻¹ ∈ (⊤ : ValuationSubring K) from trivial)
    · apply Subtype.ext
      exact mul_inv_cancel₀ hp
  exact hπ.not_isUnit (isUnit_of_map_unit f π hu)

theorem dvr_dominating_valuationSubring_image
    {A K : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field K] [Algebra A K] [IsFractionRing A K]
    (B : ValuationSubring K) (f : A →+* B) [IsLocalHom f]
    (hf : B.subtype.comp f = algebraMap A K) :
    Subring.map (algebraMap A K) ⊤ = B.toSubring := by
  let D := ((IsDiscreteValuationRing.maximalIdeal A).valuation K).valuationSubring
  have hD : IsDiscreteValuationRing D :=
    IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing
      (IsDiscreteValuationRing.equivValuationSubring (A := A) (K := K))
  letI := hD
  have hle : D ≤ B := by
    intro x hx
    have hm : x ∈ Subring.map (algebraMap A K) ⊤ := by
      rwa [IsDiscreteValuationRing.map_algebraMap_eq_valuationSubring (A := A) (K := K)]
    obtain ⟨a, _, rfl⟩ := Subring.mem_map.mp hm
    rw [← RingHom.congr_fun hf a]
    exact (f a).property
  have he : D = B := ValuationSubring.eq_of_le_of_ne_top D hle
    (dvr_dominating_valuationSubring_ne_top B f hf)
  rw [IsDiscreteValuationRing.map_algebraMap_eq_valuationSubring (A := A) (K := K)]
  exact congrArg ValuationSubring.toSubring he

end Ladic
