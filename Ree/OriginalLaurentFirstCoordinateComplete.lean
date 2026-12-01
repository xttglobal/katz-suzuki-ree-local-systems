/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.LaurentFirstDegree
import Ree.LaurentComplete

/- Completeness and Henselianity of the first-coordinate field, for the
restriction of the original valuation. -/
noncomputable section
namespace Ree.LaurentTower
open MonoidWithZeroHom
open scoped Topology WithZero
set_option autoImplicit false

def firstCoordinateValuation (n : ℕ) :
    Valuation (firstField n) (valuationRing n).ValueGroup :=
  (valuation n).comap (firstField n).subtype

instance firstCoordinateValued (n : ℕ) :
    Valued (firstField n) (valuationRing n).ValueGroup :=
  Valued.mk' (firstCoordinateValuation n)

instance (priority := 2000) firstCoordinateUniformSpace (n : ℕ) :
    UniformSpace (firstField n) := (firstCoordinateValued n).toUniformSpace

instance (priority := 2000) firstCoordinateTopology (n : ℕ) :
    TopologicalSpace (firstField n) := (firstCoordinateUniformSpace n).toTopologicalSpace

instance (priority := 2000) firstCoordinateUniformAddGroup (n : ℕ) :
    IsUniformAddGroup (firstField n) := (firstCoordinateValued n).toIsUniformAddGroup

theorem firstCoordinate_algebraMap_continuous (n : ℕ) :
    Continuous (algebraMap (Base n) (firstField n)) := by
  apply continuous_of_continuousAt_zero
  rw [ContinuousAt, map_zero]
  refine ((Valued.hasBasis_nhds_zero (Base n) ℤᵐ⁰).tendsto_iff
    (Valued.hasBasis_nhds_zero (firstField n) (valuationRing n).ValueGroup)).mpr ?_
  intro γ _
  obtain ⟨a, ha, hva⟩ := valuation_base_cofinal n (ValueGroup₀.embedding γ.val) (by simp)
  let δ := Units.mk0 ((baseValuation n).restrict a)
    ((baseValuation n).restrict.ne_zero_iff.mpr ha)
  refine ⟨δ, trivial, ?_⟩
  intro b hb
  change (baseValuation n).restrict b < (baseValuation n).restrict a at hb
  rw [Valuation.restrict_lt_iff] at hb
  change (firstCoordinateValuation n).restrict _ < γ.val
  rw [Valuation.restrict_lt_iff_lt_embedding]
  exact ((Valuation.HasExtension.val_map_lt_iff (baseValuation n) (valuation n) b a).mpr hb).trans hva

instance firstCoordinate_continuousSMul (n : ℕ) :
    ContinuousSMul (Base n) (firstField n) :=
  continuousSMul_of_algebraMap _ _ (firstCoordinate_algebraMap_continuous n)

instance firstCoordinate_complete (n : ℕ) : CompleteSpace (firstField n) := by
  letI : (Valued.v : Valuation (Base n) ℤᵐ⁰).RankOne := base_rankOne n
  letI := Valued.toNontriviallyNormedField (Base n) ℤᵐ⁰
  exact FiniteDimensional.complete (Base n) (firstField n)

theorem firstCoordinate_valueGroup_le (n : ℕ) :
    valueGroup (.ofClass (firstCoordinateValuation n)) ≤ valueGroup (.ofClass (valuation n)) := by
  apply Subgroup.closure_mono
  intro u hu
  obtain ⟨x, hx⟩ := hu
  exact ⟨(x : Extension n), hx⟩

instance firstCoordinate_valueGroup_cyclic (n : ℕ) :
    IsCyclic (valueGroup (.ofClass (firstCoordinateValuation n))) := by
  letI := valuation_discrete n
  exact isCyclic_of_injective (Subgroup.inclusion (firstCoordinate_valueGroup_le n))
    (Subgroup.inclusion_injective _)

instance firstCoordinate_valuation_nontrivial (n : ℕ) :
    (firstCoordinateValuation n).IsNontrivial := by
  let r : firstField n := ⟨(coordinates n).R,
    IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)⟩
  refine ⟨r, ?_, ?_⟩
  · exact ne_of_gt (zero_lt_one.trans (R_value n).1)
  · exact ne_of_gt (R_value n).1

instance firstCoordinate_henselian (n : ℕ) :
    HenselianLocalRing (firstCoordinateValuation n).valuationSubring := by
  letI : Nontrivial (valueGroup (.ofClass (firstCoordinateValuation n))) := inferInstance
  letI : IsDiscreteValuationRing (firstCoordinateValuation n).valuationSubring :=
    Valuation.valuationSubring_isDiscreteValuationRing (firstCoordinateValuation n)
  exact Ladic.henselian_valuationSubring_of_complete (firstField n) (valuationRing n).ValueGroup

end Ree.LaurentTower
