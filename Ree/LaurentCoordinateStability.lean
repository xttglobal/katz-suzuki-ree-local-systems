/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.LaurentComplete
public import Ree.TowerFieldRecovery
public import Ladic.FiniteCyclicValuedSubfield

@[expose] public section

/-! A bounded perturbation of the Laurent quotient gives nearby generators
of the same constructed field. Completeness and Henselianity of the
corrected-coordinate subfield are derived. -/

namespace Ree.LaurentTower

open CoordinateChange
open scoped WithZero

instance valueGroup_isCyclic (n : ℕ) : IsCyclic (valuationRing n).ValueGroupˣ :=
  isCyclic_iff_exists_zpowers_eq_top.mpr ⟨valueGenerator n, valueGenerator_zpowers_eq_top n⟩

theorem bounded_base_value (n : ℕ) (E : Base n) (hE : baseValuation n E ≤ 1) :
    valuation n (algebraMap (Base n) (Extension n) E) ≤ 1 := by
  simpa only [map_one] using
    (Valuation.HasExtension.val_map_le_iff (baseValuation n) (valuation n) E 1).mpr
      (by simpa only [map_one] using hE)

/-- Every finite intermediate field containing the Laurent base inherits
a Henselian restricted valuation. Nontriviality is witnessed by the base
quotient, so the caller supplies no local-field hypotheses. -/
theorem intermediateField_henselian (n : ℕ) (L : IntermediateField (Base n) (Extension n)) :
    HenselianLocalRing
      ((valuation n).comap L.toSubfield.subtype).valuationSubring := by
  letI : (Valued.v : Valuation (Base n) ℤᵐ⁰).RankOne := base_rankOne n
  letI := Valued.toNontriviallyNormedField (Base n) ℤᵐ⁰
  letI : ((Valued.v : Valuation (Extension n) (valuationRing n).ValueGroup).comap
      L.toSubfield.subtype).IsNontrivial :=
    Valuation.IsNontrivial_iff_exists_one_lt.mpr
      ⟨⟨algebraMap (Base n) (Extension n) (quotient n), L.algebraMap_mem (quotient n)⟩,
        quotient_gt_one n⟩
  exact Ladic.henselian_finite_cyclic_intermediateField (Base n) L

/-- The reverse correction recovers the original generators in the
corrected-coordinate subfield; its Henselianity follows. -/
theorem corrected_coordinates_generate {n : ℕ} (hn : 1 ≤ n)
    (E : Base n) (hE : baseValuation n E ≤ 1) (S' : Extension n)
    (ha : Admissible (valuation n) n (pole n) S')
    (hquot : S' ^ (q n - 1) = pole n ^ (q n - 1) +
      algebraMap (Base n) (Extension n) E)
    (y : Coordinates (Extension n)) (hy : IsSolution n S' y)
    (hc : Close (valuation n) y (coordinates n)) :
    IntermediateField.adjoin (Base n) ({y.R, y.U, y.V} : Set (Extension n)) = ⊤ := by
  let L := IntermediateField.adjoin (Base n) ({y.R, y.U, y.V} : Set (Extension n))
  letI : HenselianLocalRing ((valuation n).comap L.toSubfield.subtype).valuationSubring :=
    intermediateField_henselian n L
  have hyL : InSubfield L.toSubfield y := by
    refine ⟨?_, ?_, ?_⟩ <;>
      apply IntermediateField.subset_adjoin (Base n) ({y.R, y.U, y.V} : Set (Extension n)) <;> simp
  have hxL := (tower_recovery_in_subfield (valuation n) L.toSubfield hn ha hquot
    (bounded_base_value n E hE) (L.algebraMap_mem E)
    (coordinates n) y (equations n) hy hc hyL).2
  have hle : IntermediateField.adjoin (Base n)
      ({(coordinates n).R, (coordinates n).U, (coordinates n).V} : Set (Extension n)) ≤ L := by
    apply IntermediateField.adjoin_le_iff.mpr
    intro a ha
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl | rfl
    · exact hxL.1
    · exact hxL.2.1
    · exact hxL.2.2
  rw [generators] at hle
  exact top_le_iff.mp hle

/-- Same-field stability under every bounded Laurent-base quotient error.
All corrected coordinates are constructed in the original field and
generate it. The only restrictions are n≥1 and boundedness of E. -/
theorem bounded_quotient_generators {n : ℕ} (hn : 1 ≤ n)
    (E : Base n) (hE : baseValuation n E ≤ 1) :
    ∃ (u : Extension n) (y : Coordinates (Extension n)),
      u ^ (q n - 1) = 1 + algebraMap (Base n) (Extension n) E / pole n ^ (q n - 1) ∧
      valuation n (u - 1) < 1 ∧
      (pole n * u) ^ (q n - 1) = algebraMap (Base n) (Extension n) (quotient n + E) ∧
      Admissible (valuation n) n (pole n) (pole n * u) ∧
      IsSolution n (pole n * u) y ∧ Close (valuation n) y (coordinates n) ∧
      IntermediateField.adjoin (Base n) ({y.R, y.U, y.V} : Set (Extension n)) = ⊤ := by
  letI : HenselianLocalRing (valuation n).valuationSubring := by
    rw [valuation_valuationSubring_eq]
    infer_instance
  obtain ⟨u, hu, hnear, hquot, hbound⟩ := quotient_root_exists (valuation n) n (pole n)
    (algebraMap (Base n) (Extension n) E) (pole_value n).1 (bounded_base_value n E hE)
  have ha : Admissible (valuation n) n (pole n) (pole n * u) := ⟨(pole_value n).1, hbound⟩
  obtain ⟨y, hc⟩ := transport_exists (valuation n) hn ha ⟨coordinates n, equations n⟩
  refine ⟨u, y.val, hu, hnear, ?_, ha, y.property, hc,
    corrected_coordinates_generate hn E hE (pole n * u) ha hquot y.val y.property hc⟩
  simpa only [quotient_equation, map_add] using hquot

end Ree.LaurentTower
