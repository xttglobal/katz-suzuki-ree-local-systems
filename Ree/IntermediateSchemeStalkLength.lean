/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.IntermediateSchemeAtlasLength
public import Ree.IntermediateDifferentialDegree
import Ree.IntermediateLocalLengthTotal

/-! Differential lengths of the intermediate curve's stalk maps. The
coordinate computations are transported through the proved factorization
and both open immersions in the four-chart atlas. -/

@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry
open scoped Classical BigOperators

set_option backward.isDefEq.respectTransparency false in
theorem reeIntermediateCurve_stalk_length_coordinate (n : ℕ) (s : Bool)
    (c : LaurentTower.Constants n) :
    Ladic.schemeStalkDifferentialLength (reeIntermediateCurve n)
      (baseCoordinateChart n s ⟨Ladic.polynomialPointIdeal c, inferInstance⟩) =
        ((Ladic.rationalWronskian (reeIntermediateAtlasCoordinate n s false)).rootMultiplicity c : ℕ∞) := by
  obtain ⟨t, hc⟩ := reeIntermediateAtlas_coordinate_covered n s c
  have hp := reeIntermediateAtlasPoint_source n s t c hc
  have hl := reeIntermediateCurve_stalk_length_atlas n s t
    (reeIntermediateAtlasPoint n s t c hc) c (Ladic.rationalChartPoint_under _ c hc)
  exact (congrArg (Ladic.schemeStalkDifferentialLength (reeIntermediateCurve n)) hp).symm.trans
    (hl.trans (congrArg (fun m : ℕ => (m : ℕ∞))
      (reeIntermediateAtlasWronskian_target_independent n s t c)))

theorem reeIntermediateCurve_stalk_length_finite (n : ℕ) (c : LaurentTower.Constants n) :
    Ladic.schemeStalkDifferentialLength (reeIntermediateCurve n)
      (baseCoordinateChart n false ⟨Ladic.polynomialPointIdeal c, inferInstance⟩) =
        ((reeIntermediateWronskian n).rootMultiplicity c : ℕ∞) :=
  reeIntermediateCurve_stalk_length_coordinate n false c

theorem reeIntermediateCurve_stalk_length_infinity (n : ℕ) :
    Ladic.schemeStalkDifferentialLength (reeIntermediateCurve n)
      (baseCoordinateChart n true ⟨Ladic.polynomialPointIdeal (0 : LaurentTower.Constants n), inferInstance⟩) =
        (reeIntermediateInfinityOrder n : ℕ∞) := by
  rw [reeIntermediateCurve_stalk_length_coordinate, reeIntermediateAtlasInfinity_rootMultiplicity]

theorem reeIntermediateCurve_stalk_length_zero_off_support (n : ℕ)
    (c : LaurentTower.Constants n) (hc : c ∉ (reeIntermediateWronskian n).roots.toFinset) :
    Ladic.schemeStalkDifferentialLength (reeIntermediateCurve n)
      (baseCoordinateChart n false ⟨Ladic.polynomialPointIdeal c, inferInstance⟩) = 0 := by
  rw [reeIntermediateCurve_stalk_length_finite, ← reeIntermediateFiniteLocalLength_eq]
  exact reeIntermediateFiniteLocalLength_zero_off_support n c hc

set_option backward.isDefEq.respectTransparency false in
theorem reeIntermediateCurve_stalk_length_total (n : ℕ) :
    (∑ c ∈ (reeIntermediateWronskian n).roots.toFinset,
      Ladic.schemeStalkDifferentialLength (reeIntermediateCurve n)
        (baseCoordinateChart n false ⟨Ladic.polynomialPointIdeal c, inferInstance⟩)) +
      Ladic.schemeStalkDifferentialLength (reeIntermediateCurve n)
        (baseCoordinateChart n true
          ⟨Ladic.polynomialPointIdeal (0 : LaurentTower.Constants n), inferInstance⟩) =
      (2*q n^3 : ℕ) := by
  have hf : (∑ c ∈ (reeIntermediateWronskian n).roots.toFinset,
      Ladic.schemeStalkDifferentialLength (reeIntermediateCurve n)
        (baseCoordinateChart n false ⟨Ladic.polynomialPointIdeal c, inferInstance⟩)) =
      ∑ c ∈ (reeIntermediateWronskian n).roots.toFinset, reeIntermediateFiniteLocalLength n c := by
    apply Finset.sum_congr rfl
    intro c _
    exact (reeIntermediateCurve_stalk_length_finite n c).trans
      (reeIntermediateFiniteLocalLength_eq n c).symm
  have hi := (reeIntermediateCurve_stalk_length_infinity n).trans
    (reeIntermediateInfinityLocalLength_eq n).symm
  exact (congrArg₂ (fun a b : ℕ∞ => a + b) hf hi).trans (reeIntermediateLocalLength_total n)

end Ree.RationalEquationField
