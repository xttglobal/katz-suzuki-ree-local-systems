/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.OffMarkedSchemeTameDifferent
public import Ree.IntermediateSchemeStalkLength

/-! Finite support for the original intermediate differential at all
nongeneric source points, and its image on the quotient base. This
supplies closed differential branch support, not its exact count. -/
@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry TopologicalSpace
open scoped Classical

def reeIntermediateDifferentialSupportFinset (n : ℕ) : Finset (gluedBaseScheme n) :=
  ((Ladic.rationalWronskian (reeIntermediateAtlasCoordinate n false false)).roots.toFinset.image
    (fun c => baseCoordinateChart n false ⟨Ladic.polynomialPointIdeal c, inferInstance⟩)) ∪
  ((Ladic.rationalWronskian (reeIntermediateAtlasCoordinate n true false)).roots.toFinset.image
    (fun c => baseCoordinateChart n true ⟨Ladic.polynomialPointIdeal c, inferInstance⟩))

theorem reeIntermediateCurve_coordinate_length_zero_off_roots (n : ℕ) (s : Bool)
    (c : LaurentTower.Constants n)
    (hc : c ∉ (Ladic.rationalWronskian (reeIntermediateAtlasCoordinate n s false)).roots.toFinset) :
    Ladic.schemeStalkDifferentialLength (reeIntermediateCurve n)
      (baseCoordinateChart n s ⟨Ladic.polynomialPointIdeal c, inferInstance⟩) = 0 := by
  rw [reeIntermediateCurve_stalk_length_coordinate, ← Polynomial.count_roots]
  have hn : c ∉ (Ladic.rationalWronskian (reeIntermediateAtlasCoordinate n s false)).roots :=
    by simpa using hc
  rw [Multiset.count_eq_zero_of_notMem hn]
  rfl

theorem reeIntermediateCurve_nonGeneric_differential_mem_support (n : ℕ)
    (y : gluedBaseScheme n) (hy : y ≠ genericPoint (gluedBaseScheme n))
    (hlen : Ladic.schemeStalkDifferentialLength (reeIntermediateCurve n) y ≠ 0) :
    y ∈ reeIntermediateDifferentialSupportFinset n := by
  obtain ⟨s, c, rfl⟩ := baseCoordinateChart_nonGeneric_point n y hy
  have hc : c ∈ (Ladic.rationalWronskian (reeIntermediateAtlasCoordinate n s false)).roots.toFinset := by
    by_contra hc
    exact hlen (reeIntermediateCurve_coordinate_length_zero_off_roots n s c hc)
  have hm := Finset.mem_image.mpr
    (⟨c, hc, rfl⟩ : ∃ c' ∈
      (Ladic.rationalWronskian (reeIntermediateAtlasCoordinate n s false)).roots.toFinset,
      baseCoordinateChart n s ⟨Ladic.polynomialPointIdeal c', inferInstance⟩ =
        baseCoordinateChart n s ⟨Ladic.polynomialPointIdeal c, inferInstance⟩)
  cases s
  · exact Finset.mem_union_left _ hm
  · exact Finset.mem_union_right _ hm

theorem reeIntermediateCurve_nonGeneric_differential_support_finite (n : ℕ) :
    {y : gluedBaseScheme n | y ≠ genericPoint (gluedBaseScheme n) ∧
      Ladic.schemeStalkDifferentialLength (reeIntermediateCurve n) y ≠ 0}.Finite :=
  (reeIntermediateDifferentialSupportFinset n).finite_toSet.subset
    (fun y hy => reeIntermediateCurve_nonGeneric_differential_mem_support n y hy.1 hy.2)

def reeIntermediateClosedDifferentialBranchLocus (n : ℕ) : Set (gluedBaseScheme n) :=
  (reeIntermediateCurve n) '' {y | y ≠ genericPoint (gluedBaseScheme n) ∧
    Ladic.schemeStalkDifferentialLength (reeIntermediateCurve n) y ≠ 0}

theorem reeIntermediateClosedDifferentialBranchLocus_finite (n : ℕ) :
    (reeIntermediateClosedDifferentialBranchLocus n).Finite :=
  (reeIntermediateCurve_nonGeneric_differential_support_finite n).image (reeIntermediateCurve n)

end Ree.RationalEquationField
