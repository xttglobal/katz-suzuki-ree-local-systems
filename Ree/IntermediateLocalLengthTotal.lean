/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.IntermediateInfinityLocalLength
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! The sum of local relative differential lengths in the quotient atlas is
2q³. Finite points outside the Wronskian support have length zero, and the
inverse source origin supplies the infinity term. Transport to the
assembled scheme stalks and different divisor is separate. -/

@[expose] public noncomputable section
namespace Ree.RationalEquationField
open scoped Classical BigOperators

def reeIntermediateFiniteTargetChart (n : ℕ) (c : LaurentTower.Constants n) : Bool :=
  (reeIntermediateAtlas_coordinate_covered n false c).choose

theorem reeIntermediateFiniteTargetChart_regular (n : ℕ) (c : LaurentTower.Constants n) :
    (reeIntermediateAtlasCoordinate n false (reeIntermediateFiniteTargetChart n c)).denom.eval c ≠ 0 :=
  (reeIntermediateAtlas_coordinate_covered n false c).choose_spec

def reeIntermediateFiniteLocalLength (n : ℕ) (c : LaurentTower.Constants n) : ℕ∞ :=
  Module.length
    (Ladic.rationalChartLocalRing
      (reeIntermediateAtlasCoordinate n false (reeIntermediateFiniteTargetChart n c)).denom
      (reeIntermediateAtlasPoint n false (reeIntermediateFiniteTargetChart n c) c
        (reeIntermediateFiniteTargetChart_regular n c)))
    (Ladic.rationalChartLocalDifferentials
      (reeIntermediateAtlasCoordinate n false (reeIntermediateFiniteTargetChart n c)).num
      (reeIntermediateAtlasCoordinate n false (reeIntermediateFiniteTargetChart n c)).denom
      (reeIntermediateAtlasPoint n false (reeIntermediateFiniteTargetChart n c) c
        (reeIntermediateFiniteTargetChart_regular n c)))

theorem reeIntermediateFiniteLocalLength_eq (n : ℕ) (c : LaurentTower.Constants n) :
    reeIntermediateFiniteLocalLength n c = ((reeIntermediateWronskian n).rootMultiplicity c : ℕ∞) :=
  reeIntermediateAtlasPointKaehler_intrinsic_length n false _ c _

def reeIntermediateInfinityLocalLength (n : ℕ) : ℕ∞ :=
  Module.length
    (Ladic.rationalChartLocalRing
      (reeIntermediateAtlasCoordinate n true (reeIntermediateInfinityTargetChart n)).denom
      (reeIntermediateAtlasPoint n true (reeIntermediateInfinityTargetChart n) 0
        (reeIntermediateInfinityTargetChart_regular n)))
    (Ladic.rationalChartLocalDifferentials
      (reeIntermediateAtlasCoordinate n true (reeIntermediateInfinityTargetChart n)).num
      (reeIntermediateAtlasCoordinate n true (reeIntermediateInfinityTargetChart n)).denom
      (reeIntermediateAtlasPoint n true (reeIntermediateInfinityTargetChart n) 0
        (reeIntermediateInfinityTargetChart_regular n)))

theorem reeIntermediateInfinityLocalLength_eq (n : ℕ) :
    reeIntermediateInfinityLocalLength n = (reeIntermediateInfinityOrder n : ℕ∞) :=
  reeIntermediateAtlasInfinityKaehler_length n _ _

theorem reeIntermediateFiniteLocalLength_zero_off_support (n : ℕ) (c : LaurentTower.Constants n)
    (hc : c ∉ (reeIntermediateWronskian n).roots.toFinset) :
    reeIntermediateFiniteLocalLength n c = 0 := by
  rw [reeIntermediateFiniteLocalLength_eq]
  have hn : c ∉ (reeIntermediateWronskian n).roots := by simpa using hc
  rw [← Polynomial.count_roots, Multiset.count_eq_zero_of_notMem hn]
  rfl

theorem reeIntermediateLocalLength_total (n : ℕ) :
    (∑ c ∈ (reeIntermediateWronskian n).roots.toFinset, reeIntermediateFiniteLocalLength n c) +
      reeIntermediateInfinityLocalLength n = (2*q n^3 : ℕ) := by
  simp_rw [reeIntermediateFiniteLocalLength_eq, reeIntermediateInfinityLocalLength_eq,
    ← Polynomial.count_roots]
  rw [← Nat.cast_sum, Multiset.toFinset_sum_count_eq, ← Nat.cast_add,
    reeIntermediateDifferential_total_degree]

end Ree.RationalEquationField
