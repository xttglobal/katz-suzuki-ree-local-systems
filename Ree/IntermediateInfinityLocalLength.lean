/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.IntermediateIntrinsicPointLength
public import Ree.IntermediateDifferentialDegree
public import Ladic.RationalInfinityLocalOrder

/-! The relative differential length at the inverse source origin equals
the previously computed infinity order. The target coordinate is chosen
so that its denominator is invertible at that point. -/

@[expose] public noncomputable section
namespace Ree.RationalEquationField
open scoped Classical

def reeIntermediateInfinityTargetChart (n : ℕ) : Bool :=
  if (reeIntermediateCoordinate n).num.natDegree ≤
      (reeIntermediateCoordinate n).denom.natDegree then false else true

theorem reeIntermediateInfinityTargetChart_coordinate (n : ℕ) :
    reeIntermediateAtlasCoordinate n true (reeIntermediateInfinityTargetChart n) =
      (Ladic.RationalInversion.coordinateInversion (LaurentTower.Constants n)).symm
        (Ladic.rationalInfinityTarget (reeIntermediateCoordinate n)) := by
  unfold reeIntermediateInfinityTargetChart Ladic.rationalInfinityTarget
  split_ifs
  · rfl
  · rw [reeIntermediateAtlasCoordinate_reciprocal]
    exact (map_inv₀
      (Ladic.RationalInversion.coordinateInversion (LaurentTower.Constants n)).symm
      (reeIntermediateCoordinate n)).symm

theorem reeIntermediateInfinityTargetChart_regular (n : ℕ) :
    (reeIntermediateAtlasCoordinate n true (reeIntermediateInfinityTargetChart n)).denom.eval 0 ≠ 0 := by
  rw [reeIntermediateInfinityTargetChart_coordinate]
  exact Ladic.rationalInfinity_inverseChart_regular _
    (reeIntermediateAtlasCoordinate_ne_zero n false false)

theorem reeIntermediateAtlasInfinity_rootMultiplicity (n : ℕ) (t : Bool) :
    (Ladic.rationalWronskian (reeIntermediateAtlasCoordinate n true t)).rootMultiplicity 0 =
      reeIntermediateInfinityOrder n := by
  have hh := Ladic.rationalInfinity_inverseChart_order (reeIntermediateCoordinate n)
    (reeIntermediateAtlasCoordinate_ne_zero n false false) (reeIntermediateWronskian_ne_zero n)
  rw [← reeIntermediateInfinityTargetChart_coordinate, reeIntermediateCoordinate_degree] at hh
  rw [reeIntermediateAtlasWronskian_target_independent] at hh ⊢
  have hbound := reeIntermediateWronskian_degree_le n
  change ((Ladic.rationalWronskian (reeIntermediateAtlasCoordinate n true false)).rootMultiplicity 0 : ℤ) =
    2*(q n^3+1 : ℕ) - (reeIntermediateWronskian n).natDegree - 2 at hh
  unfold reeIntermediateInfinityOrder
  omega

theorem reeIntermediateAtlasInfinityKaehler_length (n : ℕ) (t : Bool)
    (hc : (reeIntermediateAtlasCoordinate n true t).denom.eval 0 ≠ 0) :
    Module.length
      (Ladic.rationalChartLocalRing (reeIntermediateAtlasCoordinate n true t).denom
        (reeIntermediateAtlasPoint n true t 0 hc))
      (Ladic.rationalChartLocalDifferentials (reeIntermediateAtlasCoordinate n true t).num
        (reeIntermediateAtlasCoordinate n true t).denom
        (reeIntermediateAtlasPoint n true t 0 hc)) =
          (reeIntermediateInfinityOrder n : ℕ∞) := by
  rw [reeIntermediateAtlasPointKaehler_length, reeIntermediateAtlasInfinity_rootMultiplicity]

end Ree.RationalEquationField
