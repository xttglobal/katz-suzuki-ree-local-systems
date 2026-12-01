/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.RationalActualPointCover
public import Ree.IntermediateFullDifferentialSupport
public import Mathlib.Topology.Instances.ENat
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-! The original coordinate total is now the sum of the original global
different ideal-sheaf coefficients over all source scheme points. -/
@[expose] public noncomputable section
namespace Ree.RationalEquationField
open AlgebraicGeometry TopologicalSpace
open scoped Classical BigOperators

def reeIntermediateActualDifferentSupport (n : ℕ) : Finset (gluedBaseScheme n) :=
  (reeIntermediateWronskian n).roots.toFinset.image (baseFinitePoint n) ∪ {baseInfinityPoint n}

def reeIntermediateActualTotalDifferent (n : ℕ) : ℕ∞ :=
  ∑' y : gluedBaseScheme n, reeIntermediateDifferentIdealSheafLength n y

theorem reeIntermediateActualDifferentSupport_zero_off (n : ℕ) (y : gluedBaseScheme n)
    (hy : y ∉ reeIntermediateActualDifferentSupport n) :
    reeIntermediateDifferentIdealSheafLength n y = 0 := by
  by_cases hg : y = genericPoint (gluedBaseScheme n)
  · exact (congrArg (reeIntermediateDifferentIdealSheafLength n) hg).trans
      (reeIntermediateDifferentIdealSheafLength_generic_zero n)
  rcases baseNonGeneric_actualPoint_cover n y hg with ⟨c, rfl⟩ | hi
  · have hc : c ∉ (reeIntermediateWronskian n).roots.toFinset := fun hc =>
      hy (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hc))
    exact reeIntermediateDifferentIdealSheafLength_zero_off_support n c hc
  · exact (hy (Finset.mem_union_right _ (Finset.mem_singleton.mpr hi))).elim

theorem reeIntermediateActualTotalDifferent_eq_coordinate_sum (n : ℕ) :
    reeIntermediateActualTotalDifferent n =
      (∑ c ∈ (reeIntermediateWronskian n).roots.toFinset,
        reeIntermediateDifferentIdealSheafLength n (baseFinitePoint n c)) +
      reeIntermediateDifferentIdealSheafLength n (baseInfinityPoint n) := by
  have hd : Disjoint ((reeIntermediateWronskian n).roots.toFinset.image (baseFinitePoint n))
      {baseInfinityPoint n} := by
    apply Finset.disjoint_left.mpr
    intro y hy hi
    obtain ⟨c, _, hc⟩ := Finset.mem_image.mp hy
    have he := hc.trans (Finset.mem_singleton.mp hi)
    exact baseInfinityPoint_not_mem_affine n ⟨⟨Ladic.polynomialPointIdeal c, inferInstance⟩, he⟩
  rw [reeIntermediateActualTotalDifferent,
    tsum_eq_sum (reeIntermediateActualDifferentSupport_zero_off n),
    reeIntermediateActualDifferentSupport, Finset.sum_union hd, Finset.sum_singleton,
    Finset.sum_image]
  exact fun c _ d _ h => baseFinitePoint_injective n h

theorem reeIntermediateActualTotalDifferent_eq (n : ℕ) :
    reeIntermediateActualTotalDifferent n = ((2 * q n ^ 3 : ℕ) : ℕ∞) :=
  (reeIntermediateActualTotalDifferent_eq_coordinate_sum n).trans
    (reeIntermediateDifferentIdealSheafLength_total n)

end Ree.RationalEquationField
