/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.ReeCurveConstants
public import Ree.AuxiliaryCubicIrreducible

@[expose] public noncomputable section

/-! The chart maps are injective, and compatible chart sections are the
images of one constant. The intersection calculation is the previously
proved `common_section_constant`. -/

namespace Ree.InfinityChart
open Ladic
variable {K : Type} [Field K] [CharP K 3]

/-- The affine overlap map sends its power basis to distinct elements of
the Laurent power basis, hence is injective. -/
theorem affineOverlapMap_injective (n : ℕ) (s : K) :
    Function.Injective (affineOverlapMap n s) := by
  have h : Function.Injective (affineToOverlapAlg n s).toLinearMap := by
    apply LinearMap.injective_of_linearIndependent (affineSectionBasis n s).span_eq
    change LinearIndependent K
      (fun a => affineToOverlapAlg n s (affineSectionBasis n s a))
    simp_rw [affineSectionBasis_image]
    apply (overlapSectionBasis n s).linearIndependent.comp
    intro a b hab
    apply Prod.ext
    · have h := congrArg Prod.fst hab
      dsimp at h
      omega
    · simpa using congrArg (fun p : ℤ × Fin 3 => p.2) hab
  exact h

/-- Compatible regular functions on the two charts are constants, with
the same constant on both charts. -/
theorem compatible_chart_sections_constant (n : ℕ) (s : K) (hs : s ≠ 0)
    (a : QuadraticLocalCurveAlgebra n s) (b : CoordinateAlgebra n s)
    (hab : affineOverlapMap n s a = infinityOverlapMap n s hs b) :
    ∃ c : K, algebraMap K (QuadraticLocalCurveAlgebra n s) c = a ∧
      algebraMap K (CoordinateAlgebra n s) c = b := by
  obtain ⟨c, hc⟩ := (common_section_constant n s hs
    (affineOverlapMap n s a)).mp ⟨⟨a, rfl⟩, ⟨b, hab.symm⟩⟩
  refine ⟨c, ?_, ?_⟩
  · apply affineOverlapMap_injective n s
    change affineToOverlapAlg n s (algebraMap K _ c) = _
    rw [(affineToOverlapAlg n s).commutes]
    exact hc
  · apply infinityOverlapMap_injective n s hs
    change infinityToOverlapAlg n s hs (algebraMap K _ c) = _
    rw [(infinityToOverlapAlg n s hs).commutes]
    exact hc.trans hab

end Ree.InfinityChart
