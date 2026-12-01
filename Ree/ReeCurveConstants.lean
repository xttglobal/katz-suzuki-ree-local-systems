/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.ReeCurveCech

@[expose] public noncomputable section
namespace Ree.InfinityChart
open Polynomial Ladic
open scoped LaurentPolynomial
variable {K : Type} [Field K] [CharP K 3]

/-! The intersection of the images of the two chart section maps is the
constant line. -/

theorem overlapSectionBasis_zero (n : ℕ) (s : K) :
    overlapSectionBasis n s (0, 0) = (1 : OverlapAlgebra n s) := by
  rw [overlapSectionBasis_apply]
  simp only [LaurentPolynomial.T_zero, map_one, Fin.val_zero, pow_zero, mul_one]

theorem sectionRanges_inf (n : ℕ) (s : K) (hs : s ≠ 0) :
    LinearMap.range (affineToOverlapAlg n s).toLinearMap ⊓
      LinearMap.range (infinityToOverlapAlg n s hs).toLinearMap =
        Submodule.span K {(1 : OverlapAlgebra n s)} := by
  classical
  apply le_antisymm
  · intro x hx
    have ha := hx.1
    have hb := hx.2
    rw [affine_image_span] at ha
    rw [infinity_image_span] at hb
    have hsupport : (↑((overlapSectionBasis n s).repr x).support : Set (ℤ × Fin 3)) ⊆
        {((0, 0) : ℤ × Fin 3)} := by
      rintro ⟨j, i⟩ hj
      have hA := (overlapSectionBasis n s).mem_span_image.mp ha hj
      have hB := (overlapSectionBasis n s).mem_span_image.mp hb hj
      change j ≤ 0 at hA
      change (i : ℕ)*scaleExponent n ≤ j at hB
      apply Set.mem_singleton_iff.mpr
      have hr := scaleExponent_pos n
      fin_cases i <;> norm_num at hB ⊢ <;> omega
    have hmem := (overlapSectionBasis n s).mem_span_image.mpr hsupport
    simpa only [Set.image_singleton, overlapSectionBasis_zero] using hmem
  · apply Submodule.span_le.mpr
    rintro x (rfl : x = 1)
    exact ⟨⟨1, map_one (affineToOverlapAlg n s)⟩,
      ⟨1, map_one (infinityToOverlapAlg n s hs)⟩⟩

theorem common_section_constant (n : ℕ) (s : K) (hs : s ≠ 0) (x : OverlapAlgebra n s) :
    x ∈ LinearMap.range (affineToOverlapAlg n s).toLinearMap ∧
      x ∈ LinearMap.range (infinityToOverlapAlg n s hs).toLinearMap ↔
        ∃ c : K, algebraMap K (OverlapAlgebra n s) c = x := by
  change x ∈ LinearMap.range (affineToOverlapAlg n s).toLinearMap ⊓
    LinearMap.range (infinityToOverlapAlg n s hs).toLinearMap ↔ _
  rw [sectionRanges_inf, Submodule.mem_span_singleton]
  simp only [Algebra.smul_def, mul_one]

end Ree.InfinityChart
