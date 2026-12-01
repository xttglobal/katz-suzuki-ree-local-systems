/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.LaurentFirstDegree
import Ree.OriginalLaurentRecenterLinearTerm
import Mathlib.FieldTheory.IntermediateField.Algebraic

/- The source approximations belong to the first-coordinate field. Its
relative degree over the pole field is q, without adding a centre field. -/
noncomputable section
namespace Ree.LaurentTower
set_option autoImplicit false

theorem originalR_mem_firstField (n : ℕ) : (coordinates n).R ∈ firstField n :=
  IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)

theorem originalPole_mem_firstField (n : ℕ) : pole n ∈ firstField n := by
  rw [← (equations n).1]
  exact (firstField n).sub_mem
    ((firstField n).toSubfield.pow_mem (originalR_mem_firstField n) (q n)) (originalR_mem_firstField n)

theorem originalConstant_mem_firstField (n : ℕ) (x : Constants n) :
    originalClusterCoefficientMap n x ∈ firstField n :=
  (firstField n).algebraMap_mem (HahnSeries.C x)

theorem originalFiniteConstant_mem_firstField (n : ℕ) (x : FiniteConstants n) :
    constantEmbedding n x ∈ firstField n := by
  exact (firstField n).algebraMap_mem _

theorem originalClusterNativeDelta_mem_firstField (n : ℕ) :
    originalClusterNativeDelta n ∈ firstField n :=
  originalConstant_mem_firstField n _

theorem originalClusterZeta_mem_firstField (n : ℕ) (eta : (FiniteConstants n)ˣ) :
    originalClusterZeta n eta ∈ firstField n :=
  (firstField n).mul_mem (originalClusterNativeDelta_mem_firstField n)
    (originalFiniteConstant_mem_firstField n eta.val)

theorem originalClusterS_mem_firstField (n : ℕ) : originalClusterS n ∈ firstField n :=
  (firstField n).mul_mem (originalClusterNativeDelta_mem_firstField n)
    (originalPole_mem_firstField n)

theorem originalClusterR_mem_firstField (n : ℕ) (a : FiniteConstants n) :
    originalClusterR n a ∈ firstField n :=
  (firstField n).mul_mem (originalClusterNativeDelta_mem_firstField n)
    ((firstField n).add_mem (originalR_mem_firstField n)
      (originalFiniteConstant_mem_firstField n a))

theorem originalClusterFirstChartPoint_mem_firstField (n : ℕ)
    (eta : (FiniteConstants n)ˣ) (a : FiniteConstants n) :
    originalClusterFirstChartPoint n eta a ∈ firstField n :=
  (firstField n).mul_mem (originalClusterZeta_mem_firstField n eta)
    ((firstField n).add_mem (firstField n).one_mem
      ((firstField n).div_mem (originalClusterR_mem_firstField n a)
        (originalClusterS_mem_firstField n)))

theorem originalClusterRecenterShift_mem_firstField (n : ℕ)
    (eta : (FiniteConstants n)ˣ) : originalClusterRecenterShift n eta ∈ firstField n :=
  (firstField n).div_mem
    ((firstField n).neg_mem ((firstField n).toSubfield.pow_mem
      (originalClusterZeta_mem_firstField n eta) (h n)))
    ((firstField n).toSubfield.pow_mem (originalClusterS_mem_firstField n) (h n + 1))

theorem originalClusterRecenterChartPoint_mem_firstField (n : ℕ)
    (eta : (FiniteConstants n)ˣ) (a : FiniteConstants n) :
    originalClusterRecenterChartPoint n eta a ∈ firstField n :=
  (firstField n).add_mem (originalClusterFirstChartPoint_mem_firstField n eta a)
    (originalClusterRecenterShift_mem_firstField n eta)

theorem tameField_le_firstField (n : ℕ) : tameField n ≤ firstField n := by
  apply IntermediateField.adjoin_le_iff.mpr
  intro x hx
  rw [Set.mem_singleton_iff] at hx
  exact hx ▸ originalPole_mem_firstField n

instance firstCoordinatePoleAlgebra (n : ℕ) : Algebra (tameField n) (firstField n) :=
  (IntermediateField.inclusion (tameField_le_firstField n)).toAlgebra

instance (priority := 2000) firstCoordinatePoleSMul (n : ℕ) :
    SMul (tameField n) (firstField n) := (firstCoordinatePoleAlgebra n).toSMul

instance (priority := 2000) firstCoordinatePoleModule (n : ℕ) :
    Module (tameField n) (firstField n) :=
  @Algebra.toModule _ _ _ _ (firstCoordinatePoleAlgebra n)

theorem firstCoordinatePole_degree (n : ℕ) :
    Module.finrank (tameField n) (firstField n) = q n := by
  have ht := Module.finrank_mul_finrank (Base n) (tameField n) (firstField n)
  rw [tameField_finrank, firstField_finrank] at ht
  exact mul_left_cancel₀ (Nat.sub_pos_of_lt (q_gt_one n)).ne'
    (ht.trans (Nat.mul_comm (q n) (q n - 1)))

end Ree.LaurentTower
