/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.OriginalLaurentFirstCoordinateField
import Ree.OriginalLaurentPoleBaseDegree

/- The first-coordinate field has degree q over the separately typed
Laurent base in U=1/S, with the source embedding. -/
noncomputable section
namespace Ree.LaurentTower
set_option autoImplicit false

theorem tameInverseField_le_firstField (n : ℕ) : tameInverseField n ≤ firstField n := by
  apply IntermediateField.adjoin_le_iff.mpr
  intro x hx
  rw [Set.mem_singleton_iff] at hx
  exact hx ▸ (firstField n).inv_mem (originalPole_mem_firstField n)

instance firstCoordinateInversePoleAlgebra (n : ℕ) :
    Algebra (tameInverseField n) (firstField n) :=
  (IntermediateField.inclusion (tameInverseField_le_firstField n)).toAlgebra

instance (priority := 2000) firstCoordinateInversePoleSMul (n : ℕ) :
    SMul (tameInverseField n) (firstField n) :=
  (firstCoordinateInversePoleAlgebra n).toSMul

instance (priority := 2000) firstCoordinateInversePoleModule (n : ℕ) :
    Module (tameInverseField n) (firstField n) :=
  @Algebra.toModule _ _ _ _ (firstCoordinateInversePoleAlgebra n)

theorem firstCoordinateInversePole_degree (n : ℕ) :
    Module.finrank (tameInverseField n) (firstField n) = q n := by
  have hbase : Module.finrank (Base n) (tameInverseField n) = q n - 1 :=
    (congrArg (fun L : IntermediateField (Base n) (Extension n) =>
      Module.finrank (Base n) L) (Ladic.adjoin_inverse (pole n))).trans
      (tameField_finrank n)
  letI : IsScalarTower (Base n) (tameInverseField n) (firstField n) :=
    IsScalarTower.of_algebraMap_eq' rfl
  have ht := Module.finrank_mul_finrank (Base n) (tameInverseField n) (firstField n)
  rw [hbase, firstField_finrank] at ht
  exact mul_left_cancel₀ (Nat.sub_pos_of_lt (q_gt_one n)).ne'
    (ht.trans (Nat.mul_comm (q n) (q n - 1)))

def originalPoleBaseFirstEmbedding (n : ℕ) : OriginalPoleBase n →+* firstField n :=
  (IntermediateField.inclusion (tameInverseField_le_firstField n)).toRingHom.comp
    (originalPoleBaseToTame n).toRingHom

instance originalPoleBaseFirstAlgebra (n : ℕ) : Algebra (OriginalPoleBase n) (firstField n) :=
  (originalPoleBaseFirstEmbedding n).toAlgebra

instance (priority := 2000) originalPoleBaseFirstSMul (n : ℕ) :
    SMul (OriginalPoleBase n) (firstField n) := (originalPoleBaseFirstAlgebra n).toSMul

instance (priority := 2000) originalPoleBaseFirstModule (n : ℕ) :
    Module (OriginalPoleBase n) (firstField n) :=
  @Algebra.toModule _ _ _ _ (originalPoleBaseFirstAlgebra n)

theorem originalPoleBaseFirst_degree (n : ℕ) :
    Module.finrank (OriginalPoleBase n) (firstField n) = q n := by
  have hc : (algebraMap (tameInverseField n) (firstField n)).comp
      (originalPoleBaseToTame n).toRingHom =
      (RingEquiv.refl (firstField n)).toRingHom.comp
        (algebraMap (OriginalPoleBase n) (firstField n)) := rfl
  exact (Algebra.finrank_eq_of_equiv_equiv (originalPoleBaseToTame n)
    (RingEquiv.refl (firstField n)) hc).trans (firstCoordinateInversePole_degree n)

theorem originalPoleBaseFirst_parameter (n : ℕ) :
    ((algebraMap (OriginalPoleBase n) (firstField n)
      ⟨HahnSeries.single (1 : ℤ) (1 : Constants n)⟩ : firstField n) : Extension n) =
      (pole n)⁻¹ :=
  originalPoleBase_parameter n

theorem originalPoleBaseFirst_constant (n : ℕ) (x : Constants n) :
    ((algebraMap (OriginalPoleBase n) (firstField n) ⟨HahnSeries.C x⟩ : firstField n) :
      Extension n) = algebraMap (Base n) (Extension n) (HahnSeries.C x) :=
  originalPoleBase_constant n x

end Ree.LaurentTower
