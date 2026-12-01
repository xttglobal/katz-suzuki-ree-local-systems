/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.OriginalLaurentInversePoleFieldEquiv
import Mathlib.Algebra.Field.ULift

/- A separately typed Laurent base in U = 1/S permits the original
extension to retain its quotient-base algebra as well. The new embedding
and its q³ degree are constructed. -/
noncomputable section
namespace Ree.LaurentTower
set_option autoImplicit false

abbrev OriginalPoleBase (n : ℕ) := ULift.{0} (Base n)

def originalPoleBaseToTame (n : ℕ) : OriginalPoleBase n ≃+* tameInverseField n :=
  ULift.ringEquiv.trans (tameInverseLaurentEquiv n).symm

def originalPoleBaseEmbedding (n : ℕ) : OriginalPoleBase n →+* Extension n :=
  (tameInverseField n).subtype.comp (originalPoleBaseToTame n).toRingHom

instance originalPoleBaseAlgebra (n : ℕ) : Algebra (OriginalPoleBase n) (Extension n) :=
  (originalPoleBaseEmbedding n).toAlgebra

instance (priority := 2000) originalPoleBaseSMul (n : ℕ) :
    SMul (OriginalPoleBase n) (Extension n) :=
  (originalPoleBaseAlgebra n).toSMul

instance (priority := 2000) originalPoleBaseModule (n : ℕ) :
    Module (OriginalPoleBase n) (Extension n) :=
  @Algebra.toModule _ _ _ _ (originalPoleBaseAlgebra n)

theorem originalPoleBase_parameter (n : ℕ) :
    algebraMap (OriginalPoleBase n) (Extension n)
      ⟨HahnSeries.single (1 : ℤ) (1 : Constants n)⟩ = (pole n)⁻¹ := by
  change (((tameInverseLaurentEquiv n).symm
    (HahnSeries.single (1 : ℤ) (1 : Constants n)) : tameInverseField n) : Extension n) = _
  have h := (tameInverseLaurentEquiv n).symm_apply_apply (IntermediateField.AdjoinSimple.gen (Base n) (pole n)⁻¹)
  rw [tameInverseLaurentEquiv_gen] at h
  exact congrArg Subtype.val h

theorem originalPoleBase_constant (n : ℕ) (a : Constants n) :
    algebraMap (OriginalPoleBase n) (Extension n) ⟨HahnSeries.C a⟩ =
      algebraMap (Base n) (Extension n) (HahnSeries.C a) := by
  have h : (tameInverseLaurentEquiv n).symm (HahnSeries.C a) =
      algebraMap (Base n) (tameInverseField n) (HahnSeries.C a) := by
    apply (tameInverseLaurentEquiv n).injective
    rw [RingEquiv.apply_symm_apply, tameInverseLaurentEquiv_base,
      Ladic.laurentStrideScale_C]
  exact congrArg Subtype.val h

theorem originalPoleBase_degree (n : ℕ) :
    Module.finrank (OriginalPoleBase n) (Extension n) = q n ^ 3 := by
  have hc : (algebraMap (tameInverseField n) (Extension n)).comp
      (originalPoleBaseToTame n).toRingHom =
      (RingEquiv.refl (Extension n)).toRingHom.comp
        (algebraMap (OriginalPoleBase n) (Extension n)) := rfl
  exact (Algebra.finrank_eq_of_equiv_equiv (originalPoleBaseToTame n)
    (RingEquiv.refl (Extension n)) hc).trans (originalInversePoleField_degree n)

end Ree.LaurentTower
