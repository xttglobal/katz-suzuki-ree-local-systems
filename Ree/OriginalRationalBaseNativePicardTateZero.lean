/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.NativeRationalBasePicardTorsionFree
import Ree.OriginalProperCubicNativePicardNormAdd
import Ladic.NativeGeometricPicardTatePullback

/-! The Picard torsion Tate system of the original rational base is
zero, because its line torsion vanishes. Consequently the cubic Picard
norm induces zero on the integral and rational Tate systems. -/
noncomputable section
namespace Ree.InfinityChart
open AlgebraicGeometry Ladic
open scoped TensorProduct
variable {K : Type} [Field K] [CharP K 3]
variable (ℓ : ℕ) [Fact ℓ.Prime]

theorem originalRationalBaseNativePicardTate_zero
    (x : additiveTorsionTate (NativeGeometricPicard (RationalBase.base (K := K))) ℓ) :
    x=0 := by
  apply Subtype.ext
  funext r
  apply Subtype.ext
  change (x.val r).val=0
  exact RationalBase.nativeRationalBasePicard_torsion_zero (x.val r).val (ℓ^r)
    (pow_pos (Fact.out : ℓ.Prime).pos r) (x.val r).property

theorem originalRationalBaseNativePicardRationalTate_zero
    (x : ℚ_[ℓ] ⊗[ℤ_[ℓ]]
      additiveTorsionTate (NativeGeometricPicard (RationalBase.base (K := K))) ℓ) : x=0 := by
  refine TensorProduct.induction_on x ?_ ?_ ?_
  · rfl
  · intro a v
    rw [originalRationalBaseNativePicardTate_zero ℓ v]
    simp only [TensorProduct.tmul_zero]
  · intro a b ha hb
    rw [ha,hb,add_zero]

variable (n : ℕ) (s : K) (hs : s ≠ 0)

theorem originalProperCubicNativePicardNormTate_zero
    (x : additiveTorsionTate (NativeGeometricPicard (properCubicScheme n s hs)) ℓ) :
    additiveTorsionTateLinearMap (originalProperCubicNativePicardNormAddHom n s hs) ℓ x=0 :=
  originalRationalBaseNativePicardTate_zero ℓ _

theorem originalProperCubicNativePicardNormRationalTate_zero
    (x : ℚ_[ℓ] ⊗[ℤ_[ℓ]]
      additiveTorsionTate (NativeGeometricPicard (properCubicScheme n s hs)) ℓ) :
    (additiveTorsionTateLinearMap (originalProperCubicNativePicardNormAddHom n s hs) ℓ).baseChange
      ℚ_[ℓ] x=0 := originalRationalBaseNativePicardRationalTate_zero ℓ _

end Ree.InfinityChart
