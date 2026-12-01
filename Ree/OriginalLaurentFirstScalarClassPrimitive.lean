/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.OriginalLaurentFirstCoordinateField
import Ree.OriginalLaurentClusterFullPolarRoot

/- The complete polar scalar minus the Ree third-coordinate character
has an explicit primitive using R only. It belongs to the degree-q
first-coordinate field and contains no U or V. -/
noncomputable section
namespace Ree.LaurentTower
open Ladic
set_option autoImplicit false
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

def originalClusterScalarClassPrimitive (n : ℕ) (eta : (FiniteConstants n)ˣ)
    (a : FiniteConstants n) : Extension n :=
  nativeFrobeniusTraceScalar (2 * n + 1) (originalClusterPreFrobeniusScalar n eta a) +
    originalClusterRecenterASPrimitive n eta a -
      nativeFrobeniusTraceScalar n
        (originalClusterMu n eta * ((coordinates n).R + constantEmbedding n a) ^ (3 * h n + 2))

theorem originalClusterScalarClassPrimitive_equation (n : ℕ)
    (eta : (FiniteConstants n)ˣ) (a : FiniteConstants n) :
    originalClusterScalarClassPrimitive n eta a ^ 3 - originalClusterScalarClassPrimitive n eta a =
      originalClusterFullPolarScalar n eta a - originalClusterLambda n eta *
        ((coordinates n).R + constantEmbedding n a) ^ (2 * h n) * pole n := by
  have he : originalClusterScalarClassPrimitive n eta a =
      originalClusterFullPolarASPrimitive n eta a - originalClusterThirdASPrimitive n eta a := by
    dsimp [originalClusterScalarClassPrimitive, originalClusterFullPolarASPrimitive,
      originalClusterReducedScalarASPrimitive]
    ring
  rw [he, sub_pow_char]
  linear_combination originalClusterFullPolarASPrimitive_equation n eta a -
    originalClusterThirdASPrimitive_equation n eta a

theorem firstField_nativeTrace_mem (n d : ℕ) (x : Extension n) (hx : x ∈ firstField n) :
    nativeFrobeniusTraceScalar d x ∈ firstField n := by
  unfold nativeFrobeniusTraceScalar
  exact (firstField n).toSubalgebra.sum_mem fun i _ =>
    (firstField n).toSubfield.pow_mem hx (3 ^ i)

theorem originalClusterMu_mem_firstField (n : ℕ) (eta : (FiniteConstants n)ˣ) :
    originalClusterMu n eta ∈ firstField n :=
  (firstField n).mul_mem
    ((firstField n).toSubfield.pow_mem (originalClusterNativeDelta_mem_firstField n) (3 * h n + 3))
    (originalFiniteConstant_mem_firstField n eta.val)

theorem originalClusterPreFrobeniusScalar_mem_firstField (n : ℕ)
    (eta : (FiniteConstants n)ˣ) (a : FiniteConstants n) :
    originalClusterPreFrobeniusScalar n eta a ∈ firstField n :=
  (firstField n).sub_mem
    ((firstField n).add_mem
      ((firstField n).mul_mem (originalClusterZeta_mem_firstField n eta)
        ((firstField n).toSubfield.pow_mem (originalClusterR_mem_firstField n a) (3 * h n + 2)))
      ((firstField n).mul_mem
        ((firstField n).toSubfield.pow_mem (originalClusterZeta_mem_firstField n eta) (h n))
        ((firstField n).toSubfield.pow_mem (originalClusterR_mem_firstField n a) (2 * h n + 1))))
    ((firstField n).mul_mem
      ((firstField n).toSubfield.pow_mem (originalClusterZeta_mem_firstField n eta) (e n))
      (originalClusterR_mem_firstField n a))

theorem originalClusterRecenterASPrimitive_mem_firstField (n : ℕ)
    (eta : (FiniteConstants n)ˣ) (a : FiniteConstants n) :
    originalClusterRecenterASPrimitive n eta a ∈ firstField n := by
  apply firstField_nativeTrace_mem
  exact (firstField n).mul_mem
    ((firstField n).toSubfield.pow_mem (originalClusterZeta_mem_firstField n eta) (e n))
    (originalClusterR_mem_firstField n a)

theorem originalClusterScalarClassPrimitive_mem_firstField (n : ℕ)
    (eta : (FiniteConstants n)ˣ) (a : FiniteConstants n) :
    originalClusterScalarClassPrimitive n eta a ∈ firstField n := by
  apply (firstField n).sub_mem
  · exact (firstField n).add_mem
      (firstField_nativeTrace_mem n _ _ (originalClusterPreFrobeniusScalar_mem_firstField n eta a))
      (originalClusterRecenterASPrimitive_mem_firstField n eta a)
  · apply firstField_nativeTrace_mem
    exact (firstField n).mul_mem (originalClusterMu_mem_firstField n eta)
      ((firstField n).toSubfield.pow_mem
        ((firstField n).add_mem (originalR_mem_firstField n)
          (originalFiniteConstant_mem_firstField n a)) (3 * h n + 2))

end Ree.LaurentTower
