/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeGeometryDeckMaps
import ReeProductRingExt

/-! Generator images for the two deck maps of the original Ree product
algebra. -/

noncomputable section
namespace Ree.LaurentTower
open Ladic Polynomial
open scoped TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000

variable {L : Type} [Field L] [CharP L 3] (n : ℕ) (s : L)
local notation "AFF" => OriginalLocalFourierProductAlgebra n s
local notation "CU" => LocalQuotientCurveAlgebra n s
local notation "QU" => OriginalLocalFourierQuadraticAlgebra s
local notation "X₀" => ((1 : CU) ⊗ₜ[L[X]] quadraticKummerGenerator (C s * X))
local notation "Y₀" => (localQuotientCurveY n s ⊗ₜ[L[X]] (1 : QU))

theorem originalProductCubicDeck_base (d : ZMod 3) (p : L[X]) :
    originalLocalFourierCubicTensorDeck n s (Multiplicative.ofAdd d)
      (algebraMap L[X] AFF p) = algebraMap L[X] AFF p :=
  (originalLocalFourierCubicTensorDeck n s (Multiplicative.ofAdd d)).commutes p

theorem originalProductCubicDeck_X (d : ZMod 3) :
    originalLocalFourierCubicTensorDeck n s (Multiplicative.ofAdd d) X₀ = X₀ := by
  rw [originalLocalFourierCubicTensorDeck, Algebra.TensorProduct.map_tmul, map_one]
  rfl

theorem originalProductCubicDeck_Y (d : ZMod 3) :
    originalLocalFourierCubicTensorDeck n s (Multiplicative.ofAdd d) Y₀ =
      Y₀ + algebraMap L[X] AFF (C (primeASConstant 3 d)) := by
  rw [originalLocalFourierCubicTensorDeck, Algebra.TensorProduct.map_tmul]
  change (primeASDeckEquiv 3 (descentPhase n s) d (primeASGenerator 3 (descentPhase n s)) ⊗ₜ[L[X]]
      (1 : QU)) = _
  rw [primeASDeckEquiv_generator, TensorProduct.add_tmul]
  have hd : primeASConstant 3 (A := L[X]) d = C (primeASConstant 3 d) := by
    rw [← ZMod.natCast_zmod_val d]
    simp only [map_natCast]
  rw [hd]
  rfl

theorem originalProductQuadraticDeck_base (p : L[X]) :
    originalLocalFourierQuadraticTensorReflection n s (algebraMap L[X] AFF p) =
      algebraMap L[X] AFF p := by
  let r := originalLocalFourierQuadraticTensorReflection n s
  change r (algebraMap CU AFF (algebraMap L[X] CU p)) =
    algebraMap CU AFF (algebraMap L[X] CU p)
  exact r.commutes _

theorem originalProductQuadraticDeck_Y :
    originalLocalFourierQuadraticTensorReflection n s Y₀ = Y₀ :=
  (originalLocalFourierQuadraticTensorReflection n s).commutes _

theorem originalProductQuadraticDeck_X (hs : s ≠ 0) :
    originalLocalFourierQuadraticTensorReflection n s X₀ = -X₀ := by
  letI := quadraticCurveQuotientAlgebra n s
  let e := originalLocalFourierProductCurveEquiv n s hs
  have hx : e X₀ = quadraticLocalCurveX n s :=
    originalLocalFourierProductCurveEquiv_root n s hs
  have h := AlgHom.congr_fun (originalLocalFourierProductCurveEquiv_reflection n s hs) X₀
  change e (originalLocalFourierQuadraticTensorReflection n s X₀) =
    quadraticLocalCurveReflection n s (e X₀) at h
  apply e.injective
  rw [h, map_neg, hx, quadraticLocalCurveReflection_X]

end Ree.LaurentTower
