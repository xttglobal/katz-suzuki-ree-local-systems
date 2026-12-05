/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.ComponentModel.ReeSheetSplitSigned
import Full.Mathlib.KernelBridge

/-! # The split-chart inputs over the signed completion, proved

`reeSplitInputs_proved : ReeSplitInputs hn std`. This discharges the former hypothesis R2′
(`splitGenerator`, status D): the critical Gaussian factor sends `1 ⊗ gen` to the generator. The
identity is `gaussianScalarExtension_root` at the critical phase. `kernel_bridge` moves from the
lemma's statement to the hand-written one along unapplied leaf equalities, so the kernel never
compares two applications of the factor (`Full/Mathlib/KernelBridge.lean`). -/

noncomputable section
namespace Ree.RationalEquationField
open Polynomial Ladic Katz Katz.GaussChartSpecialization Ree.LaurentTower Katz.ComponentModel
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 150000

variable {n : ℕ} (hn : 1 ≤ n) (std : Katz.LaurentCompletionTheory)
local notation "L₁" => (reeSignedCompletion hn std).L
local notation "v₁" => (reeSignedCompletion hn std).v
local notation "c₀" => signedCompletedConstants hn std

local instance reeSplitProvedGround : Algebra (LaurentTower.firstField n) L₁ :=
  signedCompletedFirstAlgebra hn std
local instance reeSplitProvedGroundVal :
    (LaurentTower.firstCoordinateValuation n).HasExtension v₁ :=
  signedCompletedFirst_hasExtension hn std

/-- **The split-chart inputs over the signed completion** (formerly hypothesis R2′). -/
theorem reeSplitInputs_proved : ReeSplitInputs hn std :=
  reeSplitInputs_of_generator hn std (by
    letI : Algebra (Ree.LaurentTower.Constants n)[X] (unitGaussCompletion v₁) :=
      ((polynomialUnitGaussEmbedding v₁).comp (Polynomial.mapRingHom c₀)).toAlgebra
    letI := reeGauss_nontrivial v₁
    kernel_bridge gaussianScalarExtension_root (X ^ 2 : (Ree.LaurentTower.Constants n)[X])
      (polynomialUnitGaussEmbedding v₁ (X ^ 2)) (constantGaussPhase v₁ c₀))

end Ree.RationalEquationField

#print axioms Ree.RationalEquationField.reeSplitInputs_proved
