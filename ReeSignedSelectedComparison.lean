/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeSignedStalkAction
import ReeGeometrySelectedInterface

/-! The chosen full and character comparison at the signed completed Fourier point. -/
noncomputable section
namespace Ree.RationalEquationField
open AlgebraicGeometry CategoryTheory Ladic Ree.LaurentTower Ree.FourierGrossStalk
open Katz.GaussChartSpecialization
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {n : ℕ} (hn : 1 ≤ n) {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharP Ω 3]
variable (ι : reeLaurentClosure n →+* Ω) (ℓ : ℕ) [Fact ℓ.Prime] [NeZero (ℓ : Ω)]
variable (k : Type) [Field k] [CharP k 3] [IsAlgClosed k]
local notation "E" => primeCoefficientField 3 ℓ
local notation "sv" => signedChartCompleteUnit hn ι
local notation "j" => originalGeometryFibreOpen n (sv : Ω) (signedChartCompleteUnit hn ι).ne_zero
local notation "Q" => ReeTransitionData.compactPair (k := k) (originalReeDeckResidue n true 0)
local notation "C" => ReeTransitionData.compactPair (k := k) (originalReeDeckResidue n false 1)
abbrev signedCubicEigenvalue := (↑((originalFourierProductCharacter ℓ) cubic)⁻¹ : E)
abbrev signedSelectedResidue := reeResidueCharacter n E (signedCubicEigenvalue ℓ) Q C

structure SignedSelectedComparison where
  whole : CompactHOne E (reeResidueOpen n k) ≃ₗ[E] CompactHOne E j
  selected : signedSelectedResidue (n := n) ℓ k ≃ₗ[E] originalCharacter n ℓ sv
  underlying (x : signedSelectedResidue (n := n) ℓ k) :
    (selected x : CompactHOne E j) = whole (x : CompactHOne E (reeResidueOpen n k))

end Ree.RationalEquationField
