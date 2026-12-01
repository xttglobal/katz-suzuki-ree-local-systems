/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiFiniteCoverBaseChangeSource
import ReeCohomologyProperSupportFibre

/-! Apply the common proper-support stalk formula to the unprojected
Suzuki finite cover before taking its character summand. -/
noncomputable section
namespace Suzuki.FiniteCoverStalk
open Ladic Katz.CoverCharacter

theorem finiteCoverBaseChangeOfProperSupport (ℓ : ℕ) [Fact ℓ.Prime]
    (properSupport : ProperSupportFibreTheorem (fourthCoefficientField ℓ) ℓ) :
    FiniteCoverBaseChange ℓ :=
  finiteCoverBaseChange ℓ (finiteCoverCompactBaseChange _ ℓ properSupport)

end Suzuki.FiniteCoverStalk
