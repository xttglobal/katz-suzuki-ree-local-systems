/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiGrossMonodromyOriginalAffineStalk

noncomputable section
namespace Suzuki.GrossMonodromy
open AlgebraicGeometry CategoryTheory Ladic Module
set_option autoImplicit false

section OriginalRealization
variable {k Ω : Type} [Field k] [CharP k 2] [Field Ω] [IsAlgClosed Ω]
  (n ℓ : ℕ) [Fact ℓ.Prime] (y : Spec (.of Ω) ⟶ Spec (.of (Polynomial k)))

/-- Realizations of the original lisse sheaf at the affine-power
points, with the uniform rank proved by Katz. -/
structure OriginalAffinePowerStalks where
  atPoint (γ : kˣ) : OriginalAffineAiryAction n ℓ (y ≫ affineKummerOriginalMap k n γ)
  rankAt (γ : kˣ) :
    finrank (fourthCoefficientField ℓ)
      (OriginalAffineAiryStalk n ℓ (y ≫ affineKummerOriginalMap k n γ)) = D n

end OriginalRealization
end Suzuki.GrossMonodromy
