/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.EllAdicHOneLimit
import Ladic.PrimitiveRootKummerTower

/-! A named scalar-free interface to the checked ℓ-adic H¹ comparison
with the finite constant-coefficient inverse system. -/
noncomputable section
universe u
namespace Ladic
open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
variable (X : Scheme.{u}) (ℓ : ℕ) [Fact ℓ.Prime]

def nativeEllAdicHOneFiniteTowerEquiv :
    X.EllAdicCohomology ℓ 1 ≃+ finiteCoefficientCohomologyTower X ℓ 1 :=
  ellAdicHOneLimitEquiv X ℓ

theorem nativeEllAdicHOneFiniteTowerEquiv_coordinate
    (x : X.EllAdicCohomology ℓ 1) (r : ℕ) :
    (nativeEllAdicHOneFiniteTowerEquiv X ℓ x).val r =
      Sheaf.H.map ((ellAdicConstantCone X ℓ).π.app (op r)) 1 x :=
  ellAdicHOneLimitEquiv_coordinate X ℓ x r

end Ladic
