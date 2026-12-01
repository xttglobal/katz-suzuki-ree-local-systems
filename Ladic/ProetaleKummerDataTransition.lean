/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ProetaleKummerData
public import Ladic.MonicCoefficientTransitionSquare

/-! Transition naturality for the Kummer data, proved solely from its
verified inclusion laws. Kernel construction bodies remain private. -/

public noncomputable section
universe u
namespace Ladic
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme

/-- Geometric pullback commutes with the root-power transition. -/
theorem kummerRootsPullback_transition {X Y : Scheme.{u}} (f : X ⟶ Y) (ℓ r : ℕ) :
    (kummerInverseImage f).map (kummerTransition Y ℓ r) ≫ kummerRootsPullback f (ℓ ^ r) =
      kummerRootsPullback f (ℓ ^ (r + 1)) ≫ kummerTransition X ℓ r :=
  monicCoefficientTransitionSquare (kummerInverseImage f)
    (kummerInclusion Y (ℓ ^ r)) (kummerInclusion Y (ℓ ^ (r + 1)))
    (kummerInclusion X (ℓ ^ r)) (kummerInclusion X (ℓ ^ (r + 1)))
    (kummerGmPullback f) (kummerRootsPullback f (ℓ ^ r))
    (kummerRootsPullback f (ℓ ^ (r + 1)))
    (kummerTransition Y ℓ r) (kummerTransition X ℓ r)
    (kummerPower Y ℓ) (kummerPower X ℓ)
    (kummerRootsPullback_inclusion f (ℓ ^ r))
    (kummerRootsPullback_inclusion f (ℓ ^ (r + 1)))
    (kummerTransition_inclusion Y ℓ r) (kummerTransition_inclusion X ℓ r)
    (kummerGmPullback_power f ℓ)

end Ladic
