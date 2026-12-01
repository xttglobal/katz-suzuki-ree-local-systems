/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ProetaleKummerObjects
import all Ladic.ProetaleKummerObjects
import Ladic.ProetaleRootTransitionInclusion

/-! The root-power transitions and inclusion law, sealed independently
of all geometric inverse-image constructions. -/

public noncomputable section
universe u
namespace Ladic
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme

def kummerTransition (X : Scheme.{u}) (ℓ r : ℕ) :
    kummerRoots X (ℓ ^ (r + 1)) ⟶ kummerRoots X (ℓ ^ r) :=
  largeProetaleRootsOfUnityTransition X ℓ r

private theorem kummerTransition_inclusion_proof (X : Scheme.{u}) (ℓ r : ℕ) :
    kummerTransition X ℓ r ≫ kummerInclusion X (ℓ ^ r) =
      kummerInclusion X (ℓ ^ (r + 1)) ≫ kummerPower X ℓ :=
  largeProetaleRootsOfUnityTransition_inclusion X ℓ r

theorem kummerTransition_inclusion (X : Scheme.{u}) (ℓ r : ℕ) :
    kummerTransition X ℓ r ≫ kummerInclusion X (ℓ ^ r) =
      kummerInclusion X (ℓ ^ (r + 1)) ≫ kummerPower X ℓ :=
  kummerTransition_inclusion_proof X ℓ r

end Ladic
