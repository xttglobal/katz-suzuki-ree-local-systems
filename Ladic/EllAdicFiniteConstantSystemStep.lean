/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.EllAdicFiniteConstantSystem
public import Ladic.CompatibleRootCoordinatesLift

/-! Identification of the adjacent finite coefficient reductions with those
used by the compatible primitive-root system. Kept separate so completion
does not depend on primitive roots or Kummer sheaves. -/

@[expose] public noncomputable section
open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- Scalar reduction identity, before applying any sheaf functor. -/
theorem padicFiniteRingSystem_additive_step (p n : ℕ) :
    (forget₂ RingCat Ab.{u + 1}).map
        ((padicFiniteRingSystem.{u} p).map (homOfLE (Nat.le_succ n)).op) =
      liftedZmodPowerReduction.{u} p n := by
  apply AddCommGrpCat.ext
  intro a
  rfl

/-- Adjacent transition maps are the same reductions used by the compatible
primitive-root tower. -/
theorem ellAdicFiniteConstantSystem_step (X : Scheme.{u}) (p : ℕ)
    [Fact p.Prime] (n : ℕ) :
    (ellAdicFiniteConstantSystem X p).map (homOfLE (Nat.le_succ n)).op =
      (constantSheaf (ProEt.topology X) Ab.{u + 1}).map
        (liftedZmodPowerReduction.{u} p n) :=
  congrArg ((constantSheaf (ProEt.topology X) Ab.{u + 1}).map)
    (padicFiniteRingSystem_additive_step p n)

end Ladic
