/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiIrreducibleScalarDescent
import SuzukiKatzMonodromy

/-! The chart inertia and the Gross inertia act on the same descended
stalk. Its absolute irreducibility implies the finite-coefficient local
irreducibility used by the specialization argument. -/
noncomputable section
namespace Suzuki.GrossMonodromy
open AlgebraicGeometry CategoryTheory Ladic Module Representation
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 4000
variable (n : ℕ) (C : GeometricValuedClosure (grossBaseValue n))
  (κ : GeometricConstantsˣ) (ℓ : ℕ) [Fact ℓ.Prime] [NeZero (ℓ : GeometricConstants)]
  (desc : closedDescendedAction n C κ ℓ)
  [fd : FiniteDimensional (fourthCoefficientField ℓ) (descendedChartModule n C ℓ κ)]
  (rank : finrank (fourthCoefficientField ℓ) (descendedChartModule n C ℓ κ) = D n)
local notation "T" => fourthCoefficientField ℓ
local notation "act" => (closedNormalizedAction n C κ ℓ desc).action
local notation "inertia" => closureInertiaMap n C

theorem closureStalkIrreducible_of_absolute (transport : InertiaPoint.GeometricPointTransport)
    (absolute : Representation.IsIrreducible ((suzukiScalarExtension n act rank).comp inertia)) :
    (closureStalkRepresentation n C κ ℓ transport).IsIrreducible := by
  letI : Nontrivial (descendedChartModule n C ℓ κ) :=
    Module.nontrivial_of_finrank_pos (R := T) (by rw [rank]; exact Nat.mul_pos (h_pos n) (by have := q_gt_one n; omega))
  letI : Representation.IsIrreducible (scalarExtension (AlgebraicClosure T)
      (finBasisOfFinrankEq T _ rank) ((act).comp inertia)) := absolute
  have h := irreducibleFromScalarExtension (F := AlgebraicClosure T) (finBasisOfFinrankEq T _ rank) ((act).comp inertia)
  let eq := @descendedGrossMonodromy_inertia n C.Ω _ _ _ _ κ C.value ℓ _ 
    (scaledChartBaseAlgebra n κ C.Ω) (closureChartAlgebra n C κ) (constantsInChartField n)
    (constantsInChartField_scalarTower n) (closureChartTower n C κ) rfl
    (closedNormalizedAction n C κ ℓ desc) transport
  exact irreducibleFromMatchedRestriction eq h ‹Nontrivial (descendedChartModule n C ℓ κ)›

end Suzuki.GrossMonodromy
