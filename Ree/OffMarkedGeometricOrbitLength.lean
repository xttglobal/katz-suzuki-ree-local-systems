/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.GrossTameInertiaDegree

/-! Every off-marked inertia orbit on Borel cosets has length equal to
the full geometric inertia order. -/
@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry

theorem reeOffMarkedGeometric_orbit_length (n : ℕ) {K : Type} [Field K]
    (a : Spec (.of K) ⟶ gluedScheme n)
    (hx : reeQuotientCurve n (a (IsLocalRing.closedPoint K)) ≠
      reeQuotientCurve n (markedPoint n)) (c : ReeBorelCosets n) :
    Nat.card (MulAction.orbit (reeGeometricStabilizer n a) c) =
      Nat.card (reeGeometricStabilizer n a) := by
  have h := Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup
    (reeGeometricStabilizer n a) c)
  rw [Nat.card_prod, reeGeometricStabilizer_coset_stabilizer n a hx,
    Subgroup.card_bot, mul_one] at h
  exact h

theorem reeOffMarkedGeometric_quotient_orbit_length (n : ℕ) {K : Type} [Field K]
    (a : Spec (.of K) ⟶ gluedScheme n)
    (hx : reeQuotientCurve n (a (IsLocalRing.closedPoint K)) ≠
      reeQuotientCurve n (markedPoint n)) (x : ReeInertiaCosetOrbits n a) :
    Nat.card (MulAction.orbitRel.Quotient.orbit x) =
      Nat.card (reeGeometricStabilizer n a) := by
  induction x using Quotient.inductionOn with
  | h c => exact reeOffMarkedGeometric_orbit_length n a hx c

end Ree.RationalEquationField
