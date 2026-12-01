/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.IntermediateRationalCoordinate
public import Ladic.RationalWronskian

/-! The Kähler differential of the Ree intermediate quotient coordinate is
nonzero. Its canonical polynomial numerator has degree at most 2q³.
Identification with the global different divisor is separate. -/

@[expose] public noncomputable section
namespace Ree.RationalEquationField

def reeIntermediateWronskian (n : ℕ) : Polynomial (LaurentTower.Constants n) :=
  Ladic.rationalWronskian (reeIntermediateCoordinate n)

theorem reeIntermediateWronskian_ne_zero (n : ℕ) : reeIntermediateWronskian n ≠ 0 :=
  Ladic.rationalWronskian_ne_zero (reeIntermediateCoordinate n)
    (reeIntermediateCoordinate_nonconstant n)

theorem reeIntermediateWronskian_degree_le (n : ℕ) :
    (reeIntermediateWronskian n).natDegree ≤ 2*q n^3 := by
  have h := Ladic.wronskian_natDegree_le_twice_max_sub_two
    (reeIntermediateCoordinate n).num (reeIntermediateCoordinate n).denom
    (reeIntermediateWronskian_ne_zero n)
  rw [reeIntermediateCoordinate_degree] at h
  simpa [reeIntermediateWronskian, Ladic.rationalWronskian,
    show 2*(q n^3+1)-2 = 2*q n^3 by omega] using h

theorem reeIntermediateCoordinate_differential (n : ℕ) :
    KaehlerDifferential.D (LaurentTower.Constants n) (Base n) (reeIntermediateCoordinate n) =
      (algebraMap (Polynomial (LaurentTower.Constants n)) (Base n) (reeIntermediateWronskian n) /
        (algebraMap (Polynomial (LaurentTower.Constants n)) (Base n)
          (reeIntermediateCoordinate n).denom)^2) •
            KaehlerDifferential.D (LaurentTower.Constants n) (Base n) RatFunc.X :=
  Ladic.rational_D_eq_wronskian (reeIntermediateCoordinate n)

theorem reeIntermediateCoordinate_differential_ne_zero (n : ℕ) :
    KaehlerDifferential.D (LaurentTower.Constants n) (Base n) (reeIntermediateCoordinate n) ≠ 0 := by
  intro he
  apply Ladic.rationalDerivative_ne_zero (reeIntermediateCoordinate n)
    (reeIntermediateCoordinate_nonconstant n)
  change Ladic.rationalDifferentialEquiv (LaurentTower.Constants n)
    (KaehlerDifferential.D (LaurentTower.Constants n) (Base n) (reeIntermediateCoordinate n)) = 0
  rw [he, map_zero]

end Ree.RationalEquationField
