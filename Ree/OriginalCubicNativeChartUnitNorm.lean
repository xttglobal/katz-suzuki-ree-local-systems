/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.OriginalProperCubicNormProjection
import Ree.ReeQuadraticCurveAction
import Ree.ReeInfinityDeck
import Mathlib.RingTheory.Norm.Basic

/-! Determinant norms on the two rank-three coordinate algebras of the
same finite flat cubic projection. They are unit homs, cube base units,
and preserve the original cubic actions. Global sheaf restriction
compatibility and Picard norms are later steps. -/
noncomputable section
namespace Ree.InfinityChart
open Polynomial CategoryTheory AlgebraicGeometry Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {K : Type} [Field K] [CharP K 3]
variable (n : ℕ) (s : K)

def originalCubicAffineUnitNorm : (QuadraticLocalCurveAlgebra n s)ˣ →* (K[X])ˣ :=
  Units.map (Algebra.norm K[X])

def originalCubicInfinityUnitNorm : (CoordinateAlgebra n s)ˣ →* (K[X])ˣ :=
  Units.map (Algebra.norm K[X])

theorem originalCubicAffineUnitNorm_determinant (u : (QuadraticLocalCurveAlgebra n s)ˣ) :
    (originalCubicAffineUnitNorm n s u).val =
      LinearMap.det (Algebra.lmul K[X] (QuadraticLocalCurveAlgebra n s) u.val) := rfl

theorem originalCubicInfinityUnitNorm_determinant (u : (CoordinateAlgebra n s)ˣ) :
    (originalCubicInfinityUnitNorm n s u).val =
      LinearMap.det (Algebra.lmul K[X] (CoordinateAlgebra n s) u.val) := rfl

theorem originalCubicAffineUnitNorm_base (u : (K[X])ˣ) :
    originalCubicAffineUnitNorm n s
      (Units.map (algebraMap K[X] (QuadraticLocalCurveAlgebra n s)) u) = u ^ 3 := by
  apply Units.ext
  change Algebra.norm K[X] (algebraMap K[X] (QuadraticLocalCurveAlgebra n s) u.val) = u.val ^ 3
  rw [Algebra.norm_algebraMap, (cubicMap_chart_ranks n s).1]

theorem originalCubicInfinityUnitNorm_base (u : (K[X])ˣ) :
    originalCubicInfinityUnitNorm n s
      (Units.map (algebraMap K[X] (CoordinateAlgebra n s)) u) = u ^ 3 := by
  apply Units.ext
  change Algebra.norm K[X] (algebraMap K[X] (CoordinateAlgebra n s) u.val) = u.val ^ 3
  rw [Algebra.norm_algebraMap, coordinateAlgebra_finrank]

def originalCubicInfinityBaseEquiv (c : ZMod 3) :
    CoordinateAlgebra n s ≃ₐ[K[X]] CoordinateAlgebra n s :=
  { (infinityCubicEquiv n s c).toRingEquiv with
    commutes' := by
      intro q
      change infinityCubicHom n s c (algebraMap K[X] (CoordinateAlgebra n s) q) =
        algebraMap K[X] (CoordinateAlgebra n s) q
      exact AdjoinRoot.liftAlgHom_of _ _ _ _ q }

theorem originalCubicAffineUnitNorm_action (c : Multiplicative (ZMod 3))
    (u : (QuadraticLocalCurveAlgebra n s)ˣ) :
    originalCubicAffineUnitNorm n s
      (Units.map (quadraticLocalCurveCubicAction n s c).toMonoidHom u) =
        originalCubicAffineUnitNorm n s u := by
  apply Units.ext
  change Algebra.norm K[X] (primeASDeckAction 3 (quadraticLocalCubicPhase n s) c u.val) =
    Algebra.norm K[X] u.val
  exact Algebra.norm_eq_of_algEquiv (primeASDeckAction 3 (quadraticLocalCubicPhase n s) c) u.val

theorem originalCubicInfinityUnitNorm_action (c : ZMod 3) (u : (CoordinateAlgebra n s)ˣ) :
    originalCubicInfinityUnitNorm n s
      (Units.map (infinityCubicEquiv n s c).toMonoidHom u) =
        originalCubicInfinityUnitNorm n s u := by
  apply Units.ext
  change Algebra.norm K[X] (originalCubicInfinityBaseEquiv n s c u.val) =
    Algebra.norm K[X] u.val
  exact Algebra.norm_eq_of_algEquiv (originalCubicInfinityBaseEquiv n s c) u.val

end Ree.InfinityChart
