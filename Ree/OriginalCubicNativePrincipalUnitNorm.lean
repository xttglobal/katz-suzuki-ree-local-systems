/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.OriginalCubicNativeChartUnitNorm
import Ladic.ActualFiniteFreeSpecBasicUnitNorm

/-! Determinant norms on every principal open of each original cubic
chart. These are norms of the structural section rings and use the
original structural comaps as coefficient maps. -/
noncomputable section
namespace Ree.InfinityChart
open Polynomial CategoryTheory AlgebraicGeometry Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {K : Type} [Field K] [CharP K 3]
variable (n : ℕ) (s : K) (q : K[X])

def originalCubicAffinePrincipalUnitNorm :=
  actualFiniteFreeSpecBasicUnitNorm K[X] (QuadraticLocalCurveAlgebra n s) q

def originalCubicInfinityPrincipalUnitNorm :=
  actualFiniteFreeSpecBasicUnitNorm K[X] (CoordinateAlgebra n s) q

theorem originalCubicAffinePrincipalUnitNorm_restriction
    (z : (QuadraticLocalCurveAlgebra n s)ˣ) :
    originalCubicAffinePrincipalUnitNorm n s q
        (Units.map (algebraMap (QuadraticLocalCurveAlgebra n s)
          (actualFiniteFreeSpecSourceSections K[X] (QuadraticLocalCurveAlgebra n s) q)) z) =
      Units.map (algebraMap K[X] (actualFiniteFreeSpecBaseSections K[X] q))
        (originalCubicAffineUnitNorm n s z) :=
  actualFiniteFreeSpecBasicUnitNorm_restriction K[X] (QuadraticLocalCurveAlgebra n s) q z

theorem originalCubicInfinityPrincipalUnitNorm_restriction
    (z : (CoordinateAlgebra n s)ˣ) :
    originalCubicInfinityPrincipalUnitNorm n s q
        (Units.map (algebraMap (CoordinateAlgebra n s)
          (actualFiniteFreeSpecSourceSections K[X] (CoordinateAlgebra n s) q)) z) =
      Units.map (algebraMap K[X] (actualFiniteFreeSpecBaseSections K[X] q))
        (originalCubicInfinityUnitNorm n s z) :=
  actualFiniteFreeSpecBasicUnitNorm_restriction K[X] (CoordinateAlgebra n s) q z

end Ree.InfinityChart
