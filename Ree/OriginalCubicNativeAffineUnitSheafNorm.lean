/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.OriginalCubicNativePrincipalUnitNorm
import Ladic.ActualFiniteFreeAffineUnitSheafNorm

/-! Pushforward-unit sheaf norms on both affine charts of the original
cubic projection. They are constructed from determinant norms on all
original principal section rings, not from an assumed sheaf norm or a
chosen algebraic presentation of Picard classes. -/
noncomputable section
namespace Ree.InfinityChart
open Polynomial AlgebraicGeometry CategoryTheory Ladic
variable {K : Type} [Field K] [CharP K 3]
variable (n : ℕ) (s : K)

def originalCubicAffineUnitSheafNorm :=
  actualFiniteFreeAffineUnitSheafNorm K[X] (QuadraticLocalCurveAlgebra n s)

def originalCubicInfinityUnitSheafNorm :=
  actualFiniteFreeAffineUnitSheafNorm K[X] (CoordinateAlgebra n s)

end Ree.InfinityChart
