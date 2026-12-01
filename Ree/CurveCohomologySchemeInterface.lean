/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Ree.ReeCurveGluing

/-! The auxiliary curve as a small geometric input. Its original chart and
gluing construction remain private, not replaced by assumptions. -/

public noncomputable section
namespace Ree.InfinityChart
open AlgebraicGeometry
variable {K : Type} [Field K] [CharP K 3]

def properCubicScheme (n : ℕ) (s : K) (hs : s ≠ 0) : Scheme := gluedCurve n s hs

end Ree.InfinityChart
