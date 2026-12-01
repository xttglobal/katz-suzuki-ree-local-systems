/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.CoefficientGlobalCohomologyBoundaryLinear

/-! The established L-linear connecting map has exactly the original
additive connecting function. Its scalar proof need not unfold when
transporting LES exactness to the linear map. -/
noncomputable section
namespace Ladic
open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme
variable (L : Type) [CommRing L] [Module.IsTorsionFree ℤ L]
  [TopologicalSpace L] [IsTopologicalRing L] (X : Scheme.{0})
  (S : ShortComplex (SheafOfModules.{1} (largeCoefficientRing X L)))
  (hS : S.ShortExact)
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local irreducible] largeCoefficientGlobalCohomology
  coefficientGlobalCohomologyExtAddEquiv

theorem coefficientGlobalCohomologyBoundaryLinearMap_apply
    (i : ℕ) (x : (largeCoefficientGlobalCohomology L X i).obj S.X₃) :
    coefficientGlobalCohomologyBoundaryLinearMap L X S hS i x =
      coefficientGlobalCohomologyBoundary L X S hS i x := rfl

end Ladic
