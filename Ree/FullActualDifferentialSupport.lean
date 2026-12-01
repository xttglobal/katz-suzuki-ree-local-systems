/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.FullActualBranchProfile

/-! Finite support of the original full quotient differential length on
every source point, from the finite full quotient fibers. -/
@[expose] public noncomputable section
namespace Ree.RationalEquationField
open AlgebraicGeometry

theorem reeFullQuotient_differential_support_finite (n : ℕ) :
    {x : gluedScheme n | Ladic.schemeStalkDifferentialLength (reeQuotientCurve n) x ≠ 0}.Finite := by
  have hpre := (reeFullDifferentialBranchLocus_finite n).preimage'
    (fun b _ => reeQuotientCurve_finite_fiber n b)
  exact hpre.subset (fun x hx => ⟨x, hx, rfl⟩)

theorem reeFullQuotient_differential_hasFiniteSupport (n : ℕ) :
    Function.HasFiniteSupport (Ladic.schemeStalkDifferentialLength (reeQuotientCurve n)) :=
  reeFullQuotient_differential_support_finite n

end Ree.RationalEquationField
