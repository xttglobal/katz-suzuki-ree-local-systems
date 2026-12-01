/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.SuzukiQuadraticCoherentGenusDimension
import Ladic.SuzukiQuadraticNativeCoherentComparison

/-! The exact Suzuki residue-curve dimension is transported to
right-derived global sections in the O-module category. The scalar
comparison is canonical; no scalar action or rank is transported into the
definition of either cohomology group. -/
noncomputable section
namespace Suzuki
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme Ladic
variable {K : Type} [Field K]
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

instance quadraticNativeStructureDerivedHOne_finite (n : ℕ) :
    Module.Finite K (QuadraticNativeStructureDerivedCohomology (K := K) n 1) :=
  Module.Finite.of_injective
    (quadraticCoherentNativeDerivedLinearEquiv (K := K) n 1).symm.toLinearMap
    (quadraticCoherentNativeDerivedLinearEquiv (K := K) n 1).symm.injective

/-- Exact h-dimensional H¹ of the structural O-module under its
right-derived global sections. -/
theorem quadraticNativeStructureDerivedHOne_finrank_eq (n : ℕ) :
    Module.finrank K (QuadraticNativeStructureDerivedCohomology (K := K) n 1) = h n := by
  rw [← (quadraticCoherentNativeDerivedLinearEquiv (K := K) n 1).finrank_eq]
  exact quadraticCoherentHOne_finrank_eq (K := K) n

end Suzuki
