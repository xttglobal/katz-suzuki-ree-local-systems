/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeFiniteTraceContinuity
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import Mathlib.NumberTheory.Padics.Complex

/-! The abstract algebraic closure used by the image theorem carries a
Hausdorff topological ring structure extending the original coefficient
topology. This uses the spectral norm on algebraic extensions of Q_ℓ. -/
noncomputable section
namespace Ree.RationalEquationField
open scoped Padic
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 75000

theorem coefficientClosureTopology (ℓ : ℕ) [Fact ℓ.Prime] (K : Type) [NormedField K]
    [NormedAlgebra ℚ_[ℓ] K] [FiniteDimensional ℚ_[ℓ] K] :
    ∃ t : TopologicalSpace (AlgebraicClosure K), letI := t
      T2Space (AlgebraicClosure K) ∧ IsTopologicalRing (AlgebraicClosure K) ∧
        Continuous (algebraMap K (AlgebraicClosure K)) := by
  let L := AlgebraicClosure K
  letI : Algebra.IsAlgebraic ℚ_[ℓ] L := Algebra.IsAlgebraic.trans ℚ_[ℓ] K L
  letI := spectralNorm.normedField ℚ_[ℓ] L
  letI := spectralNorm.normedAlgebra' ℚ_[ℓ] K L
  exact ⟨inferInstance, inferInstance, inferInstance, continuous_algebraMap K L⟩

end Ree.RationalEquationField
