/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.NormedCharacteristicThreeASGauge
import Ladic.CubicASScalarRingHom

/-! A complete cubic AS chart object over a polynomial embedding. The source
scalar equation and the convergent small-error equation produce the
retained-scalar Gaussian cover before any field specialization. -/
noncomputable section
namespace Ladic
open Polynomial
set_option autoImplicit false
variable {K R : Type} [Field K] [CommRing R] [CharP R 3]
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

structure CompletedCubicGaussianASChart (embedding : K[X] →+* R) where
  phase : K[X]
  center : K
  scale : K
  scalar : K
  scalarRoot : K
  smallGauge : R
  scalar_equation : scalarRoot ^ 3 - scalarRoot = phase.eval center - scalar
  small_equation : smallGauge ^ 3 - smallGauge =
    embedding (phase.comp (C center + C scale * X) - C (phase.eval center) - X ^ 2)

namespace CompletedCubicGaussianASChart
variable {embedding : K[X] →+* R} (M : CompletedCubicGaussianASChart embedding)

def fullPhase : R := embedding (M.phase.comp (C M.center + C M.scale * X))
def reducedPhase : R := embedding (X ^ 2 + C M.scalar)
def fullGauge : R := M.smallGauge + embedding (C M.scalarRoot)

theorem equation : M.fullGauge ^ 3 - M.fullGauge = M.fullPhase - M.reducedPhase := by
  let kappa : K →+* R := embedding.comp Polynomial.C
  have hs := ringHom_cubicASRoot_equation kappa M.scalarRoot (M.phase.eval M.center) M.scalar
    M.scalar_equation
  have he := M.small_equation
  simp only [map_sub] at he
  change M.smallGauge ^ 3 - M.smallGauge =
    embedding (M.phase.comp (C M.center + C M.scale * X)) - kappa (M.phase.eval M.center) -
      embedding (X ^ 2) at he
  change (M.smallGauge + kappa M.scalarRoot) ^ 3 - (M.smallGauge + kappa M.scalarRoot) =
    embedding (M.phase.comp (C M.center + C M.scale * X)) - embedding (X ^ 2 + C M.scalar)
  rw [add_pow_char, embedding.map_add]
  change M.smallGauge ^ 3 + kappa M.scalarRoot ^ 3 - (M.smallGauge + kappa M.scalarRoot) =
    embedding (M.phase.comp (C M.center + C M.scale * X)) - (embedding (X ^ 2) + kappa M.scalar)
  linear_combination he + hs

variable [Nontrivial R]

def coverEquiv : PrimeASAlgebra 3 M.fullPhase ≃ₐ[R] PrimeASAlgebra 3 M.reducedPhase :=
  primeASPhaseShiftEquiv 3 M.fullPhase M.reducedPhase M.fullGauge M.equation

theorem coverEquiv_deck (d : ZMod 3) :
    M.coverEquiv.toAlgHom.comp (primeASDeck 3 M.fullPhase d) =
      (primeASDeck 3 M.reducedPhase d).comp M.coverEquiv.toAlgHom :=
  primeASPhaseShiftForward_deck 3 M.fullPhase M.reducedPhase M.fullGauge M.equation d

end CompletedCubicGaussianASChart
end Ladic
