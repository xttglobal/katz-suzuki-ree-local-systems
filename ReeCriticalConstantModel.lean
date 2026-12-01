/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeGaussianScalarExtension
import ReeCriticalAmbientSquare
import ReeConstantChartTransitions
import ReePairedScalarExtension

/-! The normalized critical transition in the tensor presentation of the
canonical power-bounded Gaussian model. -/

noncomputable section
namespace Ree.LaurentTower
open Ladic Polynomial Katz.GaussChartSpecialization
open scoped TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 220000

variable {L k : Type} [Field L] [CharP L 3] [Field k] [CharP k 3]
variable (v : Valuation L NNReal) (constants : k →+* L)
local notation "G" => unitGaussCompletion v
local notation "R" => k[X]
local notation "φ" => polynomialUnitGaussEmbedding v
local notation "A" => PrimeASAlgebra 3 (X^2 : k[X])
local notation "B" => PrimeASAlgebra 3 (φ (X^2))

theorem reeGauss_nontrivial : Nontrivial G := by
  refine nontrivial_of_ne (1 : G) 0 ?_
  intro h
  have h1 := unitGaussCoordinateNorm_one v
  rw [h, norm_zero] at h1
  exact zero_ne_one h1

theorem constantGaussPhase :
    letI : Algebra k[X] G := ((φ).comp (Polynomial.mapRingHom constants)).toAlgebra
    algebraMap k[X] G (X^2 : k[X]) = φ (X^2) := by
  change φ ((X^2 : k[X]).map constants) = _
  rw [Polynomial.map_pow, Polynomial.map_X]

def criticalGaussianFactor :
    constantPullback v constants A ≃ₐ[G] B := by
  letI : Algebra k[X] G := ((φ).comp (Polynomial.mapRingHom constants)).toAlgebra
  letI := reeGauss_nontrivial v
  exact gaussianScalarExtension (X^2 : k[X]) (φ (X^2)) (constantGaussPhase v constants)

/-- The normalized pair is the scalar extension of the two Gaussian
residue rings. -/
def reeCriticalConstantModel :
    constantPullback v constants (CriticalResidue k) ≃ₐ[G] B × B := by
  letI : Algebra k[X] G := ((φ).comp (Polynomial.mapRingHom constants)).toAlgebra
  exact (Algebra.TensorProduct.prodRight k[X] G G A A).trans
    ((criticalGaussianFactor v constants).prodCongr (criticalGaussianFactor v constants))

end Ree.LaurentTower
