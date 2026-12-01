/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GaussChartConstantThickening
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-! The coefficient morphism at every finite level is smooth. Its values
are computed using the original bounded chart and its own coefficient map. -/
noncomputable section
namespace Katz.GaussChartSpecialization
open Ladic Polynomial AlgebraicGeometry CategoryTheory
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 140000
set_option maxHeartbeats 900000

variable {L k : Type} [Field L] [Field k] (v : Valuation L NNReal)
variable (c : k →+* L) (unit : ∀ x : k, x ≠ 0 → v (c x) = 1)
  (D : Type) [CommRing D] [Algebra k[X] D] (π : L) (nz : π ≠ 0) (small : v π < 1) (n : ℕ)

abbrev boundedChartLevel :=
  boundedConstantPullback v c unit D ⧸ (Ideal.span {chartUniformizer v c unit D π small})^n

def chartLevelCoefficient : chartLevelRing v π small n →+* boundedChartLevel v c unit D π small n := by
  let S := chartLevelRing v π small n
  letI : Algebra k S := (reducedChartConstants v c unit π small n).toAlgebra
  letI : Algebra k D := ((algebraMap k[X] D).comp Polynomial.C).toAlgebra
  exact (boundedChart_constant_thickening v c unit D π nz small n).toRingHom.comp (algebraMap S (S ⊗[k] D))

theorem chartLevelCoefficient_mk (s : v.valuationSubring) :
    letI : Algebra k[X] (integralGauss v) := (integralGaussConstants v c unit).toAlgebra
    chartLevelCoefficient v c unit D π nz small n (Ideal.Quotient.mk _ s) =
      Ideal.Quotient.mk _ ((integralGaussCoefficient v s) ⊗ₜ[k[X]] (1 : D)) :=
  boundedChart_constant_thickening_tmul v c unit D π nz small n s 1

private theorem smooth_transported {S R B : Type} [CommRing S] [CommRing R] [CommRing B]
    [Algebra S R] [Algebra.Smooth S R] (e : R ≃+* B) :
    (e.toRingHom.comp (algebraMap S R)).Smooth := by
  letI := (e.toRingHom.comp (algebraMap S R)).toAlgebra
  let a : R ≃ₐ[S] B := AlgEquiv.ofRingEquiv (f := e) fun _ => rfl
  exact (RingHom.smooth_algebraMap (R := S) (S := B)).mpr (Algebra.Smooth.of_equiv a)

theorem boundedChart_smooth_level (smooth : Smooth (Spec.map (CommRingCat.ofHom
    ((algebraMap k[X] D).comp Polynomial.C)))) :
    Smooth (Spec.map (CommRingCat.ofHom (R := chartLevelRing v π small n) (S := boundedChartLevel v c unit D π small n) (chartLevelCoefficient v c unit D π nz small n))) := by
  let S := chartLevelRing v π small n
  letI : Algebra k S := (reducedChartConstants v c unit π small n).toAlgebra
  letI : Algebra k D := ((algebraMap k[X] D).comp Polynomial.C).toAlgebra
  have h : RingHom.Smooth (algebraMap k D) := (HasRingHomProperty.Spec_iff (P := @Smooth)).mp smooth
  letI : Algebra.Smooth k D := RingHom.smooth_algebraMap.mp h
  apply (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
  exact smooth_transported (S := S) (R := S ⊗[k] D) (B := boundedChartLevel v c unit D π small n) (boundedChart_constant_thickening v c unit D π nz small n)

end Katz.GaussChartSpecialization
