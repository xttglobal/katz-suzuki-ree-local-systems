/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.NormedCharacteristicThreeASGauge
import Ladic.PrimeASBaseChange
import Ladic.PrimeASCoverCore
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.Algebra.CharP.Basic

/-! The integral ring of a nonarchimedean normed disc and its
strict-norm reduction ideal. A convergent small AS gauge is integral and
reduces to zero. Its finite étale cover reduces to the Gaussian cover
over the reduction ring, without a nearby-cycle assertion. -/
noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
set_option autoImplicit false
variable {R : Type} [NormedCommRing R] [CompleteSpace R] [Nontrivial R] [CharP R 3]
  (hna : IsNonarchimedean (norm : R → ℝ)) (h1 : ‖(1 : R)‖ = 1)
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

def normIntegralRing : Subring R where
  carrier := {x | ‖x‖ ≤ 1}
  zero_mem' := by simp
  one_mem' := h1.le
  add_mem' {x y} hx hy := (hna x y).trans (max_le hx hy)
  neg_mem' {x} hx := by
    change ‖x‖ ≤ 1 at hx
    change ‖-x‖ ≤ 1
    simpa only [norm_neg] using hx
  mul_mem' {x y} hx hy := by
    change ‖x‖ ≤ 1 at hx
    change ‖y‖ ≤ 1 at hy
    change ‖x * y‖ ≤ 1
    apply (norm_mul_le x y).trans
    nlinarith [norm_nonneg x, norm_nonneg y]

def normReductionIdeal : Ideal (normIntegralRing hna h1) where
  carrier := {x | ‖(x : R)‖ < 1}
  zero_mem' := by simp
  add_mem' {x y} hx hy := (hna (x : R) (y : R)).trans_lt (max_lt hx hy)
  smul_mem' r x hx := by
    change ‖(x : R)‖ < 1 at hx
    change ‖(r : R) * (x : R)‖ < 1
    exact (norm_mul_le _ _).trans_lt
      ((mul_le_mul_of_nonneg_right r.property (norm_nonneg (x : R))).trans_lt
        (by simpa only [one_mul] using hx))

theorem normReductionIdeal_ne_top : normReductionIdeal hna h1 ≠ ⊤ := by
  intro ht
  have h : (1 : normIntegralRing hna h1) ∈ normReductionIdeal hna h1 := by
    rw [ht]; simp
  change ‖(1 : R)‖ < 1 at h
  rw [h1] at h
  exact lt_irrefl 1 h

instance normIntegralRing_charP : CharP (normIntegralRing hna h1) 3 :=
  (normIntegralRing hna h1).subtype.charP Subtype.val_injective 3

abbrev normReductionRing := (normIntegralRing hna h1) ⧸ normReductionIdeal hna h1

instance normReductionRing_nontrivial : Nontrivial (normReductionRing hna h1) :=
  Ideal.Quotient.nontrivial_iff.mpr (normReductionIdeal_ne_top hna h1)

instance normReductionRing_charP : CharP (normReductionRing hna h1) 3 := by
  apply (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 3)).mpr
  exact (map_natCast (Ideal.Quotient.mk (normReductionIdeal hna h1)) 3).symm.trans
    (by rw [CharP.cast_eq_zero, map_zero])

def normIntegralCoordinate (z : R) (hz : ‖z‖ ≤ 1) : normIntegralRing hna h1 := ⟨z, hz⟩

def normIntegralSmallError (H : R) (hH : ‖H‖ < 1) : normIntegralRing hna h1 := ⟨H, hH.le⟩

def normIntegralGaussianPhase (z H : R) (hz : ‖z‖ ≤ 1) (hH : ‖H‖ < 1) :
    normIntegralRing hna h1 :=
  normIntegralCoordinate hna h1 z hz ^ 2 + normIntegralSmallError hna h1 H hH

def normIntegralGaussianGauge (H : R) (hH : ‖H‖ < 1) : normIntegralRing hna h1 :=
  ⟨smallFrobeniusASGauge H, (smallFrobeniusASGauge_norm H hH hna).trans hH.le⟩

theorem normIntegralGaussianGauge_equation (z H : R) (hz : ‖z‖ ≤ 1) (hH : ‖H‖ < 1) :
    normIntegralGaussianGauge hna h1 H hH ^ 3 - normIntegralGaussianGauge hna h1 H hH =
      normIntegralGaussianPhase hna h1 z H hz hH - normIntegralCoordinate hna h1 z hz ^ 2 := by
  apply Subtype.ext
  change smallFrobeniusASGauge H ^ 3 - smallFrobeniusASGauge H = z ^ 2 + H - z ^ 2
  rw [smallFrobeniusASGauge_equation H hH]
  ring

def normIntegralGaussianCoverEquiv (z H : R) (hz : ‖z‖ ≤ 1) (hH : ‖H‖ < 1) :
    PrimeASAlgebra 3 (normIntegralGaussianPhase hna h1 z H hz hH) ≃ₐ[normIntegralRing hna h1]
      PrimeASAlgebra 3 (normIntegralCoordinate hna h1 z hz ^ 2) :=
  primeASPhaseShiftEquiv 3 _ _ (normIntegralGaussianGauge hna h1 H hH)
    (normIntegralGaussianGauge_equation hna h1 z H hz hH)

theorem normIntegralGaussianGauge_reduction (H : R) (hH : ‖H‖ < 1) :
    Ideal.Quotient.mk (normReductionIdeal hna h1) (normIntegralGaussianGauge hna h1 H hH) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr
    ((smallFrobeniusASGauge_norm H hH hna).trans_lt hH)

theorem normIntegralGaussianPhase_reduction (z H : R) (hz : ‖z‖ ≤ 1) (hH : ‖H‖ < 1) :
    Ideal.Quotient.mk (normReductionIdeal hna h1) (normIntegralGaussianPhase hna h1 z H hz hH) =
      Ideal.Quotient.mk (normReductionIdeal hna h1) (normIntegralCoordinate hna h1 z hz) ^ 2 := by
  have hH0 : Ideal.Quotient.mk (normReductionIdeal hna h1) (normIntegralSmallError hna h1 H hH) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr hH
  rw [normIntegralGaussianPhase, map_add, map_pow, hH0, add_zero]

theorem normIntegralGaussianCover_finiteEtale (z H : R) (hz : ‖z‖ ≤ 1) (hH : ‖H‖ < 1) :
    IsFinite (primeASCoverMap 3 (normIntegralGaussianPhase hna h1 z H hz hH)) ∧
      AlgebraicGeometry.Etale (primeASCoverMap 3 (normIntegralGaussianPhase hna h1 z H hz hH)) ∧
      Surjective (primeASCoverMap 3 (normIntegralGaussianPhase hna h1 z H hz hH)) :=
  ⟨primeASCover_finite 3 _, primeASCover_etale 3 _, primeASCover_surjective 3 _⟩

def normIntegralGaussianSpecialEquiv (z H : R) (hz : ‖z‖ ≤ 1) (hH : ‖H‖ < 1) :
    normReductionRing hna h1 ⊗[normIntegralRing hna h1]
      PrimeASAlgebra 3 (normIntegralGaussianPhase hna h1 z H hz hH) ≃ₐ[normReductionRing hna h1]
      PrimeASAlgebra 3 (Ideal.Quotient.mk (normReductionIdeal hna h1)
        (normIntegralCoordinate hna h1 z hz) ^ 2) := by
  have h : algebraMap (normIntegralRing hna h1) (normReductionRing hna h1)
      (normIntegralGaussianPhase hna h1 z H hz hH) =
        Ideal.Quotient.mk (normReductionIdeal hna h1) (normIntegralCoordinate hna h1 z hz) ^ 2 :=
    normIntegralGaussianPhase_reduction hna h1 z H hz hH
  have e := primeASBaseChangeEquiv 3 (B := normReductionRing hna h1)
    (normIntegralGaussianPhase hna h1 z H hz hH)
  rw [h] at e
  exact e

end Ladic
