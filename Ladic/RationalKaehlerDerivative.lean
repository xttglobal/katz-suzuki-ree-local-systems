/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.RingTheory.Kaehler.Polynomial
public import Mathlib.RingTheory.Etale.Kaehler
public import Mathlib.FieldTheory.RatFunc.IntermediateField
public import Mathlib.RingTheory.Polynomial.Wronskian

/-! The Kähler differential of a rational function, expressed in the basis
dX. The basis comes from polynomial differentials and formally étale
localization; the quotient rule is proved for the universal derivation. -/

@[expose] public noncomputable section
namespace Ladic
open Polynomial TensorProduct
open scoped TensorProduct

def polynomialEtaleDifferentialEquiv (K S : Type*) [CommRing K] [CommRing S]
    [Algebra K S] [Algebra K[X] S] [IsScalarTower K K[X] S]
    [Algebra.FormallyEtale K[X] S] : Ω[S⁄K] ≃ₗ[S] S :=
  (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K K[X] S).symm.trans
    ((AlgebraTensorModule.congr (.refl S S) (KaehlerDifferential.polynomialEquiv K)).trans
      (AlgebraTensorModule.rid K[X] S S))

theorem polynomialEtaleDifferentialEquiv_D (K S : Type*) [CommRing K] [CommRing S]
    [Algebra K S] [Algebra K[X] S] [IsScalarTower K K[X] S]
    [Algebra.FormallyEtale K[X] S] (p : K[X]) :
    polynomialEtaleDifferentialEquiv K S (KaehlerDifferential.D K S (algebraMap K[X] S p)) =
      algebraMap K[X] S p.derivative := by
  simp only [polynomialEtaleDifferentialEquiv, LinearEquiv.trans_apply,
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
    AlgebraTensorModule.congr_tmul, LinearEquiv.refl_apply,
    KaehlerDifferential.polynomialEquiv_D, AlgebraTensorModule.rid_tmul,
    Algebra.smul_def, mul_one]

def rationalDifferentialEquiv (K : Type*) [Field K] : Ω[RatFunc K⁄K] ≃ₗ[RatFunc K] RatFunc K :=
  letI := Algebra.FormallyEtale.of_isLocalization (Rₘ := RatFunc K) (nonZeroDivisors K[X])
  polynomialEtaleDifferentialEquiv K (RatFunc K)

theorem rationalDifferentialEquiv_D_polynomial {K : Type*} [Field K] (p : K[X]) :
    rationalDifferentialEquiv K
      (KaehlerDifferential.D K (RatFunc K) (algebraMap K[X] (RatFunc K) p)) =
      algebraMap K[X] (RatFunc K) p.derivative := by
  letI := Algebra.FormallyEtale.of_isLocalization (Rₘ := RatFunc K) (nonZeroDivisors K[X])
  exact polynomialEtaleDifferentialEquiv_D K (RatFunc K) p

theorem rationalDifferentialEquiv_D_X (K : Type*) [Field K] :
    rationalDifferentialEquiv K (KaehlerDifferential.D K (RatFunc K) RatFunc.X) = 1 := by
  simpa only [RatFunc.algebraMap_X, derivative_X, map_one] using
    rationalDifferentialEquiv_D_polynomial (X : K[X])

def rationalDerivative (K : Type*) [Field K] : Derivation K (RatFunc K) (RatFunc K) :=
  (rationalDifferentialEquiv K).toLinearMap.compDer (KaehlerDifferential.D K (RatFunc K))

theorem rationalDerivative_polynomial {K : Type*} [Field K] (p : K[X]) :
    rationalDerivative K (algebraMap K[X] (RatFunc K) p) =
      algebraMap K[X] (RatFunc K) p.derivative :=
  rationalDifferentialEquiv_D_polynomial p

def rationalWronskian {K : Type*} [Field K] (f : RatFunc K) : K[X] :=
  wronskian f.denom f.num

theorem rationalDerivative_eq_wronskian {K : Type*} [Field K] (f : RatFunc K) :
    rationalDerivative K f =
      algebraMap K[X] (RatFunc K) (rationalWronskian f) /
        (algebraMap K[X] (RatFunc K) f.denom)^2 := by
  conv_lhs => rw [← RatFunc.num_div_denom f]
  rw [(rationalDerivative K).leibniz_div,
    rationalDerivative_polynomial, rationalDerivative_polynomial]
  simp only [rationalWronskian, wronskian, map_sub, map_mul, smul_eq_mul, div_eq_mul_inv]
  ring

theorem rational_D_eq_wronskian {K : Type*} [Field K] (f : RatFunc K) :
    KaehlerDifferential.D K (RatFunc K) f =
      (algebraMap K[X] (RatFunc K) (rationalWronskian f) /
        (algebraMap K[X] (RatFunc K) f.denom)^2) •
          KaehlerDifferential.D K (RatFunc K) RatFunc.X := by
  apply (rationalDifferentialEquiv K).injective
  rw [map_smul, rationalDifferentialEquiv_D_X, smul_eq_mul, mul_one]
  exact rationalDerivative_eq_wronskian f

end Ladic
