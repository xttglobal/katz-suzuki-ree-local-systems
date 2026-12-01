/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.RationalFunctionCoefficientFixedDescent

/-! A rational evaluation at a fixed transcendental coordinate intertwines
the coefficient action with the semilinear function-field action. This
supplies the commutation needed to apply finite coefficient descent. -/
namespace Ladic
open Polynomial
set_option autoImplicit false
variable {K E : Type*} [Field K] [Field E]

theorem rationalCoefficientMap_polynomial (a : K →+* K) (p : K[X]) :
    rationalCoefficientMap a (algebraMap K[X] (RatFunc K) p) =
      algebraMap K[X] (RatFunc K) (p.map a) := by
  simpa only [map_one, div_one, Polynomial.map_one] using
    rationalCoefficientMap_fraction a p 1

theorem rationalEvaluation_semilinear (a : K ≃+* K) (b : E ≃+* E)
    (e : RatFunc K →+* E)
    (hc : ∀ c : K, b (e (algebraMap K[X] (RatFunc K) (C c))) =
      e (algebraMap K[X] (RatFunc K) (C (a c))))
    (hX : b (e (algebraMap K[X] (RatFunc K) X)) =
      e (algebraMap K[X] (RatFunc K) X)) (x : RatFunc K) :
    b (e x) = e (rationalCoefficientMap a.toRingHom x) := by
  have hp : ∀ p : K[X],
      b (e (algebraMap K[X] (RatFunc K) p)) =
        e (algebraMap K[X] (RatFunc K) (p.map a.toRingHom)) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
        simpa only [map_add, Polynomial.map_add] using congrArg₂ (· + ·) hp hq
    | monomial n c =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial]
        simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
          Polynomial.map_X, map_mul, map_pow, hc, hX]
        rfl
  induction x using RatFunc.induction_on with
  | f p q hq =>
      rw [rationalCoefficientMap_fraction]
      simp only [map_div₀, hp]

end Ladic
