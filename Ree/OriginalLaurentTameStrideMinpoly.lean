/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.LaurentStrideRootEquiv
import Ree.LaurentTameDegree

noncomputable section
namespace Ree.LaurentTower
open Polynomial
set_option autoImplicit false

theorem parameter_single (n : ℕ) :
    parameter n = HahnSeries.single (1 : ℤ) (1 : Constants n) :=
  HahnSeries.ofPowerSeries_X

theorem tamePolynomial_stride (n : ℕ) :
    tamePolynomial n = Ladic.laurentStridePolynomial (K := Constants n) (q n - 1) := by
  rw [tamePolynomial, Ladic.laurentStridePolynomial, parameter_single]

theorem inverse_pole_stride_minpoly (n : ℕ) :
    minpoly (Base n) (pole n)⁻¹ =
      Ladic.laurentStridePolynomial (K := Constants n) (q n - 1) :=
  (inverse_pole_minpoly n).trans (tamePolynomial_stride n)

end Ree.LaurentTower
