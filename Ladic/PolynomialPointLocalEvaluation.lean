/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.PolynomialLocalLength
import Mathlib.RingTheory.Localization.Basic

/-! Evaluation at a polynomial point extends to its local ring: every
denominator outside (X-c) has nonzero evaluation. -/
noncomputable section
namespace Ladic
open Polynomial
set_option autoImplicit false
universe u v
variable {K : Type u} [Field K] (S : Type v) [CommRing S] [Algebra K[X] S]
  (c : K) [IsLocalization (polynomialPointIdeal c).primeCompl S]

private theorem polynomialPointDenominatorUnit
    (d : (polynomialPointIdeal c).primeCompl) : IsUnit (Polynomial.evalRingHom c d.val) := by
  apply isUnit_iff_ne_zero.mpr
  intro hd
  have hmem : d.val ∈ polynomialPointIdeal c := by
    change d.val ∈ Ideal.span {X - C c}
    rw [← Polynomial.ker_evalRingHom, RingHom.mem_ker]
    exact hd
  exact d.property hmem

def polynomialPointLocalEvaluation : S →+* K :=
  IsLocalization.lift (M := (polynomialPointIdeal c).primeCompl) (S := S)
    (g := Polynomial.evalRingHom c) (polynomialPointDenominatorUnit c)

theorem polynomialPointLocalEvaluation_polynomial (p : K[X]) :
    polynomialPointLocalEvaluation S c (algebraMap K[X] S p) = p.eval c :=
  IsLocalization.lift_eq (polynomialPointDenominatorUnit c) p

theorem polynomialPointLocalEvaluation_C (a : K) :
    polynomialPointLocalEvaluation S c (algebraMap K[X] S (C a)) = a := by
  rw [polynomialPointLocalEvaluation_polynomial, Polynomial.eval_C]

theorem polynomialPointLocalEvaluation_X :
    polynomialPointLocalEvaluation S c (algebraMap K[X] S X) = c := by
  rw [polynomialPointLocalEvaluation_polynomial, Polynomial.eval_X]

end Ladic
