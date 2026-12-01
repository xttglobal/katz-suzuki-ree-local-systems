/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.RationalCoordinateLowerGenerator
public import Ladic.SquarefreeLocalizedUniformizer
public import Mathlib.FieldTheory.Separable

/-! Squarefreeness of the Lang R coordinate and its lower localized
order-one ideal. No assertion about other marked points yet. -/
@[expose] public noncomputable section
namespace Ree.RationalEquationField
open Polynomial
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem coordinateRLangPolynomial_derivative (n : ℕ) :
    derivative (X ^ q n - X : (LaurentTower.Constants n)[X]) = -1 := by
  have hq : (q n : LaurentTower.Constants n) = 0 := by
    rw [q_eq, Nat.cast_mul, Nat.cast_pow]
    simp only [CharP.cast_eq_zero, zero_mul]
  rw [derivative_sub, derivative_X_pow, hq, C_0, zero_mul, derivative_X, zero_sub]

theorem coordinateRLangPolynomial_separable (n : ℕ) :
    (X ^ q n - X : (LaurentTower.Constants n)[X]).Separable := by
  rw [separable_def, coordinateRLangPolynomial_derivative]
  exact ⟨0, -1, by simp⟩

private theorem squarefree_equiv (A B : Type*) [Monoid A] [Monoid B]
    (e : A ≃* B) (x : A) (hx : Squarefree x) : Squarefree (e x) := by
  intro z hz
  have hd : e.symm z * e.symm z ∣ x := by
    obtain ⟨w, hw⟩ := hz
    exact ⟨e.symm w, by simpa using congrArg e.symm hw⟩
  simpa using (hx (e.symm z) hd).map e.toMonoidHom

theorem coordinateRLang_squarefree (n : ℕ) :
    Squarefree (coordinateRGenerator n ^ q n - coordinateRGenerator n) := by
  have h := squarefree_equiv _ _ (coordinateRPolynomialEquiv n).toMulEquiv
    (X ^ q n - X) (coordinateRLangPolynomial_separable n).squarefree
  change Squarefree ((coordinateRPolynomialEquiv n) (X ^ q n - X)) at h
  simpa only [map_sub, map_pow, coordinateRGenerator] using h

local instance coordinateLangPrime_ring (n : ℕ)
    (p : Ideal (coordinateRPolynomialRing n)) [p.IsPrime] :
    CommRing (Localization.AtPrime p) := OreLocalization.instCommRing
local instance coordinateLangPrime_algebra (n : ℕ)
    (p : Ideal (coordinateRPolynomialRing n)) [p.IsPrime] :
    Algebra (coordinateRPolynomialRing n) (Localization.AtPrime p) := OreLocalization.instAlgebra
local instance coordinateLangPrime_smul (n : ℕ)
    (p : Ideal (coordinateRPolynomialRing n)) [p.IsPrime] :
    SMul (coordinateRPolynomialRing n) (Localization.AtPrime p) :=
  (coordinateLangPrime_algebra n p).toSMul

theorem coordinateRLang_localized_span (n : ℕ)
    (p : Ideal (coordinateRPolynomialRing n)) [p.IsPrime]
    (hp : coordinateRGenerator n ^ q n - coordinateRGenerator n ∈ p) :
    Ideal.span {algebraMap (coordinateRPolynomialRing n) (Localization.AtPrime p)
      (coordinateRGenerator n ^ q n - coordinateRGenerator n)} =
        IsLocalRing.maximalIdeal (Localization.AtPrime p) := by
  have hx := coordinateRLang_squarefree n
  exact Ladic.squarefree_localized_span_eq_maximal _ hx
    (fun h => not_squarefree_zero (h ▸ hx)) p hp

end Ree.RationalEquationField
