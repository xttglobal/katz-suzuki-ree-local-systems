/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.OriginalSuzukiAiryInverseMonicModel
import Suzuki.WittAlgebraBaseChange

/-! Rescaled generators give a morphism from the inverse monic chart to the
original Witt cover over the Laurent overlap. Its overlap equivalence and
the global proper cover remain subsequent requirements. -/
noncomputable section
namespace Suzuki
open Polynomial
set_option autoImplicit false
variable {K : Type} [Field K] [CharP K 2]

abbrev OriginalAiryLaurentPhase (n : ℕ) (a : K) :=
  W₂.map (Polynomial.toLaurent : K[X] →+* LaurentPolynomial K) (actualAiryParameterPhase n a)

abbrev OriginalAiryLaurentAlgebra (n : ℕ) (a : K) :=
  WittAlgebra (OriginalAiryLaurentPhase n a)

def originalAiryLaurentMonomial (n : ℕ) (a : K) (j : ℤ) : OriginalAiryLaurentAlgebra n a :=
  algebraMap (LaurentPolynomial K) _ (LaurentPolynomial.T j)

private theorem monomial_add (n : ℕ) (a : K) (i j : ℤ) :
    originalAiryLaurentMonomial n a (i + j) =
      originalAiryLaurentMonomial n a i * originalAiryLaurentMonomial n a j := by
  rw [originalAiryLaurentMonomial, LaurentPolynomial.T_add, map_mul]
  rfl

private theorem monomial_pow (n : ℕ) (a : K) (i : ℤ) (j : ℕ) :
    originalAiryLaurentMonomial n a i ^ j = originalAiryLaurentMonomial n a (j * i) := by
  rw [originalAiryLaurentMonomial, ← map_pow, LaurentPolynomial.T_pow]
  rfl

def originalAiryInverseOverlapCoefficient (n : ℕ) (a : K) :
    K[X] →+* OriginalAiryLaurentAlgebra n a :=
  (algebraMap (LaurentPolynomial K) _).comp
    (LaurentPolynomial.invert.toRingHom.comp Polynomial.toLaurent)

private theorem inverseCoefficient_X_pow (n : ℕ) (a : K) (j : ℕ) :
    originalAiryInverseOverlapCoefficient n a (X ^ j) =
      originalAiryLaurentMonomial n a (-(j : ℤ)) := by
  change algebraMap (LaurentPolynomial K) _
    (LaurentPolynomial.invert (Polynomial.toLaurent (X ^ j : K[X]))) = _
  rw [Polynomial.toLaurent_X_pow, LaurentPolynomial.invert_T]
  rfl

private theorem inverseCoefficient_X_power (n : ℕ) (a : K) (j : ℕ) :
    originalAiryInverseOverlapCoefficient n a X ^ j =
      originalAiryLaurentMonomial n a (-(j : ℤ)) := by
  rw [← map_pow, inverseCoefficient_X_pow]

private theorem inverseCoefficient_reciprocal (n : ℕ) (a : K) (N : ℕ) (p : K[X])
    (hp : p.natDegree ≤ N) :
    originalAiryInverseOverlapCoefficient n a (originalAiryReciprocalAt N p) =
      originalAiryLaurentMonomial n a (-(N : ℤ)) *
        algebraMap (LaurentPolynomial K) _ (Polynomial.toLaurent p) := by
  change algebraMap (LaurentPolynomial K) _
    (LaurentPolynomial.invert (Polynomial.toLaurent (originalAiryReciprocalAt N p))) = _
  rw [originalAiryReciprocalAt_laurent N p hp, map_mul,
    LaurentPolynomial.involutive_invert, LaurentPolynomial.invert_T, map_mul]
  exact mul_comm _ _

def originalAiryRescaledZero (n : ℕ) (a : K) : OriginalAiryLaurentAlgebra n a :=
  originalAiryLaurentMonomial n a (-(e n : ℤ)) * wittGeneratorZero (OriginalAiryLaurentPhase n a)

def originalAiryRescaledOne (n : ℕ) (a : K) : OriginalAiryLaurentAlgebra n a :=
  originalAiryLaurentMonomial n a (-(originalAirySecondWeight n a : ℤ)) *
    wittGeneratorOne (OriginalAiryLaurentPhase n a)

theorem originalAiryRescaledZero_equation (n : ℕ) (a : K) :
    originalAiryRescaledZero n a ^ 2 +
      originalAiryInverseOverlapCoefficient n a (X ^ e n) * originalAiryRescaledZero n a =
        originalAiryInverseOverlapCoefficient n a (X ^ e n) := by
  have hf : (OriginalAiryLaurentPhase n a).coeff 0 = LaurentPolynomial.T (e n) := by
    simp [OriginalAiryLaurentPhase, actualAiryParameterPhase, Q, W₂.map,
      W₂.add_coeff_zero, Polynomial.toLaurent_X_pow]
  have hfmap := congrArg (algebraMap (LaurentPolynomial K) (OriginalAiryLaurentAlgebra n a)) hf
  simp only [inverseCoefficient_X_pow]
  calc
    _ = originalAiryLaurentMonomial n a (-(e n : ℤ)) ^ 2 *
      (wittGeneratorZero (OriginalAiryLaurentPhase n a) ^ 2 +
        wittGeneratorZero (OriginalAiryLaurentPhase n a)) := by
          dsimp only [originalAiryRescaledZero]; ring
    _ = originalAiryLaurentMonomial n a (2 * -(e n : ℤ)) *
      originalAiryLaurentMonomial n a (e n) := by
        rw [wittGeneratorZero_equation, hfmap, monomial_pow]
        rfl
    _ = _ := by
      rw [← monomial_add]
      congr 1
      omega

def originalAiryInverseFirstForward (n : ℕ) (a : K) :
    OriginalAiryInverseFirstAlgebra K n →+* OriginalAiryLaurentAlgebra n a :=
  AdjoinRoot.lift (f := originalAiryInverseFirstPolynomial n)
    (originalAiryInverseOverlapCoefficient n a) (originalAiryRescaledZero n a) (by
      simp only [originalAiryInverseFirstPolynomial, eval₂_sub, eval₂_add,
        eval₂_pow, eval₂_X, eval₂_mul, eval₂_C]
      exact sub_eq_zero.mpr (originalAiryRescaledZero_equation n a))

private theorem inverseFirstForward_base (n : ℕ) (a : K) (p : K[X]) :
    originalAiryInverseFirstForward n a
      (algebraMap K[X] (OriginalAiryInverseFirstAlgebra K n) p) =
        originalAiryInverseOverlapCoefficient n a p := by
  exact AdjoinRoot.lift_of _

private theorem inverseFirstForward_root (n : ℕ) (a : K) :
    originalAiryInverseFirstForward n a (AdjoinRoot.root (originalAiryInverseFirstPolynomial n)) =
      originalAiryRescaledZero n a := by
  exact AdjoinRoot.lift_root _

private theorem rescaled_power (n : ℕ) (a : K) (N j : ℕ) (hj : j * e n ≤ N) :
    originalAiryLaurentMonomial n a (-((N - j * e n : ℕ) : ℤ)) *
      originalAiryRescaledZero n a ^ j =
        originalAiryLaurentMonomial n a (-(N : ℤ)) *
          wittGeneratorZero (OriginalAiryLaurentPhase n a) ^ j := by
  rw [originalAiryRescaledZero, mul_pow, ← mul_assoc, monomial_pow, ← monomial_add]
  congr 2
  rw [Nat.cast_sub hj, Nat.cast_mul, mul_neg]
  ring

theorem originalAiryRescaledOne_equation (n : ℕ) (a : K) :
    originalAiryRescaledOne n a ^ 2 +
      originalAiryInverseOverlapCoefficient n a (X ^ originalAirySecondWeight n a) *
        originalAiryRescaledOne n a =
          originalAiryInverseFirstForward n a (originalAiryInverseSecondParameter n a) := by
  let b := originalAirySecondWeight n a
  let p := (actualAiryParameterPhase n a).coeff 1
  have hp : p.natDegree ≤ 2 * b := by dsimp [p, b, originalAirySecondWeight]; omega
  have h₂ : 2 * e n ≤ 2 * b := by dsimp [b, originalAirySecondWeight]; omega
  have h₃ : 3 * e n ≤ 2 * b := by dsimp [b, originalAirySecondWeight]; omega
  have hfirst : originalAiryInverseFirstForward n a (originalAiryInverseSecondParameter n a) =
      originalAiryLaurentMonomial n a (-((2 * b : ℕ) : ℤ)) *
        algebraMap (LaurentPolynomial K) _ (Polynomial.toLaurent p) -
      originalAiryLaurentMonomial n a (-((2 * b : ℕ) : ℤ)) *
        wittGeneratorZero (OriginalAiryLaurentPhase n a) ^ 2 -
      originalAiryLaurentMonomial n a (-((2 * b : ℕ) : ℤ)) *
        wittGeneratorZero (OriginalAiryLaurentPhase n a) ^ 3 := by
    simp only [originalAiryInverseSecondParameter, map_sub, map_mul, map_pow,
      inverseFirstForward_base, inverseFirstForward_root]
    rw [inverseCoefficient_reciprocal n a (2 * b) p hp,
      inverseCoefficient_X_power, inverseCoefficient_X_power,
      rescaled_power n a (2 * b) 2 h₂, rescaled_power n a (2 * b) 3 h₃]
  rw [hfirst, inverseCoefficient_X_pow]
  have hw := wittGeneratorOne_equation (OriginalAiryLaurentPhase n a)
  change wittGeneratorOne (OriginalAiryLaurentPhase n a) ^ 2 +
    wittGeneratorOne (OriginalAiryLaurentPhase n a) +
    wittGeneratorZero (OriginalAiryLaurentPhase n a) ^ 2 +
    wittGeneratorZero (OriginalAiryLaurentPhase n a) ^ 3 =
      algebraMap (LaurentPolynomial K) _ (Polynomial.toLaurent p) at hw
  have hmul := congrArg (fun x => originalAiryLaurentMonomial n a (-((2 * b : ℕ) : ℤ)) * x) hw
  have hmono : originalAiryLaurentMonomial n a (-(b : ℤ)) ^ 2 =
      originalAiryLaurentMonomial n a (-((2 * b : ℕ) : ℤ)) := by
    rw [monomial_pow]
    congr 1
    omega
  calc
    _ = originalAiryLaurentMonomial n a (-(b : ℤ)) ^ 2 *
      (wittGeneratorOne (OriginalAiryLaurentPhase n a) ^ 2 +
        wittGeneratorOne (OriginalAiryLaurentPhase n a)) := by
          dsimp only [originalAiryRescaledOne]
          ring
    _ = originalAiryLaurentMonomial n a (-((2 * b : ℕ) : ℤ)) *
      (wittGeneratorOne (OriginalAiryLaurentPhase n a) ^ 2 +
        wittGeneratorOne (OriginalAiryLaurentPhase n a)) :=
      congrArg (fun q => q * (wittGeneratorOne (OriginalAiryLaurentPhase n a) ^ 2 +
        wittGeneratorOne (OriginalAiryLaurentPhase n a))) hmono
    _ = _ := by linear_combination hmul

def originalAiryInverseChartForward (n : ℕ) (a : K) :
    OriginalAiryInverseMonicAlgebra n a →+* OriginalAiryLaurentAlgebra n a :=
  AdjoinRoot.lift (f := originalAiryInverseSecondPolynomial n a)
    (originalAiryInverseFirstForward n a) (originalAiryRescaledOne n a) (by
      simp only [originalAiryInverseSecondPolynomial, eval₂_sub, eval₂_add,
        eval₂_pow, eval₂_X, eval₂_mul, eval₂_C, inverseFirstForward_base]
      exact sub_eq_zero.mpr (originalAiryRescaledOne_equation n a))

end Suzuki
