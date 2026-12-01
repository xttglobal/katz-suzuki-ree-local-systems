/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.SuzukiActualAiryFamily
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.AlgebraTower

/-! An explicit inverse-coordinate finite model of the same original Airy
Witt equations. It rescales the two Witt generators, rather than normalizing
in a separately packaged function field. The chart can be singular at zero;
smoothness, normalization and nearby comparison are not asserted. -/
noncomputable section
namespace Suzuki
open Polynomial
set_option autoImplicit false
variable {K : Type} [Field K] [CharP K 2]

def originalAirySecondWeight (n : ℕ) (a : K) : ℕ :=
  3 * e n + ((actualAiryParameterPhase n a).coeff 1).natDegree

def originalAiryReciprocalAt (N : ℕ) (p : K[X]) : K[X] :=
  p.reverse * X ^ (N - p.natDegree)

theorem originalAiryReciprocalAt_laurent (N : ℕ) (p : K[X])
    (hp : p.natDegree ≤ N) :
    Polynomial.toLaurent (originalAiryReciprocalAt N p) =
      LaurentPolynomial.invert (Polynomial.toLaurent p) * LaurentPolynomial.T N := by
  rw [originalAiryReciprocalAt, map_mul, LaurentPolynomial.toLaurent_reverse,
    Polynomial.toLaurent_X_pow, mul_assoc, ← LaurentPolynomial.T_add]
  congr 2
  exact_mod_cast Nat.add_sub_of_le hp

def originalAiryInverseFirstPolynomial (n : ℕ) : K[X][X] :=
  X ^ 2 + C (X ^ e n) * X - C (X ^ e n)

theorem originalAiryInverseFirstPolynomial_monic (n : ℕ) :
    (originalAiryInverseFirstPolynomial (K := K) n).Monic := by
  rw [originalAiryInverseFirstPolynomial, add_sub_assoc, sub_eq_add_neg, ← map_neg]
  exact monic_X_pow_add degree_linear_lt

theorem originalAiryInverseFirstPolynomial_natDegree (n : ℕ) :
    (originalAiryInverseFirstPolynomial (K := K) n).natDegree = 2 := by
  change (X ^ 2 + C (X ^ e n) * X - C (X ^ e n) : K[X][X]).natDegree = 2
  simpa only [C_1, one_mul, map_neg, ← sub_eq_add_neg] using
    (natDegree_quadratic (a := (1 : K[X])) (b := X ^ e n) (c := -(X ^ e n)) one_ne_zero)

abbrev OriginalAiryInverseFirstAlgebra (K : Type) [Field K] (n : ℕ) :=
  AdjoinRoot (originalAiryInverseFirstPolynomial (K := K) n)

instance originalAiryInverseFirstAlgebra_free (n : ℕ) :
    Module.Free K[X] (OriginalAiryInverseFirstAlgebra K n) :=
  (originalAiryInverseFirstPolynomial_monic n).free_adjoinRoot

instance originalAiryInverseFirstAlgebra_finite (n : ℕ) :
    Module.Finite K[X] (OriginalAiryInverseFirstAlgebra K n) :=
  (originalAiryInverseFirstPolynomial_monic n).finite_adjoinRoot

instance originalAiryInverseFirstAlgebra_nontrivial (n : ℕ) :
    Nontrivial (OriginalAiryInverseFirstAlgebra K n) := by
  refine ⟨⟨AdjoinRoot.mk (originalAiryInverseFirstPolynomial n) 1, 0, ?_⟩⟩
  exact AdjoinRoot.mk_ne_zero_of_natDegree_lt (originalAiryInverseFirstPolynomial_monic n)
    one_ne_zero (by rw [natDegree_one, originalAiryInverseFirstPolynomial_natDegree]; decide)

def originalAiryInverseSecondParameter (n : ℕ) (a : K) : OriginalAiryInverseFirstAlgebra K n :=
  let b := originalAirySecondWeight n a
  let t := algebraMap K[X] (OriginalAiryInverseFirstAlgebra K n) X
  let z := AdjoinRoot.root (originalAiryInverseFirstPolynomial (K := K) n)
  algebraMap K[X] _ (originalAiryReciprocalAt (2 * b) ((actualAiryParameterPhase n a).coeff 1)) -
    t ^ (2 * b - 2 * e n) * z ^ 2 - t ^ (2 * b - 3 * e n) * z ^ 3

def originalAiryInverseSecondPolynomial (n : ℕ) (a : K) :
    (OriginalAiryInverseFirstAlgebra K n)[X] :=
  X ^ 2 + C (algebraMap K[X] _ (X ^ originalAirySecondWeight n a)) * X -
    C (originalAiryInverseSecondParameter n a)

theorem originalAiryInverseSecondPolynomial_monic (n : ℕ) (a : K) :
    (originalAiryInverseSecondPolynomial n a).Monic := by
  rw [originalAiryInverseSecondPolynomial, add_sub_assoc, sub_eq_add_neg, ← map_neg]
  exact monic_X_pow_add degree_linear_lt

theorem originalAiryInverseSecondPolynomial_natDegree (n : ℕ) (a : K) :
    (originalAiryInverseSecondPolynomial n a).natDegree = 2 := by
  change (X ^ 2 + C (algebraMap K[X] _ (X ^ originalAirySecondWeight n a)) * X -
    C (originalAiryInverseSecondParameter n a)).natDegree = 2
  simpa only [C_1, one_mul, map_neg, ← sub_eq_add_neg] using
    (natDegree_quadratic (a := (1 : OriginalAiryInverseFirstAlgebra K n))
      (b := algebraMap K[X] _ (X ^ originalAirySecondWeight n a))
        (c := -originalAiryInverseSecondParameter n a) one_ne_zero)

abbrev OriginalAiryInverseMonicAlgebra (n : ℕ) (a : K) :=
  AdjoinRoot (originalAiryInverseSecondPolynomial n a)

instance originalAiryInverseMonicAlgebra_finite (n : ℕ) (a : K) :
    Module.Finite K[X] (OriginalAiryInverseMonicAlgebra n a) := by
  letI : Module.Finite (OriginalAiryInverseFirstAlgebra K n) (OriginalAiryInverseMonicAlgebra n a) :=
    (originalAiryInverseSecondPolynomial_monic n a).finite_adjoinRoot
  exact Module.Finite.trans (OriginalAiryInverseFirstAlgebra K n) _

def originalAiryInverseMonicBasis (n : ℕ) (a : K) :=
  (AdjoinRoot.powerBasis' (originalAiryInverseFirstPolynomial_monic (K := K) n)).basis.smulTower
    (AdjoinRoot.powerBasis' (originalAiryInverseSecondPolynomial_monic n a)).basis

theorem originalAiryInverseMonicAlgebra_free_rank (n : ℕ) (a : K) :
    Module.Free K[X] (OriginalAiryInverseMonicAlgebra n a) ∧
      Module.finrank K[X] (OriginalAiryInverseMonicAlgebra n a) = 4 := by
  letI : Module.Free K[X] (OriginalAiryInverseMonicAlgebra n a) :=
    Module.Free.of_basis (originalAiryInverseMonicBasis n a)
  letI : Module.Free (OriginalAiryInverseFirstAlgebra K n) (OriginalAiryInverseMonicAlgebra n a) :=
    (originalAiryInverseSecondPolynomial_monic n a).free_adjoinRoot
  letI : Module.Finite (OriginalAiryInverseFirstAlgebra K n) (OriginalAiryInverseMonicAlgebra n a) :=
    (originalAiryInverseSecondPolynomial_monic n a).finite_adjoinRoot
  refine ⟨inferInstance, ?_⟩
  rw [← Module.finrank_mul_finrank K[X] (OriginalAiryInverseFirstAlgebra K n)
    (OriginalAiryInverseMonicAlgebra n a),
    (AdjoinRoot.powerBasis' (originalAiryInverseFirstPolynomial_monic (K := K) n)).finrank,
    (AdjoinRoot.powerBasis' (originalAiryInverseSecondPolynomial_monic n a)).finrank]
  change (originalAiryInverseFirstPolynomial (K := K) n).natDegree *
    (originalAiryInverseSecondPolynomial n a).natDegree = 4
  rw [originalAiryInverseFirstPolynomial_natDegree, originalAiryInverseSecondPolynomial_natDegree]

end Suzuki
