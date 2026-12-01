/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.TracePolynomial
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.RingTheory.WittVector.Frobenius

/-! Explicit coordinates on Mathlib's truncated 2-typical Witt ring. The
coordinate addition law is derived from the integral Witt structure
polynomials, rather than postulated as an alternative ring structure.
-/

namespace Suzuki

open MvPolynomial in
theorem wittAdd_two_one :
    WittVector.wittAdd 2 1 =
      X (0, 1) + X (1, 1) - X (0, 0) * X (1, 0) := by
  have hw := wittStructureInt_prop 2 (X 0 + X 1 : MvPolynomial (Fin 2) ℤ) 1
  change bind₁ (WittVector.wittAdd 2) _ = _ at hw
  norm_num [wittPolynomial_eq_sum_C_mul_X_pow, Finset.sum_range_succ] at hw
  simp only [map_ofNat] at hw
  apply mul_left_cancel₀ (show (2 : MvPolynomial (Fin 2 × ℕ) ℤ) ≠ 0 by norm_num)
  linear_combination hw

variable {k : Type*} [CommRing k]

theorem witt_add_coeff_one (x y : WittVector 2 k) :
    (x + y).coeff 1 = x.coeff 1 + y.coeff 1 - x.coeff 0 * y.coeff 0 := by
  simp [WittVector.add_coeff, wittAdd_two_one, WittVector.peval, Function.uncurry]

abbrev W₂ (k : Type*) := TruncatedWittVector 2 2 k

namespace W₂

def pair (a b : k) : W₂ k := TruncatedWittVector.mk 2 ![a, b]

omit [CommRing k] in
@[simp] theorem pair_zero_coeff (a b : k) : (pair a b).coeff 0 = a := rfl
omit [CommRing k] in
@[simp] theorem pair_one_coeff (a b : k) : (pair a b).coeff 1 = b := rfl

omit [CommRing k] in
@[ext] theorem ext {x y : W₂ k} (h₀ : x.coeff 0 = y.coeff 0)
    (h₁ : x.coeff 1 = y.coeff 1) : x = y := by
  apply TruncatedWittVector.ext
  intro i
  fin_cases i
  · exact h₀
  · exact h₁

omit [CommRing k] in
theorem eq_pair (x : W₂ k) : x = pair (x.coeff 0) (x.coeff 1) := by
  ext <;> rfl

theorem add_coeff_zero (x y : W₂ k) :
    (x + y).coeff 0 = x.coeff 0 + y.coeff 0 := by
  change (x.out + y.out).coeff 0 = _
  rw [WittVector.add_coeff_zero]
  rfl

theorem add_coeff_one (x y : W₂ k) :
    (x + y).coeff 1 = x.coeff 1 + y.coeff 1 - x.coeff 0 * y.coeff 0 := by
  change (x.out + y.out).coeff 1 = _
  rw [witt_add_coeff_one]
  rfl

theorem pair_add (a b c d : k) :
    pair a b + pair c d = pair (a + c) (b + d - a * c) := by
  ext
  · exact add_coeff_zero _ _
  · exact add_coeff_one _ _

@[simp] theorem pair_zero : (pair 0 0 : W₂ k) = 0 := by
  ext <;> simp

/-- The natural coefficient map on the truncated Witt additive groups. -/
noncomputable def map {l : Type*} [CommRing l] (f : k →+* l) : W₂ k →+ W₂ l where
  toFun x := pair (f (x.coeff 0)) (f (x.coeff 1))
  map_zero' := by simp
  map_add' x y := by
    ext <;> simp [add_coeff_zero, add_coeff_one]

@[simp] theorem map_pair {l : Type*} [CommRing l] (f : k →+* l) (a b : k) :
    map f (pair a b) = pair (f a) (f b) := rfl

theorem map_truncate {l : Type*} [CommRing l] (f : k →+* l) (x : WittVector 2 k) :
    map f (WittVector.truncate 2 x) = WittVector.truncate 2 (WittVector.map f x) := by
  ext <;> rfl

variable [CharP k 2]

theorem pair_add_charTwo (a b c d : k) :
    pair a b + pair c d = pair (a + c) (b + d + a * c) := by
  rw [pair_add, CharTwo.sub_eq_add]

theorem pair_neg (a b : k) : -pair a b = pair a (b + a ^ 2) := by
  apply neg_eq_iff_add_eq_zero.mpr
  rw [pair_add_charTwo]
  simp [CharTwo.add_self_eq_zero, CharTwo.add_cancel_left, pow_two, pair_zero]

theorem pair_sub (a b c d : k) :
    pair a b - pair c d = pair (a + c) (b + d + c ^ 2 + a * c) := by
  rw [sub_eq_add_neg, pair_neg, pair_add_charTwo]
  congr 1
  ring

/-- Frobenius on the length-two Witt vectors in characteristic two. -/
noncomputable def frobeniusFun (x : W₂ k) : W₂ k :=
  WittVector.truncate 2 (WittVector.frobenius x.out)

theorem frobeniusFun_coeff (x : W₂ k) (i : Fin 2) :
    (frobeniusFun x).coeff i = x.coeff i ^ 2 := by
  rw [frobeniusFun, WittVector.coeff_truncate, WittVector.coeff_frobenius_charP,
    TruncatedWittVector.coeff_out]

theorem frobeniusFun_pair (a b : k) : frobeniusFun (pair a b) = pair (a ^ 2) (b ^ 2) := by
  ext <;> simp [frobeniusFun_coeff]

noncomputable def frobenius : W₂ k →+ W₂ k where
  toFun := frobeniusFun
  map_zero' := by ext <;> simp [frobeniusFun_coeff]
  map_add' x y := by
    ext
    · simp [frobeniusFun_coeff, add_coeff_zero, CharTwo.add_sq]
    · simp [frobeniusFun_coeff, add_coeff_one, CharTwo.sub_eq_add,
        CharTwo.add_sq, mul_pow]

theorem frobenius_truncate (x : WittVector 2 k) :
    frobenius (WittVector.truncate 2 x) = WittVector.truncate 2 (WittVector.frobenius x) := by
  apply TruncatedWittVector.ext
  intro i
  change (frobeniusFun _).coeff i = _
  simp [frobeniusFun_coeff, WittVector.coeff_truncate, WittVector.coeff_frobenius_charP]

@[simp] theorem frobenius_pair (a b : k) : frobenius (pair a b) = pair (a ^ 2) (b ^ 2) :=
  frobeniusFun_pair a b

/-- The additive Artin--Schreier--Witt map `F - 1`. -/
noncomputable def artinSchreier : W₂ k →+ W₂ k := frobenius - AddMonoidHom.id _

theorem artinSchreier_pair (a b : k) :
    artinSchreier (pair a b) = pair (a ^ 2 + a) (b ^ 2 + b + a ^ 2 + a ^ 3) := by
  change frobenius (pair a b) - pair a b = _
  rw [frobenius_pair, pair_sub]
  congr 1
  ring

theorem artinSchreier_pair_zero (r : k) :
    artinSchreier (pair r 0) = pair (r ^ 2 + r) (r ^ 2 + r ^ 3) := by
  simp [artinSchreier_pair]

theorem map_artinSchreier {l : Type*} [CommRing l] [CharP l 2] (f : k →+* l) (x : W₂ k) :
    map f (artinSchreier x) = artinSchreier (map f x) := by
  rw [eq_pair x]
  simp [artinSchreier_pair]

end W₂
end Suzuki
