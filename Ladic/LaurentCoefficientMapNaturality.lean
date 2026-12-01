/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.RelativeLaurentGapCoordinates
import Mathlib.Algebra.MonoidAlgebra.MapDomain

/-! Laurent coefficient maps preserve the polynomial embedding and finite
gap coordinates over arbitrary rings. -/
noncomputable section
namespace Ladic
open Polynomial LaurentPolynomial
variable {R S : Type*} [CommRing R] [CommRing S]

def laurentCoefficientMap (φ : R →+* S) : LaurentPolynomial R →+* LaurentPolynomial S :=
  AddMonoidAlgebra.mapRingHom ℤ φ

theorem laurentCoefficientMap_C (φ : R →+* S) (r : R) :
    laurentCoefficientMap φ (LaurentPolynomial.C r) = LaurentPolynomial.C (φ r) :=
  AddMonoidAlgebra.mapRingHom_single φ 0 r

theorem laurentCoefficientMap_T (φ : R →+* S) (i : ℤ) :
    laurentCoefficientMap φ (T i) = T i := by
  change AddMonoidAlgebra.mapRingHom ℤ φ (AddMonoidAlgebra.single i 1) =
    AddMonoidAlgebra.single i 1
  rw [AddMonoidAlgebra.mapRingHom_single, map_one]

theorem laurentCoefficientMap_toLaurent (φ : R →+* S) (p : R[X]) :
    laurentCoefficientMap φ p.toLaurent = (p.map φ).toLaurent := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, Polynomial.map_add, hp, hq]
  | monomial i r =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
    simp only [map_mul, Polynomial.toLaurent_C, Polynomial.toLaurent_X_pow,
      laurentCoefficientMap_C, laurentCoefficientMap_T]

theorem laurentCoefficientMap_gap (φ : R →+* S) (d : ℕ) (p : LaurentPolynomial R) :
    relativeLaurentGapProjection S d (laurentCoefficientMap φ p) =
      fun i => φ (relativeLaurentGapProjection R d p i) := by
  funext i
  exact AddMonoidAlgebra.coeff_mapRingHom φ p (-((i.val + 1 : ℕ) : ℤ))

end Ladic
