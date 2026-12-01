/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.QuadraticASInfinityCoordinates
import Mathlib.AlgebraicGeometry.Properties

/-! The affine infinity chart with equation `w²+w*z^(h+1)=z+z^(h+1)`. It
is a monic quadratic algebra over `K[z]`.
-/

namespace Suzuki

open Polynomial

variable {K : Type*} [Field K]

noncomputable def quadraticInfinityPolynomial (n : ℕ) : K[X][X] :=
  X ^ 2 + C (X ^ (h n + 1)) * X - C (X + X ^ (h n + 1))

theorem quadraticInfinityPolynomial_monic (n : ℕ) :
    (quadraticInfinityPolynomial (K := K) n).Monic := by
  rw [quadraticInfinityPolynomial, add_sub_assoc, sub_eq_add_neg, ← map_neg]
  exact monic_X_pow_add degree_linear_lt

theorem quadraticInfinityPolynomial_natDegree (n : ℕ) :
    (quadraticInfinityPolynomial (K := K) n).natDegree = 2 := by
  change (X ^ 2 + C (X ^ (h n + 1)) * X - C (X + X ^ (h n + 1)) : K[X][X]).natDegree = 2
  simpa only [C_1, one_mul, map_neg, ← sub_eq_add_neg] using
    (natDegree_quadratic (a := (1 : K[X])) (b := X ^ (h n + 1))
      (c := -(X + X ^ (h n + 1))) one_ne_zero)

abbrev QuadraticInfinityAlgebra (K : Type*) [Field K] (n : ℕ) :=
  AdjoinRoot (quadraticInfinityPolynomial (K := K) n)

instance quadraticInfinityAlgebra_free (n : ℕ) : Module.Free K[X] (QuadraticInfinityAlgebra K n) :=
  (quadraticInfinityPolynomial_monic n).free_adjoinRoot

instance quadraticInfinityAlgebra_finite (n : ℕ) : Module.Finite K[X] (QuadraticInfinityAlgebra K n) :=
  (quadraticInfinityPolynomial_monic n).finite_adjoinRoot

instance quadraticInfinityAlgebra_nontrivial (n : ℕ) : Nontrivial (QuadraticInfinityAlgebra K n) := by
  refine ⟨⟨AdjoinRoot.mk (quadraticInfinityPolynomial n) 1, 0, ?_⟩⟩
  exact AdjoinRoot.mk_ne_zero_of_natDegree_lt (quadraticInfinityPolynomial_monic n) one_ne_zero
    (by rw [natDegree_one, quadraticInfinityPolynomial_natDegree]; decide)

theorem quadraticInfinityAlgebra_base_injective (n : ℕ) :
    Function.Injective (algebraMap K[X] (QuadraticInfinityAlgebra K n)) :=
  FaithfulSMul.algebraMap_injective _ _

theorem quadraticInfinityAlgebra_finrank (n : ℕ) : Module.finrank K[X] (QuadraticInfinityAlgebra K n) = 2 := by
  rw [(AdjoinRoot.powerBasis' (quadraticInfinityPolynomial_monic (K := K) n)).finrank]
  exact quadraticInfinityPolynomial_natDegree n

noncomputable def quadraticInfinityZ (n : ℕ) : QuadraticInfinityAlgebra K n :=
  algebraMap K[X] _ X

noncomputable def quadraticInfinityW (n : ℕ) : QuadraticInfinityAlgebra K n :=
  AdjoinRoot.root _

theorem quadraticInfinity_equation (n : ℕ) :
    quadraticInfinityW (K := K) n ^ 2 + quadraticInfinityW n * quadraticInfinityZ n ^ (h n + 1) =
      quadraticInfinityZ n + quadraticInfinityZ n ^ (h n + 1) := by
  have hh := AdjoinRoot.eval₂_root (quadraticInfinityPolynomial (K := K) n)
  change eval₂ (algebraMap K[X] (QuadraticInfinityAlgebra K n)) (quadraticInfinityW n)
    (X ^ 2 + C (X ^ (h n + 1)) * X - C (X + X ^ (h n + 1))) = 0 at hh
  simp only [eval₂_sub, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C,
    map_add, map_pow] at hh
  exact sub_eq_zero.mp (by simpa only [quadraticInfinityZ, mul_comm] using hh)

noncomputable def quadraticInfinityOrigin (n : ℕ) : QuadraticInfinityAlgebra K n →ₐ[K] K :=
  AdjoinRoot.liftAlgHom (quadraticInfinityPolynomial n) (aeval (0 : K)) 0 (by
    change eval₂ (aeval (0 : K)).toRingHom 0
      (X ^ 2 + C (X ^ (h n + 1)) * X - C (X + X ^ (h n + 1))) = 0
    simp only [eval₂_sub, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C]
    change (0 : K) ^ 2 + aeval (0 : K) (X ^ (h n + 1)) * 0 -
      aeval (0 : K) (X + X ^ (h n + 1)) = 0
    simp)

theorem quadraticInfinityOrigin_Z (n : ℕ) :
    quadraticInfinityOrigin (K := K) n (quadraticInfinityZ n) = 0 := by
  rw [quadraticInfinityOrigin, quadraticInfinityZ, AdjoinRoot.algebraMap_eq,
    AdjoinRoot.liftAlgHom_of, aeval_X]

theorem quadraticInfinityOrigin_W (n : ℕ) :
    quadraticInfinityOrigin (K := K) n (quadraticInfinityW n) = 0 :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

end Suzuki
