/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.SuzukiQuadraticLaurentTransition
import Ladic.SuzukiQuadraticCechLinearComparison
import Ladic.LaurentTwoLatticeFinite

/-! Both Laurent tails in the quadratic curve's Cech quotient are proved
from its affine and infinity chart maps. -/
noncomputable section
namespace Suzuki
open Polynomial LaurentPolynomial Ladic
variable {K : Type} [Field K] (n : ℕ)

theorem quadraticCoherentInfinityToOverlap_Z :
    quadraticCoherentInfinityToOverlap (K := K) n (quadraticInfinityZ (K := K) n) =
      quadraticAffineOverlapUInv (K := K) n := by
  change (quadraticOverlapEquiv (K := K) n).symm (quadraticInfinityOverlapZ (K := K) n) = _
  exact quadraticOverlapEquiv_symm_Z n

theorem quadraticCoherentInfinityToOverlap_W :
    quadraticCoherentInfinityToOverlap (K := K) n (quadraticInfinityW (K := K) n) =
      quadraticAffineOverlapV (K := K) n * quadraticAffineOverlapUInv (K := K) n ^ (h n + 1) := by
  change (quadraticOverlapEquiv (K := K) n).symm (quadraticInfinityOverlapW (K := K) n) = _
  exact quadraticOverlapEquiv_symm_W n

theorem quadraticLaurentPositiveTail (i : Fin 2) (m : ℕ) :
    (T (m : ℤ) : LaurentPolynomial K) • quadraticLaurentBasisTwo (K := K) n i ∈
      quadraticCechSubmodule (K := K) n := by
  have hs : (T (m : ℤ) : LaurentPolynomial K) • quadraticLaurentBasisTwo (K := K) n i =
      quadraticCoherentAffineToOverlap (K := K) n
        (algebraMap K[X] (ASAlgebra (quadraticASPolynomial (K := K) n)) (X ^ m) *
          quadraticAffineBasisTwo (K := K) n i) := by
    rw [quadraticLaurentBasisTwo, Module.Basis.localizationLocalization_apply]
    change quadraticLaurentBaseMap (K := K) n (T (m : ℤ)) * algebraMap _ _ _ = _
    rw [quadraticLaurentBaseMap_T_nat]
    change quadraticAffineOverlapU (K := K) n ^ m *
      algebraMap (ASAlgebra (quadraticASPolynomial (K := K) n)) (QuadraticAffineOverlap K n)
        (quadraticAffineBasisTwo (K := K) n i) =
      algebraMap (ASAlgebra (quadraticASPolynomial (K := K) n)) (QuadraticAffineOverlap K n)
        (algebraMap K[X] (ASAlgebra (quadraticASPolynomial (K := K) n)) (X ^ m) *
          quadraticAffineBasisTwo (K := K) n i)
    simp only [map_mul, map_pow]
    rfl
  rw [hs]
  change quadraticCoherentAffineToOverlap (K := K) n _ ∈ quadraticCechBoundaries (K := K) n
  exact AddSubgroup.mem_sup_left ⟨_, rfl⟩

theorem quadraticLaurentConstantNegativeTail (m : ℕ) :
    (T (-(m : ℤ)) : LaurentPolynomial K) • quadraticLaurentBasisTwo (K := K) n 0 ∈
      quadraticCechSubmodule (K := K) n := by
  have hs : (T (-(m : ℤ)) : LaurentPolynomial K) • quadraticLaurentBasisTwo (K := K) n 0 =
      quadraticCoherentInfinityToOverlap (K := K) n (quadraticInfinityZ (K := K) n ^ m) := by
    rw [quadraticLaurentBasisTwo_zero]
    change quadraticLaurentBaseMap (K := K) n (T (-(m : ℤ))) * 1 = _
    rw [mul_one, quadraticLaurentBaseMap_T_neg, map_pow, quadraticCoherentInfinityToOverlap_Z]
  rw [hs]
  change quadraticCoherentInfinityToOverlap (K := K) n _ ∈ quadraticCechBoundaries (K := K) n
  exact AddSubgroup.mem_sup_right ⟨_, rfl⟩

theorem quadraticLaurentVNegativeTail (m : ℕ) (hm : h n + 1 ≤ m) :
    (T (-(m : ℤ)) : LaurentPolynomial K) • quadraticLaurentBasisTwo (K := K) n 1 ∈
      quadraticCechSubmodule (K := K) n := by
  have hs : (T (-(m : ℤ)) : LaurentPolynomial K) • quadraticLaurentBasisTwo (K := K) n 1 =
      quadraticCoherentInfinityToOverlap (K := K) n
        (quadraticInfinityW (K := K) n * quadraticInfinityZ (K := K) n ^ (m - (h n + 1))) := by
    rw [quadraticLaurentBasisTwo_one]
    change quadraticLaurentBaseMap (K := K) n (T (-(m : ℤ))) * quadraticAffineOverlapV (K := K) n = _
    rw [quadraticLaurentBaseMap_T_neg, map_mul, map_pow,
      quadraticCoherentInfinityToOverlap_Z, quadraticCoherentInfinityToOverlap_W]
    rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hm, mul_comm]
  rw [hs]
  change quadraticCoherentInfinityToOverlap (K := K) n _ ∈ quadraticCechBoundaries (K := K) n
  exact AddSubgroup.mem_sup_right ⟨_, rfl⟩

instance quadraticCechQuotient_finite : Module.Finite K (QuadraticCechQuotient (K := K) n) := by
  apply laurentQuotient_finite_of_two_tails (quadraticCechSubmodule (K := K) n)
    (quadraticLaurentBasisTwo (K := K) n) (h n + 1)
  · exact (quadraticLaurentBasisTwo (K := K) n).span_eq
  · exact quadraticLaurentPositiveTail (K := K) n
  · intro i m hm
    fin_cases i
    · exact quadraticLaurentConstantNegativeTail (K := K) n m
    · exact quadraticLaurentVNegativeTail (K := K) n m hm

instance quadraticCoherentHOne_finite : Module.Finite K (QuadraticCoherentHOne (K := K) n) :=
  Module.Finite.of_surjective (quadraticCechHOneLinearEquiv (K := K) n).toLinearMap
    (quadraticCechHOneLinearEquiv (K := K) n).surjective

end Suzuki
