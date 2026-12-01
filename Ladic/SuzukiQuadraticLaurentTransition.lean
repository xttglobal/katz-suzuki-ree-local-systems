/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.SuzukiQuadraticLaurentBasis
import Ladic.SuzukiQuadraticCechCoordinates

/-! The infinity basis maps to the affine Laurent basis with the
coefficient u^(-(h+1)). This transition is the input for the precise
coherent genus calculation. -/
noncomputable section
namespace Suzuki
open Polynomial LaurentPolynomial
variable {K : Type} [Field K] (n : ℕ)
attribute [local instance] quadraticASGenericField

def quadraticInfinityBasisTwo :
    Module.Basis (Fin 2) K[X] (QuadraticInfinityAlgebra K n) :=
  (AdjoinRoot.powerBasis' (quadraticInfinityPolynomial_monic (K := K) n)).basis.reindex
    (finCongr (quadraticInfinityPolynomial_natDegree (K := K) n))

theorem quadraticInfinityBasisTwo_zero :
    quadraticInfinityBasisTwo (K := K) n 0 = 1 := by
  rw [quadraticInfinityBasisTwo, Module.Basis.reindex_apply, PowerBasis.basis_eq_pow]
  change AdjoinRoot.root (quadraticInfinityPolynomial (K := K) n) ^ 0 = 1
  exact pow_zero _

theorem quadraticInfinityBasisTwo_one :
    quadraticInfinityBasisTwo (K := K) n 1 = quadraticInfinityW (K := K) n := by
  rw [quadraticInfinityBasisTwo, Module.Basis.reindex_apply, PowerBasis.basis_eq_pow]
  change AdjoinRoot.root (quadraticInfinityPolynomial (K := K) n) ^ 1 = _
  exact pow_one _

theorem quadraticLaurentBaseMap_T_nat (m : ℕ) :
    quadraticLaurentBaseMap (K := K) n (T (m : ℤ)) = quadraticAffineOverlapU (K := K) n ^ m := by
  rw [← LaurentPolynomial.algebraMap_X_pow]
  change IsLocalization.lift (quadraticLaurentBaseUnits (K := K) n)
    (algebraMap K[X] (LaurentPolynomial K) (X ^ m)) = _
  rw [IsLocalization.lift_eq, map_pow]
  rfl

theorem quadraticLaurentBaseMap_T_neg (m : ℕ) :
    quadraticLaurentBaseMap (K := K) n (T (-(m : ℤ))) = quadraticAffineOverlapUInv (K := K) n ^ m := by
  apply quadraticAffineOverlapEmbedding_injective (K := K) n
  have hleft : quadraticAffineOverlapEmbedding (K := K) n
      (quadraticLaurentBaseMap (K := K) n (T (-(m : ℤ)))) * quadraticASGenericU (K := K) n ^ m = 1 := by
    have h := congrArg (fun x => quadraticAffineOverlapEmbedding (K := K) n
      (quadraticLaurentBaseMap (K := K) n x)) (@T_add K (inferInstance : Semiring K) (-(m : ℤ)) (m : ℤ))
    rw [neg_add_cancel, T_zero, map_one, map_one, map_mul, map_mul,
      quadraticLaurentBaseMap_T_nat, map_pow, quadraticAffineOverlapEmbedding_U] at h
    exact h.symm
  rw [map_pow, quadraticAffineOverlapEmbedding_UInv, quadraticASInfinityZ]
  exact (eq_inv_of_mul_eq_one_left hleft).trans (inv_pow _ _).symm

theorem quadraticInfinityBasisTwo_image_zero :
    quadraticCoherentInfinityToOverlap (K := K) n (quadraticInfinityBasisTwo (K := K) n 0) =
      quadraticLaurentBasisTwo (K := K) n 0 := by
  rw [quadraticInfinityBasisTwo_zero, map_one, quadraticLaurentBasisTwo_zero]

theorem quadraticInfinityBasisTwo_image_one :
    quadraticCoherentInfinityToOverlap (K := K) n (quadraticInfinityBasisTwo (K := K) n 1) =
      (T (-((h n + 1 : ℕ) : ℤ)) : LaurentPolynomial K) • quadraticLaurentBasisTwo (K := K) n 1 := by
  rw [quadraticInfinityBasisTwo_one, quadraticLaurentBasisTwo_one]
  change (quadraticOverlapEquiv (K := K) n).symm (quadraticInfinityOverlapW (K := K) n) = _
  rw [quadraticOverlapEquiv_symm_W]
  change quadraticAffineOverlapV (K := K) n * quadraticAffineOverlapUInv (K := K) n ^ (h n + 1) =
    quadraticLaurentBaseMap (K := K) n (T (-((h n + 1 : ℕ) : ℤ))) * quadraticAffineOverlapV (K := K) n
  rw [quadraticLaurentBaseMap_T_neg, mul_comm]

end Suzuki
