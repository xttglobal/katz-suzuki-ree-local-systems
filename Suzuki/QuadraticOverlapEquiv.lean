/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.QuadraticOverlapChartMaps

/-! The explicit isomorphism between the affine and infinity principal
opens. Both directions preserve their embeddings in the generic field.
-/

namespace Suzuki

variable {K : Type*} [Field K]

attribute [local instance] quadraticASGenericField

theorem quadraticAffineOverlapUInv_isUnit (n : ℕ) :
    IsUnit (quadraticAffineOverlapUInv (K := K) n) := by
  apply isUnit_iff_exists_inv'.mpr
  exact ⟨quadraticAffineOverlapU n, IsLocalization.Away.mul_invSelf _⟩

theorem quadraticInfinityOverlapZInv_isUnit (n : ℕ) :
    IsUnit (quadraticInfinityOverlapZInv (K := K) n) := by
  apply isUnit_iff_exists_inv'.mpr
  exact ⟨quadraticInfinityOverlapZ n, IsLocalization.Away.mul_invSelf _⟩

theorem quadraticInfinityToAffineOverlap_Z_isUnit (n : ℕ) :
    IsUnit (quadraticInfinityToAffineOverlap (K := K) n (quadraticInfinityZ n)) := by
  rw [quadraticInfinityToAffineOverlap_Z]
  exact quadraticAffineOverlapUInv_isUnit n

theorem quadraticAffineToInfinityOverlap_U_isUnit (n : ℕ) :
    IsUnit (quadraticAffineToInfinityOverlap (K := K) n (quadraticASU n)) := by
  rw [quadraticAffineToInfinityOverlap_U]
  exact quadraticInfinityOverlapZInv_isUnit n

noncomputable def quadraticOverlapForward (n : ℕ) :
    QuadraticAffineOverlap K n →ₐ[K] QuadraticInfinityOverlap K n :=
  IsLocalization.Away.liftAlgHom (quadraticASU (K := K) n) (quadraticAffineToInfinityOverlap_U_isUnit n)

noncomputable def quadraticOverlapBackward (n : ℕ) :
    QuadraticInfinityOverlap K n →ₐ[K] QuadraticAffineOverlap K n :=
  IsLocalization.Away.liftAlgHom (quadraticInfinityZ (K := K) n) (quadraticInfinityToAffineOverlap_Z_isUnit n)

theorem quadraticOverlapForward_base (n : ℕ) (x : ASAlgebra (quadraticASPolynomial (K := K) n)) :
    quadraticOverlapForward n (algebraMap _ (QuadraticAffineOverlap K n) x) = quadraticAffineToInfinityOverlap n x :=
  IsLocalization.Away.lift_eq _ (quadraticAffineToInfinityOverlap_U_isUnit n) x

theorem quadraticOverlapBackward_base (n : ℕ) (x : QuadraticInfinityAlgebra K n) :
    quadraticOverlapBackward n (algebraMap _ (QuadraticInfinityOverlap K n) x) = quadraticInfinityToAffineOverlap n x :=
  IsLocalization.Away.lift_eq _ (quadraticInfinityToAffineOverlap_Z_isUnit n) x

theorem quadraticOverlapForward_generic (n : ℕ) (x : QuadraticAffineOverlap K n) :
    quadraticInfinityOverlapEmbedding n (quadraticOverlapForward n x) = quadraticAffineOverlapEmbedding n x := by
  have hh : (quadraticInfinityOverlapEmbedding (K := K) n).comp (quadraticOverlapForward n) =
      quadraticAffineOverlapEmbedding n := by
    apply awayAlgHom_ext (quadraticASU (K := K) n)
    intro y
    simp only [AlgHom.comp_apply]
    rw [quadraticOverlapForward_base, quadraticAffineOverlapEmbedding_base]
    exact congrArg (fun f : ASAlgebra (quadraticASPolynomial n) →ₐ[K] QuadraticASGeneric K n => f y)
      (quadraticAffineToInfinityOverlap_generic n)
  simpa only [AlgHom.comp_apply] using
    congrArg (fun f : QuadraticAffineOverlap K n →ₐ[K] QuadraticASGeneric K n => f x) hh

theorem quadraticOverlapBackward_generic (n : ℕ) (x : QuadraticInfinityOverlap K n) :
    quadraticAffineOverlapEmbedding n (quadraticOverlapBackward n x) = quadraticInfinityOverlapEmbedding n x := by
  have hh : (quadraticAffineOverlapEmbedding (K := K) n).comp (quadraticOverlapBackward n) =
      quadraticInfinityOverlapEmbedding n := by
    apply awayAlgHom_ext (quadraticInfinityZ (K := K) n)
    intro y
    simp only [AlgHom.comp_apply]
    rw [quadraticOverlapBackward_base, quadraticInfinityOverlapEmbedding_base]
    exact congrArg (fun f : QuadraticInfinityAlgebra K n →ₐ[K] QuadraticASGeneric K n => f y)
      (quadraticInfinityToAffineOverlap_generic n)
  simpa only [AlgHom.comp_apply] using
    congrArg (fun f : QuadraticInfinityOverlap K n →ₐ[K] QuadraticASGeneric K n => f x) hh

noncomputable def quadraticOverlapEquiv (n : ℕ) : QuadraticAffineOverlap K n ≃ₐ[K] QuadraticInfinityOverlap K n :=
  AlgEquiv.ofAlgHom (quadraticOverlapForward n) (quadraticOverlapBackward n) (by
    apply AlgHom.ext
    intro x
    apply quadraticInfinityOverlapEmbedding_injective n
    change quadraticInfinityOverlapEmbedding n (quadraticOverlapForward n (quadraticOverlapBackward n x)) = _
    rw [quadraticOverlapForward_generic, quadraticOverlapBackward_generic]
    rfl) (by
    apply AlgHom.ext
    intro x
    apply quadraticAffineOverlapEmbedding_injective n
    change quadraticAffineOverlapEmbedding n (quadraticOverlapBackward n (quadraticOverlapForward n x)) = _
    rw [quadraticOverlapBackward_generic, quadraticOverlapForward_generic]
    rfl)

theorem quadraticOverlapEquiv_U (n : ℕ) :
    quadraticOverlapEquiv (K := K) n (quadraticAffineOverlapU n) = quadraticInfinityOverlapZInv n :=
  (quadraticOverlapForward_base n _).trans (quadraticAffineToInfinityOverlap_U n)

theorem quadraticOverlapEquiv_V (n : ℕ) :
    quadraticOverlapEquiv (K := K) n (quadraticAffineOverlapV n) =
      quadraticInfinityOverlapW n * quadraticInfinityOverlapZInv n ^ (h n + 1) :=
  (quadraticOverlapForward_base n _).trans (quadraticAffineToInfinityOverlap_V n)

theorem quadraticOverlapEquiv_symm_Z (n : ℕ) :
    (quadraticOverlapEquiv (K := K) n).symm (quadraticInfinityOverlapZ n) = quadraticAffineOverlapUInv n :=
  (quadraticOverlapBackward_base n _).trans (quadraticInfinityToAffineOverlap_Z n)

theorem quadraticOverlapEquiv_symm_W (n : ℕ) :
    (quadraticOverlapEquiv (K := K) n).symm (quadraticInfinityOverlapW n) =
      quadraticAffineOverlapV n * quadraticAffineOverlapUInv n ^ (h n + 1) :=
  (quadraticOverlapBackward_base n _).trans (quadraticInfinityToAffineOverlap_W n)

end Suzuki
