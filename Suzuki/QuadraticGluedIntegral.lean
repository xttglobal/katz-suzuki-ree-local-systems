/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.QuadraticGluedInfinityPoint

/-! The glued curve is integral. Its affine chart is dense, and its
reducedness follows from the two integral affine charts and their overlap.
-/

namespace Suzuki

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

variable {K : Type u} [Field K]

attribute [local instance] quadraticASGenericField quadraticASAffine_isDomain quadraticInfinityAlgebra_isDomain

instance quadraticAffineOverlap_isDomain (n : ℕ) : IsDomain (QuadraticAffineOverlap K n) :=
  Function.Injective.isDomain (quadraticAffineOverlapEmbedding (K := K) n).toRingHom
    (quadraticAffineOverlapEmbedding_injective (K := K) n)

theorem quadraticGluedAffineInclusion_denseRange (n : ℕ) :
    DenseRange (quadraticGluedAffineInclusion (K := K) n) := by
  haveI : Nonempty (quadraticCurveOverlap (K := K) n) := by
    change Nonempty (Spec (CommRingCat.of (QuadraticAffineOverlap K n)))
    infer_instance
  haveI : IrreducibleSpace (quadraticInfinityCurve (K := K) n) := by
    change IrreducibleSpace (Spec (CommRingCat.of (QuadraticInfinityAlgebra K n)))
    infer_instance
  apply openPushout_inl_denseRange
  exact IsOpenMap.denseRange_of_isPreirreducibleSpace _
    (quadraticCurveOverlapToInfinity (K := K) n).isOpenEmbedding.isOpenMap

theorem quadraticGluedCurve_irreducibleSpace (n : ℕ) :
    IrreducibleSpace (quadraticGluedCurve (K := K) n) := by
  haveI : IrreducibleSpace (quadraticASCurve (K := K) n) := by
    change IrreducibleSpace (Spec (CommRingCat.of (ASAlgebra (quadraticASPolynomial (K := K) n))))
    infer_instance
  apply (irreducibleSpace_def _).mpr
  have hh := ((IrreducibleSpace.isIrreducible_univ (quadraticASCurve (K := K) n)).image
    (quadraticGluedAffineInclusion (K := K) n) (quadraticGluedAffineInclusion (K := K) n).continuous.continuousOn).closure
  rwa [Set.image_univ, (quadraticGluedAffineInclusion_denseRange (K := K) n).closure_range] at hh

theorem quadraticGluedCurve_isReduced (n : ℕ) :
    AlgebraicGeometry.IsReduced (quadraticGluedCurve (K := K) n) := by
  let F := span (quadraticCurveOverlapToAffine (K := K) n) (quadraticCurveOverlapToInfinity (K := K) n)
  haveI (i : WalkingSpan) : AlgebraicGeometry.IsReduced (F.obj i) := by
    cases i with
    | none =>
        change AlgebraicGeometry.IsReduced (Spec (CommRingCat.of (QuadraticAffineOverlap K n)))
        infer_instance
    | some i =>
        cases i with
        | left =>
            change AlgebraicGeometry.IsReduced (Spec (CommRingCat.of (ASAlgebra (quadraticASPolynomial (K := K) n))))
            infer_instance
        | right =>
            change AlgebraicGeometry.IsReduced (Spec (CommRingCat.of (QuadraticInfinityAlgebra K n)))
            infer_instance
  haveI : ∀ i : (Scheme.IsLocallyDirected.openCover F).I₀,
      AlgebraicGeometry.IsReduced ((Scheme.IsLocallyDirected.openCover F).X i) := by
    intro i
    change WalkingSpan at i
    simpa only [Scheme.IsLocallyDirected.openCover_X] using
      (inferInstance : AlgebraicGeometry.IsReduced (F.obj i))
  exact AlgebraicGeometry.IsReduced.of_openCover (quadraticGluedCurve (K := K) n)
    (Scheme.IsLocallyDirected.openCover F)

theorem quadraticGluedCurve_integral (n : ℕ) :
    AlgebraicGeometry.IsIntegral (quadraticGluedCurve (K := K) n) := by
  exact (isIntegral_iff_irreducibleSpace_and_isReduced _).mpr
    ⟨quadraticGluedCurve_irreducibleSpace n, quadraticGluedCurve_isReduced n⟩

end Suzuki
