/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.NativeRationalBaseOverlapUnitDegree
import Ladic.NativeBinaryOpenUnitClutchingFrameTransition
import Ree.NativeRationalBasePicardTransitionDegree

/-! A line on the original reciprocal-chart rational base is obtained by
gluing the two unit lines with the Laurent monomial as overlap
automorphism. No Picard class or degree is specified in advance. The
original chart restrictions are recovered. -/
noncomputable section
namespace Ree.InfinityChart.RationalBase
open Ladic CategoryTheory AlgebraicGeometry Opposite
variable {K : Type} [Field K] [CharP K 3]

 def nativeRationalBaseOverlapMonomialUnit (d : ℤ) :
    (Γ(base (K := K), (affine (K := K)).opensRange ⊓
      (infinity (K := K)).opensRange))ˣ :=
  Units.map (nativeRationalBaseOverlapSectionsIso (K := K)).commRingCatIsoToRingEquiv.symm.toMonoidHom
    ⟨LaurentPolynomial.T d, LaurentPolynomial.T (-d),
      by rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero],
      by rw [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero]⟩

 theorem nativeRationalBaseOverlapMonomialUnit_degree (d : ℤ) :
    nativeRationalBaseOverlapUnitDegree
      (show Additive ((Γ(base (K := K), (affine (K := K)).opensRange ⊓
        (infinity (K := K)).opensRange))ˣ) from
          nativeRationalBaseOverlapMonomialUnit (K := K) d) = d := by
  let E := (nativeRationalBaseOverlapSectionsIso (K := K)).commRingCatIsoToRingEquiv
  let a := Units.map E.toMonoidHom (nativeRationalBaseOverlapMonomialUnit (K := K) d)
  change nativeLaurentUnitExponent a = d
  apply nativeLaurentUnitExponent_eq a (one_ne_zero : (1 : K) ≠ 0)
  change E (E.symm (LaurentPolynomial.T d)) = LaurentPolynomial.C 1 * LaurentPolynomial.T d
  rw [E.apply_symm_apply, map_one, one_mul]

 def nativeRationalBaseMonomialLine (d : ℤ) : NativeGeometricLine (base (K := K)) :=
  nativeBinaryOpenUnitClutchingLine (affine (K := K)).opensRange (infinity (K := K)).opensRange
    (nativeRationalBaseOverlapMonomialUnit (K := K) d)
    (originalRationalNormCharts_cover (K := K))

 def nativeRationalBaseMonomialLine_affineFrame (d : ℤ) :=
  nativeBinaryOpenUnitClutchingLeftFrame (affine (K := K)).opensRange
    (infinity (K := K)).opensRange (nativeRationalBaseOverlapMonomialUnit (K := K) d)
    (originalRationalNormCharts_cover (K := K))

 def nativeRationalBaseMonomialLine_infinityFrame (d : ℤ) :=
  nativeBinaryOpenUnitClutchingRightFrame (affine (K := K)).opensRange
    (infinity (K := K)).opensRange (nativeRationalBaseOverlapMonomialUnit (K := K) d)
    (originalRationalNormCharts_cover (K := K))

 theorem nativeRationalBaseMonomialLine_frameTransition (d : ℤ) :
    nativeGeometricLineFrameTransition (base (K := K)) (nativeRationalBaseMonomialLine (K := K) d)
      (affine (K := K)).opensRange (infinity (K := K)).opensRange
      (nativeRationalBaseMonomialLine_affineFrame (K := K) d)
      (nativeRationalBaseMonomialLine_infinityFrame (K := K) d) =
    (nativeRationalBaseOverlapMonomialUnit (K := K) d).val :=
  nativeBinaryOpenUnitClutchingFrameTransition _ _ _ (originalRationalNormCharts_cover (K := K))

 theorem nativeRationalBaseMonomialLine_degree (d : ℤ) :
    nativeRationalBasePicardTransitionDegree
      (nativeGeometricPicardMk (base (K := K)) (nativeRationalBaseMonomialLine (K := K) d)) = d := by
  let X := base (K := K)
  let M := nativeRationalBaseMonomialLine (K := K) d
  let p := nativeRationalBaseMonomialLine_affineFrame (K := K) d
  let q := nativeRationalBaseMonomialLine_infinityFrame (K := K) d
  let D := nativeRationalBaseOverlapUnitDegree (K := K)
  let P := nativeGeometricLineFrameTorsor X M
  let i := homOfLE (inf_le_left : (affine (K := K)).opensRange ⊓
    (infinity (K := K)).opensRange ≤ (affine (K := K)).opensRange)
  let j := homOfLE (inf_le_right : (affine (K := K)).opensRange ⊓
    (infinity (K := K)).opensRange ≤ (infinity (K := K)).opensRange)
  have ht : P.difference (P.carrier.obj.map j.op q) (P.carrier.obj.map i.op p) =
      (show Additive ((Γ(X, (affine (K := K)).opensRange ⊓
        (infinity (K := K)).opensRange))ˣ) from nativeRationalBaseOverlapMonomialUnit (K := K) d) := by
    apply Additive.ext
    apply Units.ext
    exact nativeRationalBaseMonomialLine_frameTransition (K := K) d
  have hc : nativeRationalBaseFrameTransitionDegree M p q = d :=
    (congrArg D ht).trans (nativeRationalBaseOverlapMonomialUnit_degree (K := K) d)
  change nativeRationalBaseLineTransitionDegree M = d
  exact (nativeRationalBaseFrameTransitionDegree_independent M p
    (nativeRationalBaseAffineLineFrame M) q (nativeRationalBaseInfinityLineFrame M)).trans hc

 theorem nativeRationalBasePicardTransitionDegree_surjective :
    Function.Surjective (nativeRationalBasePicardTransitionDegree (K := K)) := by
  intro d
  exact ⟨nativeGeometricPicardMk (base (K := K)) (nativeRationalBaseMonomialLine (K := K) d),
    nativeRationalBaseMonomialLine_degree (K := K) d⟩

 def nativeRationalBasePicardIntegerEquiv : NativeGeometricPicard (base (K := K)) ≃+ ℤ :=
  AddEquiv.ofBijective (nativeRationalBasePicardTransitionDegree (K := K))
    ⟨nativeRationalBasePicardTransitionDegree_injective,
      nativeRationalBasePicardTransitionDegree_surjective⟩

end Ree.InfinityChart.RationalBase
