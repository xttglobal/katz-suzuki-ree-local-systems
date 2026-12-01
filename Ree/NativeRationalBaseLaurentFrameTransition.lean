/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.OriginalProperCubicNormOverlapGeometry
import Ladic.NativePolynomialOpenChartLineFrames
import Ladic.NativeLaurentUnitMonomialClassification
import Ladic.NativeGeometricLineFrameClass
import Ladic.AbelianTorsorDifference
import Ladic.OpenAffineChartSections

/-! The original rational base's line transition is a Laurent unit,
under its overlap section-ring isomorphism. -/
noncomputable section
namespace Ree.InfinityChart.RationalBase
open Ladic CategoryTheory AlgebraicGeometry Opposite
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {K : Type} [Field K] [CharP K 3]

def nativeRationalBaseOverlapSectionsIso :
    Γ(base (K := K), affine.opensRange ⊓ infinity.opensRange) ≅
      CommRingCat.of (LaurentPolynomial K) :=
  (base (K := K)).presheaf.mapIso
    (eqToIso (originalRationalNormOverlap_range (K := K))).op ≪≫
      openAffineChartSectionsIso (negative (K := K) ≫ affine)

def nativeRationalBaseLineTransitionUnit (M : NativeGeometricLine (base (K := K))) :
    (Γ(base (K := K), affine.opensRange ⊓ infinity.opensRange))ˣ :=
  ((nativeGeometricLineFrameTorsor (base (K := K)) M).difference
    ((moduleLineFrameSheaf (base (K := K)).sheaf M.val).obj.map
      (homOfLE (inf_le_right : affine.opensRange ⊓ infinity.opensRange ≤ infinity.opensRange)).op
      (nativeRationalBaseInfinityLineFrame M))
    ((moduleLineFrameSheaf (base (K := K)).sheaf M.val).obj.map
      (homOfLE (inf_le_left : affine.opensRange ⊓ infinity.opensRange ≤ affine.opensRange)).op
      (nativeRationalBaseAffineLineFrame M)) :
    Additive ((Γ(base (K := K), affine.opensRange ⊓ infinity.opensRange))ˣ)).toMul

def nativeRationalBaseLaurentLineTransitionUnit
    (M : NativeGeometricLine (base (K := K))) : (LaurentPolynomial K)ˣ :=
  Units.map (nativeRationalBaseOverlapSectionsIso (K := K)).commRingCatIsoToRingEquiv.toMonoidHom
    (nativeRationalBaseLineTransitionUnit M)

theorem nativeRationalBaseLaurentLineTransition_monomial
    (M : NativeGeometricLine (base (K := K))) :
    ∃ a : K, a ≠ 0 ∧ ∃ n : ℤ,
      (nativeRationalBaseLaurentLineTransitionUnit M).val =
        LaurentPolynomial.C a * LaurentPolynomial.T n :=
  nativeLaurentUnit_exists_monomial _ (nativeRationalBaseLaurentLineTransitionUnit M).isUnit

end Ree.InfinityChart.RationalBase
