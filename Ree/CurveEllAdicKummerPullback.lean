/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.CurveKummerPullback
public import Ree.CurveEllAdicTorsionLinear
public import Ladic.EllAdicHOneReductionPullback
public import Ladic.AdditiveTorsionTateMapLinear

/-! The proved proper-curve Kummer comparison commutes with geometric
pullback over the coefficient field, for defined ell-adic and
structural-multiplicative cohomology maps and scalar actions. -/

public noncomputable section
namespace Ree.InfinityChart
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme Ladic
variable {K : Type} [Field K] [CharP K 3] [IsAlgClosed K]
  {nX nY : ℕ} {sX sY : K} {hsX : sX ≠ 0} {hsY : sY ≠ 0}

theorem properCubicEllAdicKummerTateEquiv_pullback
    (f : properCubicScheme nX sX hsX ⟶ properCubicScheme nY sY hsY)
    (hf : f ≫ properCubicStructure nY sY hsY = properCubicStructure nX sX hsX)
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ3 : ℓ ≠ 3)
    (x : (properCubicScheme nY sY hsY).EllAdicCohomology ℓ 1) :
    properCubicEllAdicKummerTateEquiv nX sX hsX ℓ hℓ3 (ellAdicIntegralPullback f ℓ x) =
      additiveTorsionTateMap (proetaleGmCohomologyPullback f 1) ℓ
        (properCubicEllAdicKummerTateEquiv nY sY hsY ℓ hℓ3 x) := by
  apply Subtype.ext
  funext r
  apply Subtype.ext
  exact (congrArg Subtype.val
    (properCubicEllAdicKummerTateEquiv_level nX sX hsX ℓ hℓ3
      (ellAdicIntegralPullback f ℓ x) r)).trans
    ((congrArg (fun z => (properCubicFiniteKummerTorsionEquiv nX sX hsX ℓ hℓ3 r z).val)
      (ellAdicHOneReduction_pullback f ℓ r x)).trans
      ((properCubicFiniteKummerTorsionEquiv_pullback f hf ℓ hℓ3 r
        (ellAdicHOneReduction (properCubicScheme nY sY hsY) ℓ r x)).trans
        ((congrArg (proetaleGmCohomologyPullback f 1)
          (congrArg Subtype.val
            (properCubicEllAdicKummerTateEquiv_level nY sY hsY ℓ hℓ3 x r)).symm).trans
          (additiveTorsionTateMap_coordinate (proetaleGmCohomologyPullback f 1) ℓ
            (properCubicEllAdicKummerTateEquiv nY sY hsY ℓ hℓ3 x) r).symm)))

/-- Equality of p-adic linear maps, not a transported group action. -/
theorem properCubicEllAdicHOneTorsionLinearEquiv_pullback
    (f : properCubicScheme nX sX hsX ⟶ properCubicScheme nY sY hsY)
    (hf : f ≫ properCubicStructure nY sY hsY = properCubicStructure nX sX hsX)
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ3 : ℓ ≠ 3) :
    (properCubicEllAdicHOneTorsionLinearEquiv nX sX hsX ℓ hℓ3).toLinearMap.comp
        (ellAdicIntegralPullbackLinearMap f ℓ) =
      (additiveTorsionTateLinearMap (proetaleGmCohomologyPullback f 1) ℓ).comp
        (properCubicEllAdicHOneTorsionLinearEquiv nY sY hsY ℓ hℓ3).toLinearMap := by
  apply LinearMap.ext
  intro x
  change properCubicEllAdicKummerTateEquiv nX sX hsX ℓ hℓ3
      (ellAdicIntegralPullbackLinearMap f ℓ x) =
    additiveTorsionTateMap (proetaleGmCohomologyPullback f 1) ℓ
      (properCubicEllAdicKummerTateEquiv nY sY hsY ℓ hℓ3 x)
  exact (congrArg (properCubicEllAdicKummerTateEquiv nX sX hsX ℓ hℓ3)
    (ellAdicIntegralPullbackLinearMap_apply f ℓ x)).trans
      (properCubicEllAdicKummerTateEquiv_pullback f hf ℓ hℓ3 x)

end Ree.InfinityChart
