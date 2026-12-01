/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.CurveEllAdicKummerPullback
public import Ladic.RationalCohomologyTatePullback

/-! The proper-curve Kummer comparison over the p-adic field, with
naturality for geometric pullbacks over the coefficient field. -/

@[expose] public noncomputable section
namespace Ree.InfinityChart
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme Ladic
open scoped TensorProduct
variable {K : Type} [Field K] [CharP K 3] [IsAlgClosed K]

def properCubicRationalKummerEquiv
    (n : ℕ) (s : K) (hs : s ≠ 0) (ℓ : ℕ) [Fact ℓ.Prime] (hℓ3 : ℓ ≠ 3) :
    RationalEllAdicHOne ℓ (properCubicScheme n s hs) ≃ₗ[ℚ_[ℓ]]
      RationalGmTate (properCubicScheme n s hs) ℓ :=
  (properCubicEllAdicHOneTorsionLinearEquiv n s hs ℓ hℓ3).baseChange ℤ_[ℓ] ℚ_[ℓ] _ _

theorem properCubicRationalKummerEquiv_tmul
    (n : ℕ) (s : K) (hs : s ≠ 0) (ℓ : ℕ) [Fact ℓ.Prime] (hℓ3 : ℓ ≠ 3)
    (a : ℚ_[ℓ]) (x : (properCubicScheme n s hs).EllAdicCohomology ℓ 1) :
    properCubicRationalKummerEquiv n s hs ℓ hℓ3 (a ⊗ₜ[ℤ_[ℓ]] x) =
      a ⊗ₜ[ℤ_[ℓ]] properCubicEllAdicHOneTorsionLinearEquiv n s hs ℓ hℓ3 x := rfl

theorem properCubicRationalKummerEquiv_pullback
    {nX nY : ℕ} {sX sY : K} {hsX : sX ≠ 0} {hsY : sY ≠ 0}
    (f : properCubicScheme nX sX hsX ⟶ properCubicScheme nY sY hsY)
    (hf : f ≫ properCubicStructure nY sY hsY = properCubicStructure nX sX hsX)
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ3 : ℓ ≠ 3) :
    (properCubicRationalKummerEquiv nX sX hsX ℓ hℓ3).toLinearMap.comp
        (ellAdicRationalPullback f ℓ) =
      (rationalGmTatePullback f ℓ).comp
        (properCubicRationalKummerEquiv nY sY hsY ℓ hℓ3).toLinearMap :=
  (LinearMap.baseChange_comp (A := ℚ_[ℓ])
    (ellAdicIntegralPullbackLinearMap f ℓ)
    (properCubicEllAdicHOneTorsionLinearEquiv nX sX hsX ℓ hℓ3).toLinearMap).symm.trans
    ((congrArg (LinearMap.baseChange ℚ_[ℓ])
      (properCubicEllAdicHOneTorsionLinearEquiv_pullback f hf ℓ hℓ3)).trans
      (LinearMap.baseChange_comp (A := ℚ_[ℓ])
        (properCubicEllAdicHOneTorsionLinearEquiv nY sY hsY ℓ hℓ3).toLinearMap
        (additiveTorsionTateLinearMap (proetaleGmCohomologyPullback f 1) ℓ)))

end Ree.InfinityChart
