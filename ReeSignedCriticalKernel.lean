/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeExactCriticalTransitions
import ReeOriginAmbientSquare
import ReeFourierGrossCompletedPoint

/-! Critical-chart inertia kernel at the signed Katz point transported
from Gross's marked branch. -/

noncomputable section
namespace Ree.LaurentTower
open Ree.RationalEquationField Ladic Polynomial
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 160000

variable {n : ℕ} (hn : 1 ≤ n) {L k : Type}
    [Field L] [IsAlgClosed L] [CharP L 3] [Field k] [CharP k 3]
    [Algebra (firstField n) L]
variable (ι : reeLaurentClosure n →+* L)
variable (v : Valuation L NNReal) [(firstCoordinateValuation n).HasExtension v]
variable (constants : k →+* L)
local notation "tower" => ι.comp (signedChartTowerInLaurentClosure hn)
local notation "sv" => signedChartCompleteUnit hn ι

/-- The subgroup above the original signed Gross tower acts on every
normalized critical pair with matching transverse and sheet signs and
zero cubic translation. -/
theorem signedChartCriticalKernel
    (ht : ∀ x : firstField n, (ι.comp (signedChartTowerInLaurentClosure hn)) (x : Extension n) =
      algebraMap (firstField n) L x)
    (g : ReeLaurentAbsoluteGaloisGroup n) (σ : L ≃+* L)
    (he : ∀ x : reeLaurentClosure n, σ (ι x) = ι (g x))
    (hv : ∀ x : L, v (σ x) = v x) (hker : reeLaurentInertiaQuotient n g = 1)
    (i : ReeCriticalLabel n) :
    let fix : ∀ x : Extension n, σ ((tower) x) = (tower) x := by
      intro x
      simpa only [hker, map_one, AlgEquiv.one_apply] using
        signedChartTowerInCompleteField_inertia hn ι g σ he x
    let hs : σ (sv : L) = (((1 : Lˣ) * sv : Lˣ) : L) := by
      rw [one_mul]
      exact fix _
    ∃ sign : Bool,
      let R := reeCriticalGaussianRestrict v n (sv : L)
        (originalExactCriticalGaussian hn v constants (tower) ht i)
      (reeCriticalPureAction v σ hv sign sign 0).toRingHom.comp R =
        R.comp (originalGeometryProductRingAction n σ sv 1 hs (one_pow _)).toRingHom := by
  let fix (x : Extension n) : σ ((tower) x) = (tower) x := by
    simpa only [hker, map_one, AlgEquiv.one_apply] using
      signedChartTowerInCompleteField_inertia hn ι g σ he x
  exact originalExactCriticalGaussian_kernel hn v constants (tower) ht σ sv rfl hv i fix

/-- The remaining origin chart has neither a residual sign nor a cubic
translation for the same kernel at the signed completed point. -/
theorem signedChartOriginKernel
    (ht : ∀ x : firstField n, (ι.comp (signedChartTowerInLaurentClosure hn)) (x : Extension n) =
      algebraMap (firstField n) L x)
    (g : ReeLaurentAbsoluteGaloisGroup n) (σ : L ≃+* L)
    (he : ∀ x : reeLaurentClosure n, σ (ι x) = ι (g x))
    (hv : ∀ x : L, v (σ x) = v x) (hker : reeLaurentInertiaQuotient n g = 1) :
    let hs : σ (sv : L) = (((1 : Lˣ) * sv : Lˣ) : L) := by
      rw [one_mul]
      change σ ((tower) (originalClusterS n)) = (tower) (originalClusterS n)
      simpa only [hker, map_one, AlgEquiv.one_apply] using
        signedChartTowerInCompleteField_inertia hn ι g σ he (originalClusterS n)
    let R := originalOriginPureRestrict v n sv (geometryChart_pole_value v tower ht)
    (reeOriginPureAction v σ hv false 0).toRingHom.comp R =
      R.comp (originalGeometryProductRingAction n σ sv 1 hs (one_pow _)).toRingHom := by
  intro hs R
  obtain ⟨sign, hsign, sq⟩ := originalOriginPureAmbientSquare v n sv
    (geometryChart_pole_value v tower ht) σ 1 hv hs (one_pow _)
  cases sign
  · exact sq
  · exfalso
    letI : Fact (2 < 3) := ⟨by decide⟩
    apply (CharP.neg_one_ne_one (R := L) 3)
    simpa only [one_pow, Units.val_one, ↓reduceIte] using hsign.symm

end Ree.LaurentTower
