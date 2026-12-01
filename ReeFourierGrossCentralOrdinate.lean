/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeFourierGrossCentralTrace
import ReeFourierGrossCompletedPoint
import ReeExactCriticalGauge

/-! A central element shifts the cubic ordinate on the selected critical
chart by one. The inverse in the Borel-to-field action is accounted for
in the choice of the central element. -/

noncomputable section
namespace Ree.LaurentTower
open Ree.RationalEquationField
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000

private theorem central_inverse (n : ℕ) (c : FiniteConstants n) :
    ((ThreeGroup.central (-c) : ThreeGroup n (FiniteConstants n)))⁻¹ = ThreeGroup.central c := by
  apply inv_eq_of_mul_eq_one_right
  rw [ThreeGroup.central_mul, neg_add_cancel]
  rfl

theorem borelGaloisEquiv_central_negative (n : ℕ) (c : FiniteConstants n) :
    borelGaloisEquiv n (borelWild n (ThreeGroup.central (-c))) = wildAutomorphism n 0 0 c := by
  change coordinateAutomorphism n (borelParameters n ((borelWild n (ThreeGroup.central (-c)))⁻¹)) = _
  rw [← map_inv, central_inverse]
  rfl

/-- The original labelled tower action is nontrivial on the chosen critical
ordinate. The witness is lifted through the Borel quotient. -/
theorem signedChartCriticalCentralOrdinate_one {n : ℕ} (hn : 1 ≤ n)
    {L : Type} [Field L] [IsAlgClosed L] [CharP L 3] [Algebra (firstField n) L]
    (ι : reeLaurentClosure n →+* L)
    (σ : ReeLaurentAbsoluteGaloisGroup n → L ≃+* L)
    (he : ∀ g x, σ g (ι x) = ι (g x))
    (i : ReeCriticalLabel n) :
    let tower := ι.comp (signedChartTowerInLaurentClosure hn)
    let θ := tower (originalEmbeddedCriticalOrdinate hn tower i)
    ∃ (c : FiniteConstants n) (g : ReeLaurentAbsoluteGaloisGroup n),
      reeLaurentInertiaQuotient n g = borelWild n (ThreeGroup.central c) ∧ σ g θ - θ = 1 := by
  dsimp only
  let tower := ι.comp (signedChartTowerInLaurentClosure hn)
  let weight := originalEmbeddedCriticalWeight hn tower i
  obtain ⟨c, hc⟩ := weightedCriticalCentralTrace_one weight (originalEmbeddedCriticalWeight_ne_zero hn tower i)
  obtain ⟨g, hg⟩ := reeLaurentInertiaQuotient_surjective n (borelWild n (ThreeGroup.central (-c)))
  have hσ (x : Extension n) : σ g (tower x) = tower (wildAutomorphism n 0 0 c x) := by
    rw [show σ g (tower x) = _ from signedChartTowerInCompleteField_inertia hn ι g (σ g) (he g) x,
      hg, borelGaloisEquiv_central_negative]
  refine ⟨-c, g, hg, ?_⟩
  change σ g (tower (originalEmbeddedCriticalOrdinate hn tower i)) -
    tower (originalEmbeddedCriticalOrdinate hn tower i) = 1
  rw [originalEmbeddedCriticalOrdinate_translation hn tower i 0 c (σ g) hσ]
  rw [mul_zero, add_zero, hc, map_one]

end Ree.LaurentTower
