/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeFourierGrossCentralOrdinate
import ReeSignedOriginCharacter
import ReePureTransitionPacket

/-! A central lift fixes the critical labels but produces a nonzero
cubic increment in the residual packet. -/
noncomputable section
namespace Ree.LaurentTower
open Ree.RationalEquationField Ladic CoordinateChange
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

private theorem wildZero_fixesFirst (n : ℕ) (B C : FiniteConstants n)
    (x : firstField n) : wildAutomorphism n 0 B C (x : Extension n) = (x : Extension n) := by
  let τ := wildAutomorphism n 0 B C
  have hR : τ (coordinates n).R = (coordinates n).R := by
    simpa [τ, CoordinateChange.map, CoordinateChange.wild] using
      congrArg Coordinates.R (wildAutomorphism_coordinates n 0 B C)
  obtain ⟨x, hx⟩ := x
  change x ∈ IntermediateField.adjoin (Base n) {(coordinates n).R} at hx
  refine IntermediateField.adjoin_induction (p := fun y _ => τ y = y) _ ?_ ?_ ?_ ?_ ?_ hx
  · intro y hy
    rwa [Set.mem_singleton_iff.mp hy]
  · exact τ.commutes
  · intro x y _ _ hx hy
    rw [map_add, hx, hy]
  · intro x _ hx
    rw [map_inv₀, hx]
  · intro x y _ _ hx hy
    rw [map_mul, hx, hy]

variable {n : ℕ} (hn : 1 ≤ n) {L : Type} [Field L]
variable (ι : reeLaurentClosure n →+* L)
local notation "tower" => ι.comp (signedChartTowerInLaurentClosure hn)

theorem signedChartCentral_fixesFirst (C : FiniteConstants n)
    (g : ReeLaurentAbsoluteGaloisGroup n) (σ : L ≃+* L)
    (he : ∀ x, σ (ι x) = ι (g x))
    (hg : reeLaurentInertiaQuotient n g = borelWild n (ThreeGroup.central C))
    (x : firstField n) :
    σ ((tower) (x : Extension n)) = (tower) (x : Extension n) := by
  have h := borelGaloisEquiv_central_negative n (-C)
  rw [neg_neg] at h
  rw [signedChartTowerInCompleteField_inertia hn ι g σ he, hg, h, wildZero_fixesFirst]

@[simp] theorem signedChartCentral_multiplier (C : FiniteConstants n)
    (g : ReeLaurentAbsoluteGaloisGroup n)
    (hg : reeLaurentInertiaQuotient n g = borelWild n (ThreeGroup.central C)) :
    signedChartTameMultiplier hn ι g = 1 := by
  unfold signedChartTameMultiplier
  rw [hg, SemidirectProduct.inv_right]
  change Units.map _ (1 : (FiniteConstants n)ˣ) = 1
  exact map_one _

variable [CharP L 3] [IsAlgClosed L] [Algebra (firstField n) L]
local notation "centre" => embeddedCriticalCentre hn tower
local notation "ordinate" => fun i => (tower) (originalEmbeddedCriticalOrdinate hn (tower) i)

/-- For the exact scalar equations, a witnessed unit central displacement
forces a nontrivial residual cubic increment at the same label. -/
theorem signedChartCentralScalar (C : FiniteConstants n)
    (g : ReeLaurentAbsoluteGaloisGroup n) (σ : L ≃+* L)
    (he : ∀ x, σ (ι x) = ι (g x))
    (hg : reeLaurentInertiaQuotient n g = borelWild n (ThreeGroup.central C))
    (i j : ReeCriticalLabel n) (d : ZMod 3)
    (hc : centre i = (signedChartTameMultiplier hn ι g : L) ^ a n * σ (centre j))
    (hd : ordinate i - σ (ordinate j) = primeASConstant 3 (A := L) d)
    (hshift : σ (ordinate i) - ordinate i = 1) :
    i = j ∧ d ≠ 0 := by
  have hη := signedChartCentral_multiplier hn ι C g hg
  have heq := signedChartCentral_fixesFirst hn ι C g σ he hg
    (originalExactCriticalCenter hn j.1 j.2)
  have hab : i = j := by
    apply embeddedCriticalCentre_injective hn (tower)
    rw [hη, Units.val_one, one_pow, one_mul] at hc
    exact hc.trans heq
  subst j
  refine ⟨rfl, ?_⟩
  intro hdz
  rw [hdz, map_zero, sub_eq_zero] at hd
  rw [← hd, sub_self] at hshift
  exact zero_ne_one hshift

end Ree.LaurentTower
