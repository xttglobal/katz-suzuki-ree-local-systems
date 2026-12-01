/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeCriticalAmbientSquare
import ReeProductDeckEquivs

/-! The two deck arrows on a normalized critical pair. -/

noncomputable section
namespace Ree.LaurentTower
open Ladic Polynomial Katz.GaussChartSpecialization
open scoped TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 170000

variable {L : Type} [Field L] [CharP L 3]
variable (v : Valuation L NNReal) (n : ℕ) (s : L)
local notation "G" => unitGaussCompletion v
local notation "φ" => polynomialUnitGaussEmbedding v
local notation "AFF" => OriginalLocalFourierProductAlgebra n s
local notation "B" => PrimeASAlgebra 3 (φ (X^2))
local notation "σ" => RingEquiv.refl L
local notation "hσ" => (fun _ : L => rfl)
local notation "X₀" => ((1 : LocalQuotientCurveAlgebra n s) ⊗ₜ[L[X]] quadraticKummerGenerator (C s * X))
local notation "Y₀" => (localQuotientCurveY n s ⊗ₜ[L[X]] (1 : OriginalLocalFourierQuadraticAlgebra s))

private theorem criticalPureDeck_base (sheet : Bool) (d : ZMod 3) (x : G) :
    reeCriticalPureAction v σ hσ false sheet d (algebraMap G (B × B) x) =
      algebraMap G (B × B) x := by
  change reeCriticalPureAction v σ hσ false sheet d (algebraMap G B x, algebraMap G B x) = _
  rw [reeCriticalPureAction_apply, pureAS_base, reeGaussSignedIdentity]
  cases sheet <;> rfl

private theorem criticalPureDeck_Y (sheet : Bool) (d : ZMod 3) (q : G) :
    let y := primeASGenerator 3 (φ (X^2))
    let i := algebraMap G B
    reeCriticalPureAction v σ hσ false sheet d (y+i q, y+i q) =
      (y+i (primeASConstant 3 d + q), y+i (primeASConstant 3 d + q)) := by
  intro y i
  rw [reeCriticalPureAction_apply]
  have h : criticalPureASAction v σ hσ false d (y + i q) =
      y + i (primeASConstant 3 d + q) := by
    change criticalPureASAction v σ hσ false d
      (primeASGenerator 3 (φ (X^2)) + algebraMap G B q) = _
    rw [map_add, pureAS_root, pureAS_base, reeGaussSignedIdentity, add_assoc, ← map_add]
  rw [h]
  cases sheet <;> rfl

variable {c : L} {b : Lˣ} {z θ : L}
variable (p : ReeCriticalGaussian v n s c b z θ)
local notation "R" => reeCriticalGaussianRestrict v n s p

/-- The original quadratic deck swaps the two normalized critical sheets
with their transverse coordinate and cubic ordinate fixed. -/
theorem originalCriticalQuadraticDeckSquare (hs : s ≠ 0) :
    (reeCriticalPureAction v σ hσ false true 0).toRingHom.comp R =
      (R).comp (originalProductQuadraticDeckEquiv n s hs).toRingHom := by
  rw [originalProductQuadraticDeckEquiv_hom]
  apply originalReeProductRingHom_ext n s
  · apply RingHom.ext
    intro w
    change reeCriticalPureAction v σ hσ false true 0 (R (algebraMap L[X] AFF w)) =
      R (originalLocalFourierQuadraticTensorReflection n s (algebraMap L[X] AFF w))
    rw [originalProductQuadraticDeck_base, reeCriticalGaussianRestrict_base, criticalPureDeck_base]
  · change reeCriticalPureAction v σ hσ false true 0 (R X₀) =
      R (originalLocalFourierQuadraticTensorReflection n s X₀)
    rw [originalProductQuadraticDeck_X n s hs, map_neg, reeCriticalGaussianRestrict_quadratic]
    rw [reeCriticalPureAction_apply, pureAS_base, pureAS_base, reeGaussSignedIdentity,
      reeGaussSignedIdentity]
    simp only [↓reduceIte, map_neg, Prod.neg_mk, neg_neg]
  · change reeCriticalPureAction v σ hσ false true 0 (R Y₀) =
      R (originalLocalFourierQuadraticTensorReflection n s Y₀)
    rw [originalProductQuadraticDeck_Y, reeCriticalGaussianRestrict_cubic, criticalPureDeck_Y,
      map_zero, zero_add]

/-- The original cubic deck translates the normalized ordinate on
both critical sheets. -/
theorem originalCriticalCubicDeckSquare (d : ZMod 3) :
    (reeCriticalPureAction v σ hσ false false d).toRingHom.comp R =
      (R).comp (originalProductCubicDeckEquiv n s d).toRingHom := by
  rw [originalProductCubicDeckEquiv_hom]
  apply originalReeProductRingHom_ext n s
  · apply RingHom.ext
    intro w
    change reeCriticalPureAction v σ hσ false false d (R (algebraMap L[X] AFF w)) =
      R (originalLocalFourierCubicTensorDeck n s (Multiplicative.ofAdd d) (algebraMap L[X] AFF w))
    rw [originalProductCubicDeck_base, reeCriticalGaussianRestrict_base, criticalPureDeck_base]
  · change reeCriticalPureAction v σ hσ false false d (R X₀) =
      R (originalLocalFourierCubicTensorDeck n s (Multiplicative.ofAdd d) X₀)
    rw [originalProductCubicDeck_X, reeCriticalGaussianRestrict_quadratic, reeCriticalPureAction_apply,
      pureAS_base, pureAS_base, reeGaussSignedIdentity, reeGaussSignedIdentity]
    rfl
  · change reeCriticalPureAction v σ hσ false false d (R Y₀) =
      R (originalLocalFourierCubicTensorDeck n s (Multiplicative.ofAdd d) Y₀)
    rw [originalProductCubicDeck_Y, map_add, reeCriticalGaussianRestrict_base]
    have hc : coordinate v c b (C (primeASConstant 3 (A := L) d)) = primeASConstant 3 d := by
      change φ ((C (primeASConstant 3 (A := L) d)).comp (C c + C (b : L) * X)) = _
      rw [C_comp, ← ZMod.natCast_zmod_val d]
      simp only [map_natCast]
    rw [hc, reeCriticalGaussianRestrict_cubic, criticalPureDeck_Y]
    let z := primeASGenerator 3 (φ (X^2))
    let q := algebraMap G B (φ (C θ) + reeCriticalGaussianGauge v n s p)
    let a := algebraMap G B (primeASConstant 3 d)
    change (z + algebraMap G B (primeASConstant 3 d +
        (φ (C θ) + reeCriticalGaussianGauge v n s p)),
      z + algebraMap G B (primeASConstant 3 d +
        (φ (C θ) + reeCriticalGaussianGauge v n s p))) =
      (z + q + a, z + q + a)
    have h : z + algebraMap G B (primeASConstant 3 d +
        (φ (C θ) + reeCriticalGaussianGauge v n s p)) = z + q + a := by
      rw [map_add]
      exact (add_comm a q ▸ (add_assoc z q a).symm)
    exact Prod.ext h h

end Ree.LaurentTower
