/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeSignedCriticalKernel
import Ree.BorelQuadraticLine

/-! The signed pole multiplier and its quadratic origin sign. -/
noncomputable section
namespace Ree.LaurentTower
open Ree.RationalEquationField Ladic Polynomial CoordinateChange
open scoped Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

private theorem borelClusterPole (n : ℕ) (β : BorelGroup n) :
    borelGaloisEquiv n β (originalClusterS n) =
      constantEmbedding n β⁻¹.right.val * originalClusterS n := by
  let τ := borelGaloisEquiv n β
  have hm := map_solution n (pole n) (coordinates n) τ.toRingEquiv.toRingHom (equations n)
  change IsSolution n (τ (pole n))
    (CoordinateChange.map (borelGaloisEquiv n β).toRingEquiv.toRingHom (coordinates n)) at hm
  rw [borelGaloisEquiv_coordinates] at hm
  have hp := hm.1
  change lang n (constantEmbedding n β⁻¹.right.val * (coordinates n).R +
    constantEmbedding n β⁻¹.left.A) = τ (pole n) at hp
  rw [lang_add, lang_scalar n (constant_pow_q n _), (equations n).1] at hp
  have hz : lang n (constantEmbedding n β⁻¹.left.A) = 0 := by
    rw [lang, constant_pow_q, sub_self]
  rw [hz, add_zero] at hp
  have hd : τ (originalClusterNativeDelta n) = originalClusterNativeDelta n :=
    τ.commutes (HahnSeries.C (originalClusterDelta n))
  change τ (originalClusterNativeDelta n * pole n) =
    constantEmbedding n β⁻¹.right.val * (originalClusterNativeDelta n * pole n)
  rw [map_mul, hd, ← hp]
  ac_rfl

variable {n : ℕ} (hn : 1 ≤ n) {L : Type} [Field L]
variable (ι : reeLaurentClosure n →+* L)
local notation "tower" => ι.comp (signedChartTowerInLaurentClosure hn)
local notation "sv" => signedChartCompleteUnit hn ι

/-- The normalized multiplier uses the tame label of the original signed
inertia quotient. Coordinate substitution uses the inverse label. -/
def signedChartTameMultiplier (g : ReeLaurentAbsoluteGaloisGroup n) : Lˣ :=
  Units.map ((tower).comp (constantEmbedding n)).toMonoidHom
    ((reeLaurentInertiaQuotient n g)⁻¹.right)

theorem signedChartTameMultiplier_action (g : ReeLaurentAbsoluteGaloisGroup n) (σ : L ≃+* L)
    (hσ : ∀ x : reeLaurentClosure n, σ (ι x) = ι (g x)) :
    σ (sv : L) = ((signedChartTameMultiplier hn ι g * sv : Lˣ) : L) := by
  change σ ((tower) (originalClusterS n)) =
    (tower) (constantEmbedding n (reeLaurentInertiaQuotient n g)⁻¹.right.val) *
      (tower) (originalClusterS n)
  rw [signedChartTowerInCompleteField_inertia hn ι g σ hσ, borelClusterPole, map_mul]

theorem signedChartTameMultiplier_order (g : ReeLaurentAbsoluteGaloisGroup n) :
    (signedChartTameMultiplier hn ι g) ^ (q n - 1) = 1 := by
  let u := (reeLaurentInertiaQuotient n g)⁻¹.right
  let μ : (FiniteConstants n)ˣ →* Lˣ := Units.map ((tower).comp (constantEmbedding n)).toMonoidHom
  have h : u ^ (q n - 1) = 1 := by
    apply Units.ext
    change (u : FiniteConstants n) ^ (q n - 1) = 1
    have hp := constant_pow_q n (u : FiniteConstants n)
    apply (constantEmbedding n).injective
    rw [map_pow, map_one]
    apply mul_right_cancel₀ ((map_ne_zero (constantEmbedding n)).mpr u.ne_zero)
    rw [← pow_succ, Nat.sub_add_cancel (le_of_lt (q_gt_one n)), hp, one_mul]
  change μ u ^ (q n - 1) = 1
  rw [← map_pow, h, map_one]

private theorem quadraticChar_invRight {β : BorelGroup n} :
    quadraticChar (FiniteConstants n) β⁻¹.right.val =
      quadraticChar (FiniteConstants n) β.right.val := by
  have m : quadraticChar (FiniteConstants n) β⁻¹.right.val *
      quadraticChar (FiniteConstants n) β.right.val = 1 := by
    rw [← map_mul, SemidirectProduct.inv_right, ← Units.val_mul, inv_mul_cancel,
      Units.val_one, map_one]
  rcases quadraticChar_dichotomy β.right.ne_zero with h | h
  · simpa only [h, mul_one] using m
  · rw [h, mul_neg_one] at m
    rw [h]
    omega

/-- The sign on the origin equals the quadratic character of the finite
Borel label, including the inverse-coordinate convention. -/
theorem signedChartTameMultiplier_quadratic (g : ReeLaurentAbsoluteGaloisGroup n) :
    (((signedChartTameMultiplier hn ι g) ^ ((q n - 1) / 2) : Lˣ) : L) =
      (quadraticChar (FiniteConstants n) (reeLaurentInertiaQuotient n g).right.val : L) := by
  let β := reeLaurentInertiaQuotient n g
  let φ := (tower).comp (constantEmbedding n)
  have charNe : ringChar (FiniteConstants n) ≠ 2 := by
    rw [ringChar.eq (FiniteConstants n) 3]
    decide
  have hhalf : (q n - 1) / 2 = Fintype.card (FiniteConstants n) / 2 := by
    rw [finiteConstants_card]
    obtain ⟨j, hj⟩ := odd_q n
    omega
  change (φ β⁻¹.right.val) ^ ((q n - 1) / 2) = (quadraticChar (FiniteConstants n) β.right.val : L)
  rw [← map_pow, hhalf, ← quadraticChar_eq_pow_of_char_ne_two' charNe,
    quadraticChar_invRight, map_intCast]

/-- The same sign is the scalar of the Borel quadratic line over any
coefficient field, as soon as the checked origin square has that sign. -/
theorem signedChartOriginSign_scalar [CharP L 3] (g : ReeLaurentAbsoluteGaloisGroup n)
    (sign : Bool)
    (hsign : (((signedChartTameMultiplier hn ι g) ^ ((q n - 1) / 2) : Lˣ) : L) =
      (if sign then -1 else 1))
    (E : Type) [Field E] :
    (if sign then (-1 : E) else 1) =
      (quadraticChar (FiniteConstants n) (reeLaurentInertiaQuotient n g).right.val : E) := by
  have h := (signedChartTameMultiplier_quadratic hn ι g).symm.trans hsign
  letI : Fact (2 < 3) := ⟨by decide⟩
  have hn1 : (-1 : L) ≠ 1 := CharP.neg_one_ne_one (R := L) 3
  rcases quadraticChar_dichotomy (reeLaurentInertiaQuotient n g).right.ne_zero with hχ | hχ
  · rw [hχ, Int.cast_one] at h
    cases sign
    · simp only [Bool.false_eq_true, ↓reduceIte, hχ, Int.cast_one]
    · exact (hn1 h.symm).elim
  · rw [hχ, Int.cast_neg, Int.cast_one] at h
    cases sign
    · exact (hn1 h).elim
    · simp only [↓reduceIte, hχ, Int.cast_neg, Int.cast_one]

end Ree.LaurentTower
