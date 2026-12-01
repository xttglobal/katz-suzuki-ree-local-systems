/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.RationalInvolutionCoordinates

@[expose] public noncomputable section

namespace Ree.RationalEquationField

open CoordinateChange

theorem invertedPole_value (n : ℕ) :
    valuation n (invertedPole n) = valuation n (uniformizer n) := by
  have hpos : 0 < valuation n (uniformizer n) :=
    lt_of_le_of_ne zero_le (Ne.symm ((map_ne_zero _).mpr (uniformizer_ne_zero n)))
  have hlt : valuation n ((uniformizer n) ^ q n) < valuation n (uniformizer n) := by
    rw [map_pow]
    exact pow_lt_self_of_lt_one₀ hpos (uniformizer_value_lt_one n) (q_gt_one n)
  simpa only [invertedPole, invertedCoordinates_R, lang] using
    (valuation n).map_sub_eq_of_lt_right hlt

theorem invertedPole_ne_zero (n : ℕ) : invertedPole n ≠ 0 := by
  apply (map_ne_zero (valuation n)).mp
  rw [invertedPole_value]
  exact (map_ne_zero _).mpr (uniformizer_ne_zero n)

theorem invertedPole_transcendental (n : ℕ) :
    Transcendental (LaurentTower.Constants n) (invertedPole n) := by
  apply Valuation.transcendental_of_ne_one (LaurentTower.Constants n)
    (v := valuation n) _ (invertedPole_ne_zero n)
  rw [invertedPole_value]
  exact (uniformizer_value_lt_one n).ne

/-- The new image of the original rational parameter t. -/
def invertedBasePoint (n : ℕ) : embeddedField n := (invertedPole n ^ (q n - 1))⁻¹

theorem invertedBasePoint_transcendental (n : ℕ) :
    Transcendental (LaurentTower.Constants n) (invertedBasePoint n) := by
  intro ha
  exact ((invertedPole_transcendental n).pow (Nat.sub_pos_of_lt (q_gt_one n)))
    (IsAlgebraic.inv_iff.mp ha)

/-- A new embedding of the rational base, retained as a map. -/
def invertedBaseEmbedding (n : ℕ) : Base n →ₐ[LaurentTower.Constants n] embeddedField n :=
  (IntermediateField.adjoin (LaurentTower.Constants n) {invertedBasePoint n}).val.comp
    (RatFunc.algEquivOfTranscendental (invertedBasePoint n)
      (invertedBasePoint_transcendental n)).toAlgHom

theorem invertedBaseEmbedding_X (n : ℕ) :
    invertedBaseEmbedding n RatFunc.X = invertedBasePoint n := by
  simp [invertedBaseEmbedding]

theorem invertedBaseEmbedding_quotient (n : ℕ) :
    invertedBaseEmbedding n (quotient n) = invertedPole n ^ (q n - 1) := by
  rw [quotient, map_inv₀, invertedBaseEmbedding_X, invertedBasePoint, inv_inv]

end Ree.RationalEquationField
