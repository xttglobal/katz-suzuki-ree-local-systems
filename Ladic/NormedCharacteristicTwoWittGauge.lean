/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Suzuki.WittCoordinates

/-! Convergent AS-Witt correction of strictly small errors in a complete
nonarchimedean characteristic-two ring. Both Witt coordinates, including
the Frobenius carry, are corrected. -/
noncomputable section
namespace Ladic
open Filter Topology Suzuki
set_option autoImplicit false
variable {R : Type} [NormedCommRing R] [CompleteSpace R] [CharP R 2]
local instance instFactPrimeTwoWittGauge : Fact (Nat.Prime 2) := ⟨by decide⟩

private theorem index_le_two_pow (n : ℕ) : n ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hp : 0 < 2 ^ n := pow_pos (by decide : 0 < (2 : ℕ)) n
    rw [pow_succ]
    omega

theorem smallTwoFrobeniusPowers_summable (H : R) (hH : ‖H‖ < 1) :
    Summable (fun n : ℕ => H ^ (2 ^ n)) := by
  apply Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg H) hH)
  intro n
  exact (norm_pow_le' H (pow_pos (by decide : 0 < 2) n)).trans
    (pow_le_pow_of_le_one (norm_nonneg H) hH.le (index_le_two_pow n))

def smallTwoASGauge (H : R) : R := ∑' n : ℕ, H ^ (2 ^ n)

theorem smallTwoASGauge_equation (H : R) (hH : ‖H‖ < 1) :
    smallTwoASGauge H ^ 2 + smallTwoASGauge H = H := by
  have hs := smallTwoFrobeniusPowers_summable H hH
  have hf := hs.map_tsum (frobenius R 2).toAddMonoidHom (continuous_pow 2)
  change (∑' n : ℕ, H ^ (2 ^ n)) ^ 2 = ∑' n : ℕ, (H ^ (2 ^ n)) ^ 2 at hf
  have ht : (∑' n : ℕ, H ^ (2 ^ n)) ^ 2 = ∑' n : ℕ, H ^ (2 ^ (n + 1)) := by
    simpa only [← pow_mul, ← pow_succ] using hf
  have hz : (∑' n : ℕ, H ^ (2 ^ n)) = H + ∑' n : ℕ, H ^ (2 ^ (n + 1)) := by
    simpa only [pow_zero, pow_one] using hs.tsum_eq_zero_add
  unfold smallTwoASGauge
  rw [ht, hz]
  simp [add_assoc, add_left_comm, add_comm, CharTwo.add_self_eq_zero]

theorem smallTwoASGauge_norm (H : R) (hH : ‖H‖ < 1)
    (hna : IsNonarchimedean (norm : R → ℝ)) : ‖smallTwoASGauge H‖ ≤ ‖H‖ := by
  have hp : ∀ n : ℕ, ‖H ^ (2 ^ n)‖ ≤ ‖H‖ := fun n =>
    (norm_pow_le' H (pow_pos (by decide : 0 < 2) n)).trans
      (pow_le_of_le_one (norm_nonneg H) hH.le (pow_ne_zero n (by decide)))
  have hsum : ∀ s : Finset ℕ, ‖∑ n ∈ s, H ^ (2 ^ n)‖ ≤ ‖H‖ := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty, norm_zero] using norm_nonneg H
    | @insert n s hn ih =>
      rw [Finset.sum_insert hn]
      exact (hna _ _).trans (max_le (hp n) ih)
  exact le_of_tendsto' (smallTwoFrobeniusPowers_summable H hH).hasSum.norm hsum

def smallWittGauge (E : W₂ R) : W₂ R :=
  let a := smallTwoASGauge (E.coeff 0)
  W₂.pair a (smallTwoASGauge (E.coeff 1 + a ^ 2 + a ^ 3))

theorem smallWittGauge_equation (E : W₂ R)
    (hE : ∀ i : Fin 2, ‖E.coeff i‖ < 1)
    (hna : IsNonarchimedean (norm : R → ℝ)) :
    W₂.artinSchreier (smallWittGauge E) = E := by
  let a := smallTwoASGauge (E.coeff 0)
  have ha : ‖a‖ < 1 := (smallTwoASGauge_norm (E.coeff 0) (hE 0) hna).trans_lt (hE 0)
  have hpow (m : ℕ) (hm : 0 < m) : ‖a ^ m‖ < 1 :=
    (norm_pow_le' a hm).trans_lt (pow_lt_one₀ (norm_nonneg a) ha hm.ne')
  have hright : ‖E.coeff 1 + a ^ 2 + a ^ 3‖ < 1 :=
    (hna _ _).trans_lt (max_lt
      ((hna _ _).trans_lt (max_lt (hE 1) (hpow 2 (by decide))))
      (hpow 3 (by decide)))
  unfold smallWittGauge
  rw [W₂.artinSchreier_pair]
  apply W₂.ext
  · exact smallTwoASGauge_equation (E.coeff 0) (hE 0)
  · change smallTwoASGauge (E.coeff 1 + a ^ 2 + a ^ 3) ^ 2 +
      smallTwoASGauge (E.coeff 1 + a ^ 2 + a ^ 3) + a ^ 2 + a ^ 3 = E.coeff 1
    rw [smallTwoASGauge_equation _ hright]
    simp [add_assoc, add_left_comm, add_comm, CharTwo.add_cancel_left]

end Ladic
