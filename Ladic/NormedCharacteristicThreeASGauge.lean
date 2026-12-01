/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Algebra.CharP.Lemmas
import Ladic.PrimeASPhaseShiftEquiv

/-! Uniformly convergent Artin--Schreier gauge in a complete normed
characteristic-three ring. Strict norm smallness, rather than formal
degree-adic convergence, makes the full-disc gauge possible. -/
noncomputable section
namespace Ladic
open Filter Topology
set_option autoImplicit false
variable {R : Type} [NormedCommRing R] [CompleteSpace R] [CharP R 3]
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

private theorem index_le_three_pow (n : ℕ) : n ≤ 3 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hp : 0 < 3 ^ n := pow_pos (by decide : 0 < (3 : ℕ)) n
    rw [pow_succ]
    omega

theorem smallFrobeniusPowers_summable (H : R) (hH : ‖H‖ < 1) :
    Summable (fun n : ℕ => H ^ (3 ^ n)) := by
  apply Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg H) hH)
  intro n
  exact (norm_pow_le' H (pow_pos (by decide : 0 < 3) n)).trans
    (pow_le_pow_of_le_one (norm_nonneg H) hH.le (index_le_three_pow n))

def smallFrobeniusASGauge (H : R) : R := -∑' n : ℕ, H ^ (3 ^ n)

theorem smallFrobeniusASGauge_equation (H : R) (hH : ‖H‖ < 1) :
    smallFrobeniusASGauge H ^ 3 - smallFrobeniusASGauge H = H := by
  have hs := smallFrobeniusPowers_summable H hH
  have hc : Continuous ((frobenius R 3).toAddMonoidHom : R → R) := continuous_pow 3
  have hf := hs.map_tsum (frobenius R 3).toAddMonoidHom hc
  change (∑' n : ℕ, H ^ (3 ^ n)) ^ 3 = ∑' n : ℕ, (H ^ (3 ^ n)) ^ 3 at hf
  have ht : (∑' n : ℕ, H ^ (3 ^ n)) ^ 3 = ∑' n : ℕ, H ^ (3 ^ (n + 1)) := by
    simpa only [← pow_mul, ← pow_succ] using hf
  have hz : (∑' n : ℕ, H ^ (3 ^ n)) = H + ∑' n : ℕ, H ^ (3 ^ (n + 1)) := by
    simpa only [pow_zero, pow_one] using hs.tsum_eq_zero_add
  unfold smallFrobeniusASGauge
  rw [neg_pow, ht]
  norm_num only
  linear_combination hz

theorem smallFrobeniusASGauge_norm (H : R) (hH : ‖H‖ < 1)
    (hna : IsNonarchimedean (norm : R → ℝ)) : ‖smallFrobeniusASGauge H‖ ≤ ‖H‖ := by
  have hp : ∀ n : ℕ, ‖H ^ (3 ^ n)‖ ≤ ‖H‖ := fun n =>
    (norm_pow_le' H (pow_pos (by decide : 0 < 3) n)).trans
      (pow_le_of_le_one (norm_nonneg H) hH.le (pow_ne_zero n (by decide)))
  have hsum : ∀ s : Finset ℕ, ‖∑ n ∈ s, H ^ (3 ^ n)‖ ≤ ‖H‖ := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty, norm_zero] using norm_nonneg H
    | @insert n s hn ih =>
      rw [Finset.sum_insert hn]
      exact (hna _ _).trans (max_le (hp n) ih)
  have hlim := (smallFrobeniusPowers_summable H hH).hasSum.norm
  have hb : ‖∑' n : ℕ, H ^ (3 ^ n)‖ ≤ ‖H‖ := le_of_tendsto' hlim hsum
  simpa only [smallFrobeniusASGauge, norm_neg] using hb

variable [Nontrivial R]

def smallFrobeniusASPhaseEquiv (f g : R) (hfg : ‖f - g‖ < 1) :
    PrimeASAlgebra 3 f ≃ₐ[R] PrimeASAlgebra 3 g :=
  primeASPhaseShiftEquiv 3 f g (smallFrobeniusASGauge (f - g))
    (smallFrobeniusASGauge_equation (f - g) hfg)

theorem smallFrobeniusASPhaseEquiv_deck (f g : R) (hfg : ‖f - g‖ < 1) (d : ZMod 3) :
    (smallFrobeniusASPhaseEquiv f g hfg).toAlgHom.comp (primeASDeck 3 f d) =
      (primeASDeck 3 g d).comp (smallFrobeniusASPhaseEquiv f g hfg).toAlgHom :=
  primeASPhaseShiftForward_deck 3 f g (smallFrobeniusASGauge (f - g))
    (smallFrobeniusASGauge_equation (f - g) hfg) d

end Ladic
