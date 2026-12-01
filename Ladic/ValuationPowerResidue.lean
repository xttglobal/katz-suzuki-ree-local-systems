/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ValuationPowerBasis

@[expose] public section

/-! A sharp valuation power basis gives residue representatives in the base
field. This extracts the common argument of the Suzuki FirstResidue and
SecondResidue proofs; no completeness or residue-degree formula is needed. -/

namespace Ladic

variable {B K Γ : Type*} [Field B] [Field K] [Algebra B K]
  [LinearOrderedCommGroupWithZero Γ] [Module.Finite B K]

theorem valuation_powerBasis_approx_base (v : Valuation K Γ) (x : K) (m : ℕ)
    (hx : 1 < v x)
    (hbase : ∀ b : B, b ≠ 0 → ∃ k : ℤ, v (algebraMap B K b) = v x ^ ((m : ℤ) * k))
    (hd : m = Module.finrank B K) (y : K) (hy : v y ≤ 1) :
    ∃ a : B, v (algebraMap B K a) ≤ 1 ∧ v (y - algebraMap B K a) < 1 := by
  classical
  let b := valuationPowerBasis v x m hx hbase hd
  let f : Fin m → B := fun i => b.basis.repr y i
  let t (i : Fin m) : K := algebraMap B K (f i) * x ^ i.val
  have hs : ∑ i, t i = y := by
    change ∑ i : Fin b.dim, algebraMap B K (b.basis.repr y i) * b.gen ^ i.val = y
    simpa only [PowerBasis.basis_eq_pow, Algebra.smul_def] using b.basis.sum_repr y
  have ht (i : Fin m) : v (t i) ≤ v y := by
    by_cases hf : ∃ j, f j ≠ 0
    · obtain ⟨j, k, hj, hv, hdom⟩ := valuation_powers_dominant v x m hx hbase f hf
      have hdomi := hdom i
      change v (t i) ≤ v (∑ l, t l) at hdomi
      simpa only [hs] using hdomi
    · push Not at hf
      simp [t, hf]
  let j : Fin m := ⟨0, by rw [hd]; exact Module.finrank_pos⟩
  have htj : t j = algebraMap B K (f j) := by simp [t, j]
  have hsmall (i : Fin m) (hi : i ≠ j) : v (t i) < 1 := by
    refine lt_of_le_of_ne ((ht i).trans hy) ?_
    by_cases hf : f i = 0
    · simp [t, hf]
    obtain ⟨k, hk⟩ := hbase (f i) hf
    have hval : v (t i) = v x ^ ((i.val : ℤ) + (m : ℤ) * k) := by
      dsimp [t]
      rw [map_mul, map_pow, hk, ← zpow_natCast,
        ← zpow_add₀ (ne_of_gt (zero_lt_one.trans hx)), add_comm]
    intro he
    have he0 : (i.val : ℤ) + (m : ℤ) * k = 0 :=
      (zpow_right_strictMono₀ hx).injective ((hval.symm.trans he).trans (zpow_zero _).symm)
    have hmod := congrArg (fun z : ℤ => z % (m : ℤ)) he0
    simp only [Int.add_mul_emod_self_left, Int.zero_emod] at hmod
    rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast i.isLt)] at hmod
    exact hi (Fin.ext (by change i.val = 0; exact_mod_cast hmod))
  refine ⟨f j, htj ▸ (ht j).trans hy, ?_⟩
  have hrest : v (∑ i ∈ Finset.univ.erase j, t i) < 1 := by
    apply v.map_sum_lt one_ne_zero
    intro i hi
    exact hsmall i (Finset.mem_erase.mp hi).1
  have he := Finset.sum_erase_add Finset.univ t (Finset.mem_univ j)
  rw [hs, htj] at he
  rw [← he, add_sub_cancel_right]
  exact hrest

end Ladic
