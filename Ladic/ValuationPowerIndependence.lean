/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.RingTheory.Valuation.Basic
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.NormNum

@[expose] public section

/-! The distinct-value proof of linear independence, factored from the
Suzuki second-value-basis argument. No discrete value group or completeness
assumption is needed. -/

namespace Ladic

variable {B K Γ : Type*} [Field B] [Field K] [Algebra B K]
  [LinearOrderedCommGroupWithZero Γ]

theorem valuation_powers_linearIndependent (v : Valuation K Γ) (x : K) (m : ℕ)
    (hx : 1 < v x)
    (hbase : ∀ b : B, b ≠ 0 → ∃ k : ℤ, v (algebraMap B K b) = v x ^ ((m : ℤ) * k)) :
    LinearIndependent B (fun i : Fin m => x ^ i.val) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro f hsum i
  by_contra hi
  let e (j : Fin m) : ℤ := if hj : f j ≠ 0 then (hbase (f j) hj).choose else 0
  let t (j : Fin m) : K := algebraMap B K (f j) * x ^ j.val
  let a (j : Fin m) : ℤ := (j.val : ℤ) + (m : ℤ) * e j
  have hx0 : x ≠ 0 := by intro hh; simp [hh] at hx
  have hxn : v x ≠ 0 := ne_of_gt (zero_lt_one.trans hx)
  have ht (j : Fin m) (hj : f j ≠ 0) : v (t j) = v x ^ a j := by
    have he : v (algebraMap B K (f j)) = v x ^ ((m : ℤ) * e j) := by
      dsimp [e]
      rw [dif_pos hj]
      exact (hbase (f j) hj).choose_spec
    dsimp [t, a]
    rw [map_mul, map_pow, he, ← zpow_natCast, ← zpow_add₀ hxn, add_comm]
  have ht0 (j : Fin m) (hj : f j ≠ 0) : t j ≠ 0 :=
    mul_ne_zero ((map_ne_zero _).mpr hj) (pow_ne_zero _ hx0)
  have ha : Function.Injective a := by
    intro j l h
    have hh := congrArg (fun z : ℤ => z % (m : ℤ)) h
    simp only [a, Int.add_mul_emod_self_left] at hh
    rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast j.isLt),
      Int.emod_eq_of_lt (by omega) (by exact_mod_cast l.isLt)] at hh
    exact Fin.ext (by omega)
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image Finset.univ (fun j => v (t j))
    ⟨i, Finset.mem_univ _⟩
  have hjpos : 0 < v (t j) :=
    ((v.pos_iff.mpr (ht0 i hi))).trans_le (hmax i (Finset.mem_univ _))
  have hfj : f j ≠ 0 := by intro hh; simp [t, hh] at hjpos
  have hv : v (∑ l, t l) = v (t j) := by
    apply v.map_sum_eq_of_lt hj
    intro l hl
    have hlj : l ≠ j := by simpa using (Finset.mem_sdiff.mp hl).2
    by_cases hfl : f l = 0
    · simpa [t, hfl] using hjpos
    · refine lt_of_le_of_ne (hmax l (Finset.mem_univ _)) ?_
      intro hh
      rw [ht l hfl, ht j hfj] at hh
      exact hlj (ha ((zpow_right_strictMono₀ hx).injective hh))
  simp only [Algebra.smul_def] at hsum
  change ∑ j, t j = 0 at hsum
  rw [hsum, map_zero] at hv
  exact (ne_of_gt hjpos) hv.symm

theorem finrank_ge_of_valuation_powers [Module.Finite B K]
    (v : Valuation K Γ) (x : K) (m : ℕ) (hx : 1 < v x)
    (hbase : ∀ b : B, b ≠ 0 → ∃ k : ℤ, v (algebraMap B K b) = v x ^ ((m : ℤ) * k)) :
    m ≤ Module.finrank B K := by
  simpa only [Fintype.card_fin] using
    (valuation_powers_linearIndependent v x m hx hbase).fintype_card_le_finrank

end Ladic
