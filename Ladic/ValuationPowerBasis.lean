/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ValuationPowerIndependence
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.RingTheory.PowerBasis

@[expose] public section

/-! The sharp distinct-valuation degree bound supplies a power basis and
determines every nonzero value. This shares the argument used in the
Suzuki value-basis modules without importing their field construction. -/

namespace Ladic

variable {B K Γ : Type*} [Field B] [Field K] [Algebra B K]
  [LinearOrderedCommGroupWithZero Γ]

theorem valuation_powers_dominant (v : Valuation K Γ) (x : K) (m : ℕ)
    (hx : 1 < v x)
    (hbase : ∀ b : B, b ≠ 0 → ∃ k : ℤ, v (algebraMap B K b) = v x ^ ((m : ℤ) * k))
    (f : Fin m → B) (hf : ∃ i, f i ≠ 0) :
    ∃ (i : Fin m) (k : ℤ), f i ≠ 0 ∧
      v (∑ j, algebraMap B K (f j) * x ^ j.val) = v x ^ ((i.val : ℤ) + (m : ℤ) * k) ∧
      ∀ j, v (algebraMap B K (f j) * x ^ j.val) ≤
        v (∑ l, algebraMap B K (f l) * x ^ l.val) := by
  classical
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
  obtain ⟨i, hi⟩ := hf
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image Finset.univ (fun j => v (t j))
    ⟨i, Finset.mem_univ _⟩
  have hjpos : 0 < v (t j) :=
    (v.pos_iff.mpr (ht0 i hi)).trans_le (hmax i (Finset.mem_univ _))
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
  exact ⟨j, e j, hfj, hv.trans (ht j hfj), fun l => hv ▸ hmax l (Finset.mem_univ _)⟩

noncomputable def valuationPowerBasis [Module.Finite B K]
    (v : Valuation K Γ) (x : K) (m : ℕ) (hx : 1 < v x)
    (hbase : ∀ b : B, b ≠ 0 → ∃ k : ℤ, v (algebraMap B K b) = v x ^ ((m : ℤ) * k))
    (hd : m = Module.finrank B K) : PowerBasis B K where
  gen := x
  dim := m
  basis := basisOfLinearIndependentOfCardEqFinrank' _
    (valuation_powers_linearIndependent v x m hx hbase) (by simpa using hd)
  basis_eq_pow i := by simp

theorem valuation_powerBasis_exists_zpow [Module.Finite B K]
    (v : Valuation K Γ) (x : K) (m : ℕ) (hx : 1 < v x)
    (hbase : ∀ b : B, b ≠ 0 → ∃ k : ℤ, v (algebraMap B K b) = v x ^ ((m : ℤ) * k))
    (hd : m = Module.finrank B K) (y : K) (hy : y ≠ 0) :
    ∃ k : ℤ, v y = v x ^ k := by
  classical
  let b := valuationPowerBasis v x m hx hbase hd
  let f : Fin m → B := fun i => b.basis.repr y i
  have hs : ∑ i, algebraMap B K (f i) * x ^ i.val = y := by
    change ∑ i : Fin b.dim, algebraMap B K (b.basis.repr y i) * b.gen ^ i.val = y
    simpa only [PowerBasis.basis_eq_pow, Algebra.smul_def] using b.basis.sum_repr y
  have hf : ∃ i, f i ≠ 0 := by
    by_contra! hh
    have hz : ∑ i, algebraMap B K (f i) * x ^ i.val = 0 := by simp [hh]
    exact hy (hs.symm.trans hz)
  obtain ⟨i, k, _, hv, _⟩ := valuation_powers_dominant v x m hx hbase f hf
  exact ⟨(i.val : ℤ) + (m : ℤ) * k, hs ▸ hv⟩

end Ladic
