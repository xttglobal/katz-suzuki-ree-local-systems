/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.RingTheory.Valuation.Discrete.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Card

/-! The finite counting step in Hilbert's different formula. Once the
different is known to be the displacement product, its exponent is the
sum of the sizes of the lower ramification groups minus one. This is
classical local-field theory, not a new ramification formula. -/

@[expose] public noncomputable section
namespace Ladic
open scoped Classical

theorem sum_lengths_eq_ramification_sum {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (H : ℕ → Subgroup G) (k : G → ℕ) (N : ℕ)
    (hk : ∀ g, g ≠ 1 → k g ≤ N)
    (hmem : ∀ i g, g ≠ 1 → (g ∈ H i ↔ i < k g)) :
    (∑ g ∈ Finset.univ.erase (1 : G), k g) =
      ∑ i ∈ Finset.range N, (Nat.card (H i) - 1) := by
  classical
  have hg (g : G) (hne : g ≠ 1) :
      k g = ∑ i ∈ Finset.range N, if g ∈ H i then 1 else 0 := by
    rw [Finset.sum_boole]
    have he : (Finset.range N).filter (fun i => g ∈ H i) = Finset.range (k g) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, hmem i g hne]
      exact ⟨fun h => h.2, fun h => ⟨h.trans_le (hk g hne), h⟩⟩
    rw [he, Finset.card_range]
    rfl
  rw [Finset.sum_congr rfl (fun g hg' => hg g (Finset.mem_erase.mp hg').1),
    Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_boole, Finset.filter_erase,
    Finset.card_erase_of_mem (by simp : (1 : G) ∈ Finset.univ.filter (fun g => g ∈ H i))]
  congr 1
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rfl

theorem displacement_product_ideal {K Γ G : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ] [Group G] [Fintype G] [DecidableEq G]
    (v : Valuation K Γ) [v.IsRankOneDiscrete]
    (π : v.valuationSubring) (hπ : v.IsUniformizer (π : K))
    (δ : G → v.valuationSubring) (H : ℕ → Subgroup G) (N : ℕ)
    (hmem : ∀ i g, g ∈ H i ↔ v (δ g : K) ≤ v (π : K)^(i+1))
    (hN : H N = ⊥) :
    Ideal.span {∏ g ∈ Finset.univ.erase (1 : G), δ g} =
      IsLocalRing.maximalIdeal v.valuationSubring ^
        (∑ i ∈ Finset.range N, (Nat.card (H i) - 1)) := by
  classical
  have hδ (g : G) (hg : g ≠ 1) : δ g ≠ 0 := by
    intro hz
    have hm : g ∈ H N := (hmem N g).mpr (by simp [hz])
    rw [hN, Subgroup.mem_bot] at hm
    exact hg hm
  have he (g : G) : ∃ k : ℕ, g ≠ 1 → v (δ g : K) = v (π : K)^k := by
    by_cases hg : g = 1
    · exact ⟨0, fun hn => (hn hg).elim⟩
    · obtain ⟨k, u, hu⟩ := Valuation.exists_pow_Uniformizer (v := v) (hδ g hg) ⟨π, hπ⟩
      refine ⟨k, fun _ => ?_⟩
      have hvu : v (u.val : K) = 1 :=
        (Valuation.integer.integers v).valuation_unit u
      rw [hu, map_mul, hvu, mul_one]
      exact map_pow v (π : K) k
  choose k hk using he
  have hm (i : ℕ) (g : G) (hg : g ≠ 1) : g ∈ H i ↔ i < k g := by
    rw [hmem, hk g hg, pow_le_pow_iff_right_of_lt_one₀ hπ.val_pos hπ.val_lt_one]
    omega
  have hb (g : G) (hg : g ≠ 1) : k g ≤ N := by
    by_contra hn
    have hh := (hm N g hg).mpr (by omega)
    rw [hN, Subgroup.mem_bot] at hh
    exact hg hh
  have hs (g : G) (hg : g ≠ 1) :
      Ideal.span {δ g} = IsLocalRing.maximalIdeal v.valuationSubring ^ k g := by
    rw [hπ.is_generator, Ideal.span_singleton_pow]
    apply Ideal.ext
    intro x
    rw [Ideal.mem_span_singleton, Ideal.mem_span_singleton,
      (Valuation.valuationSubring.integers v).dvd_iff_le,
      (Valuation.valuationSubring.integers v).dvd_iff_le]
    change v (x : K) ≤ v (δ g : K) ↔ v (x : K) ≤ v ((π ^ k g : v.valuationSubring) : K)
    have hp : v ((π ^ k g : v.valuationSubring) : K) = v (π : K)^k g :=
      map_pow v (π : K) (k g)
    rw [hk g hg, hp]
  rw [← Ideal.prod_span_singleton]
  rw [Finset.prod_congr rfl (fun g hg => hs g (Finset.mem_erase.mp hg).1),
    Finset.prod_pow_eq_pow_sum, sum_lengths_eq_ramification_sum H k N hb hm]

end Ladic
