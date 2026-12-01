/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.CentralRamification
public import Ree.LaurentResidue

@[expose] public noncomputable section

/-! Lower ramification subgroups of the constructed Laurent extension,
defined by displacement of every integral element. A finite
residue-expansion induction proves the uniformizer criterion, so the
explicit displacement calculations identify membership in the subgroups,
not a numerically assigned filtration.

The filtration is classical: Hansen–Pedersen (1993), Proposition 2;
Çakçak–Özbudak (2004), Theorem 3.1. This file does not identify these groups
with inertia of a Fourier sheaf or prove any cohomological conductor formula.
-/

namespace Ree.LaurentTower

open scoped Classical

private theorem integral_residue_decomposition (n : ℕ) (x : Extension n)
    (hx : valuation n x ≤ 1) :
    ∃ (a : Constants n) (y : Extension n), valuation n y ≤ 1 ∧
      x = geometricConstants n a + uniformizer n * y := by
  obtain ⟨a, ha⟩ := valuation_residue_exists n x hx
  let A := (valuation n).valuationSubring
  let π : A := ⟨uniformizer n, (uniformizer_value_lt_one n).le⟩
  let d : A := ⟨x-geometricConstants n a, ha.le⟩
  have hd : d ∈ IsLocalRing.maximalIdeal A :=
    (Valuation.mem_maximalIdeal_iff (K := Extension n) (v := valuation n)).mpr ha
  have hm : IsLocalRing.maximalIdeal A = Ideal.span {π} :=
    (uniformizer_isUniformizer n).is_generator
  rw [hm, Ideal.mem_span_singleton] at hd
  obtain ⟨y, hy⟩ := hd
  refine ⟨a, y, y.property, ?_⟩
  have he : x-geometricConstants n a = uniformizer n * (y : Extension n) :=
    congrArg (fun z : A => (z : Extension n)) hy
  exact sub_eq_iff_eq_add.mp he |>.trans (add_comm _ _)

/-- Testing the uniformizer suffices for displacement of every integral
element. The proof uses only finite residue expansions. -/
theorem integral_displacement_of_uniformizer (n : ℕ)
    (σ : Extension n ≃ₐ[Base n] Extension n) (k : ℕ)
    (hσ : valuation n (σ (uniformizer n)-uniformizer n) ≤
      valuation n (uniformizer n)^k) :
    ∀ x : Extension n, valuation n x ≤ 1 →
      valuation n (σ x-x) ≤ valuation n (uniformizer n)^k := by
  revert hσ
  induction k with
  | zero =>
      intro hσ x hx
      simp only [pow_zero]
      exact (valuation n).map_sub_le
        (by rwa [automorphism_preserves_valuation]) hx
  | succ k ih =>
      intro hσ
      have hp : 0 < valuation n (uniformizer n) :=
        (uniformizer_isUniformizer n).val_pos
      have hpow : valuation n (uniformizer n)^(k+1) ≤ valuation n (uniformizer n)^k :=
        (pow_le_pow_iff_right_of_lt_one₀ hp (uniformizer_value_lt_one n)).mpr (by omega)
      have ih' := ih (hσ.trans hpow)
      intro x hx
      obtain ⟨a, y, hy, he⟩ := integral_residue_decomposition n x hx
      have hfix : σ (geometricConstants n a) = geometricConstants n a := σ.commutes _
      have hdiff : σ x-x = σ (uniformizer n)*(σ y-y) +
          (σ (uniformizer n)-uniformizer n)*y := by
        rw [he, map_add, map_mul, hfix]
        ring
      rw [hdiff]
      apply (valuation n).map_add_le
      · rw [map_mul, automorphism_preserves_valuation, pow_succ']
        exact mul_le_mul_left' (ih' y hy) _
      · rw [map_mul]
        exact (mul_le_mul' hσ hy).trans_eq (mul_one _)

/-- The usual lower-numbered ramification subgroup, with its defining
condition imposed on all elements of the valuation ring. -/
def lowerRamificationGroup (n i : ℕ) : Subgroup (Extension n ≃ₐ[Base n] Extension n) where
  carrier := {σ | ∀ x : Extension n, valuation n x ≤ 1 →
    valuation n (σ x-x) ≤ valuation n (uniformizer n)^(i+1)}
  one_mem' := by intro x hx; simp
  mul_mem' := by
    intro σ τ hσ hτ x hx
    have he : (σ*τ) x-x = σ (τ x-x)+(σ x-x) := by
      change σ (τ x)-x = _
      rw [map_sub]
      ring
    rw [he]
    exact (valuation n).map_add_le
      (by rw [automorphism_preserves_valuation]; exact hτ x hx) (hσ x hx)
  inv_mem' := by
    intro σ hσ x hx
    have he : valuation n (σ⁻¹ x-x) = valuation n (σ x-x) := by
      rw [← automorphism_preserves_valuation n σ (σ⁻¹ x-x), map_sub]
      change valuation n (σ (σ.symm x)-σ x) = valuation n (σ x-x)
      rw [σ.apply_symm_apply]
      exact (valuation n).map_sub_swap _ _
    rw [he]
    exact hσ x hx

theorem mem_lowerRamificationGroup_iff (n i : ℕ)
    (σ : Extension n ≃ₐ[Base n] Extension n) :
    σ ∈ lowerRamificationGroup n i ↔
      valuation n (σ (uniformizer n)-uniformizer n) ≤
        valuation n (uniformizer n)^(i+1) := by
  constructor
  · exact fun h => h _ (uniformizer_value_lt_one n).le
  · exact integral_displacement_of_uniformizer n σ (i+1)

theorem lowerRamificationGroup_zero (n : ℕ) : lowerRamificationGroup n 0 = ⊤ := by
  ext σ
  simp only [Subgroup.mem_top, iff_true, mem_lowerRamificationGroup_iff,
    zero_add, pow_one]
  exact (valuation n).map_sub_le
    (by rw [automorphism_preserves_valuation]) le_rfl

theorem wild_mem_lowerRamificationGroup_iff (n i : ℕ)
    (a b c : FiniteConstants n) (hne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    wildAutomorphism n a b c ∈ lowerRamificationGroup n i ↔
      i+1 ≤ (if a ≠ 0 then 2 else if b ≠ 0 then 3*h n+2 else q n+3*h n+2) := by
  rw [mem_lowerRamificationGroup_iff,
    wildAutomorphism_uniformizer_displacement n a b c hne]
  exact pow_le_pow_iff_right_of_lt_one₀ (uniformizer_isUniformizer n).val_pos
    (uniformizer_value_lt_one n)

theorem tame_parameter_mem_lowerRamificationGroup_iff (n i : ℕ)
    (η : (FiniteConstants n)ˣ) (a b c : FiniteConstants n) (hη : η ≠ 1) :
    coordinateAutomorphism n (η,a,b,c) ∈ lowerRamificationGroup n i ↔ i = 0 := by
  rw [mem_lowerRamificationGroup_iff,
    coordinateAutomorphism_uniformizer_displacement_of_tame_ne_one n η a b c hη]
  conv_lhs => lhs; rw [← pow_one (valuation n (uniformizer n))]
  rw [pow_le_pow_iff_right_of_lt_one₀ (uniformizer_isUniformizer n).val_pos
    (uniformizer_value_lt_one n)]
  omega

end Ree.LaurentTower
