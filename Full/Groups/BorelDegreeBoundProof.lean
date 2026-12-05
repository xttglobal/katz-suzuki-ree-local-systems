/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.Groups.IrreducibleSumSquares
import SuzukiGrossMonodromy

/-! # `BorelDegreeBound` without the character table

`Suzuki.GrossMonodromy.BorelDegreeBound n E` says that among any three irreducible
representations of the Borel group `B n` of dimension `D n = 2 ^ n (q - 1)` over `E`, two
are isomorphic. We prove it for every `n ≥ 1` by counting: three pairwise
non-isomorphic irreducibles of dimension `D` would give `3 D ^ 2 ≤ |B| = q ^ 2 (q - 1)`
(`IrreducibleSumSquares.sq_add_sq_add_sq_finrank_le_card`), while `q = 2 h ^ 2` with
`h = 2 ^ n` makes `3 D ^ 2 > q ^ 2 (q - 1)` as soon as `q > 3`. At `n = 0` the statement is
false (`B 0` is abelian of order 4), so the hypothesis `1 ≤ n` is needed; the endpoint
uses it only under `hn : 1 ≤ n`. -/

namespace Suzuki.GrossMonodromy

/-- The arithmetic core: with `q = p + 1 = 2 x ^ 2` and `p ≥ 7`,
`q ^ 2 (q - 1) < 3 (x (q - 1)) ^ 2`. -/
theorem borel_arith (x p : ℕ) (hx : 2 * x ^ 2 = p + 1) (hp : 7 ≤ p) :
    (p + 1) ^ 2 * p < 3 * (x * p) ^ 2 := by
  have h2 : 2 * ((p + 1) ^ 2 * p) < 2 * (3 * (x * p) ^ 2) := by
    have : 2 * (3 * (x * p) ^ 2) = 3 * p ^ 2 * (p + 1) := by
      rw [← hx]; ring
    rw [this]
    have hp' : 0 < p * (p + 1) := by positivity
    nlinarith
  omega

/-- For `n ≥ 1`, the order of the Borel group is smaller than `3 D ^ 2`. -/
theorem card_borel_lt_three_mul_D_sq {n : ℕ} (hn : 1 ≤ n) :
    Nat.card (B n) < 3 * D n ^ 2 := by
  have hD : D n = h n * (q n - 1) := rfl
  have h8 := q_ge_eight hn
  rw [borelGroup_card, hD]
  obtain ⟨p, hp⟩ : ∃ p, q n = p + 1 := ⟨q n - 1, by omega⟩
  rw [hp, Nat.add_sub_cancel]
  exact borel_arith (h n) p (by rw [← hp, q_eq]) (by omega)

/-- **`BorelDegreeBound` holds for every `n ≥ 1`.** -/
theorem borelDegreeBound_of_one_le {n : ℕ} (hn : 1 ≤ n) (E : Type) [Field E] [CharZero E]
    [IsAlgClosed E] : BorelDegreeBound n E := by
  intro V₁ V₂ V₃ _ _ _ _ _ _ _ _ _ ρ₁ ρ₂ ρ₃ _ _ _ h₁ h₂ h₃
  by_contra hcon
  simp only [not_or] at hcon
  obtain ⟨h₁₂, h₁₃, h₂₃⟩ := hcon
  have hsum := IrreducibleSumSquares.sq_add_sq_add_sq_finrank_le_card ρ₁ ρ₂ ρ₃ h₁₂ h₁₃ h₂₃
  rw [h₁, h₂, h₃] at hsum
  have hlt := card_borel_lt_three_mul_D_sq hn
  omega

end Suzuki.GrossMonodromy

#print axioms Suzuki.GrossMonodromy.borelDegreeBound_of_one_le
