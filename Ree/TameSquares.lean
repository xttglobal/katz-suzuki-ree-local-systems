/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.BruhatTorus

@[expose] public noncomputable section

/-! # The odd half-order of the Ree field's multiplicative group -/

namespace Ree

theorem q_mod_four (n : ℕ) : q n % 4 = 3 := by
  simp [q, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]

theorem tame_half_order_odd (n : ℕ) : Odd ((q n-1)/2) := by
  rw [Nat.odd_iff]
  have := q_mod_four n
  omega

theorem tame_pow_half_eq_one_or_neg_one (n : ℕ) (z : (ReeField n)ˣ) :
    z^((q n-1)/2) = 1 ∨ z^((q n-1)/2) = -1 := by
  classical
  have hcard : Nat.card (ReeField n)ˣ = q n-1 := by
    letI := Fintype.ofFinite (ReeField n)
    rw [Nat.card_eq_fintype_card,Fintype.card_units,Fintype.card_eq_nat_card,reeField_card]
  have he : (q n-1)/2*2 = q n-1 := by
    have := q_mod_four n
    omega
  have hh : ((z : ReeField n)^((q n-1)/2))^2 = 1 := by
    rw [← pow_mul,he]
    exact congrArg Units.val (by simpa only [hcard] using (pow_card_eq_one' (x := z)))
  rcases sq_eq_one_iff.mp hh with hh | hh
  · exact Or.inl (Units.ext (by simpa only [Units.val_pow_eq_pow_val,Units.val_one] using hh))
  · exact Or.inr (Units.ext (by simpa only [Units.val_pow_eq_pow_val,Units.val_neg,Units.val_one] using hh))

theorem tame_hom_eq_one_of_square_and_neg_one (n : ℕ) {M : Type*} [Group M]
    (f : (ReeField n)ˣ →* M) (h2 : ∀ z, f z^2 = 1) (hm : f (-1) = 1)
    (z : (ReeField n)ˣ) : f z = 1 := by
  have hp : f z^((q n-1)/2) = 1 := by
    rcases tame_pow_half_eq_one_or_neg_one n z with h | h
    · rw [← map_pow,h,map_one]
    · rw [← map_pow,h,hm]
  obtain ⟨k,hk⟩ := tame_half_order_odd n
  rw [hk, pow_add, pow_mul, h2, one_pow, pow_one, one_mul] at hp
  exact hp

end Ree
