/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.BorelGroup
public import Ree.CharThree

@[expose] public section

/-! # Coordinates for the Kemper–Lübeck–Magaard wild matrices

The matrix parameters are (t,u,v)=(A^h,-B,C+A^h B). The multiplication
formula below matches the positive-root convention in KLM, p. 4.
-/

namespace Ree

noncomputable def reeTheta (n : ℕ) : ReeField n →+* ReeField n :=
  iterateFrobenius (ReeField n) 3 n

theorem reeTheta_apply (n : ℕ) (x : ReeField n) : reeTheta n x = x ^ h n := rfl

@[simp] theorem reeTheta_twice_cube (n : ℕ) (x : ReeField n) :
    (reeTheta n (reeTheta n x))^3 = x := by
  classical
  letI := Fintype.ofFinite (ReeField n)
  have hx : x ^ q n = x := by
    simpa only [Fintype.card_eq_nat_card, reeField_card] using FiniteField.pow_card x
  change ((x ^ h n) ^ h n)^3 = x
  rw [← pow_mul, ← pow_mul]
  convert hx using 1
  rw [q_eq]
  ring

/-- The exact change of coordinates, with an explicit inverse. -/
noncomputable def klmCoordinates (n : ℕ) :
    ThreeGroup n (ReeField n) ≃ (ReeField n × ReeField n × ReeField n) where
  toFun g := (reeTheta n g.A, -g.B, g.C + reeTheta n g.A * g.B)
  invFun p := ⟨(reeTheta n p.1)^3, -p.2.1, p.2.2 + p.1*p.2.1⟩
  left_inv g := by
    ext <;> simp
  right_inv p := by
    rcases p with ⟨t,u,v⟩
    simp [map_pow]

/-- Positive-root multiplication, in precisely the KLM parameter convention. -/
noncomputable def klmMul (n : ℕ) (x y : ReeField n × ReeField n × ReeField n) :=
  (x.1+y.1, x.2.1+y.2.1-x.1*(reeTheta n y.1)^3,
    x.2.2+y.2.2-x.1^2*(reeTheta n y.1)^3-y.1*x.2.1+
      x.1*(reeTheta n y.1)^3*y.1)

theorem klmCoordinates_mul (n : ℕ) (x y : ThreeGroup n (ReeField n)) :
    klmCoordinates n (x*y) = klmMul n (klmCoordinates n x) (klmCoordinates n y) := by
  apply Prod.ext
  · simp [klmCoordinates, klmMul, map_add]
  · apply Prod.ext
    · simp [klmCoordinates, klmMul]
      rw [← reeTheta_apply]
      ring
    · simp [klmCoordinates, klmMul, map_add, ThreeGroup.mul_C, two_eq_neg_one]
      simp only [← reeTheta_apply, pow_two_h]
      ring_nf
      simp [two_eq_neg_one, sub_eq_add_neg]

end Ree
