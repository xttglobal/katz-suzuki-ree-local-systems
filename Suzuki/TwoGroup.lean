/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Suzuki.Parameters
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.FieldTheory.Finite.GaloisField

@[expose] public noncomputable section

/-! The explicit Suzuki 2-group, with the composition convention of the
local tower: `(a,b) * (c,d) = (a+c,b+d+a^(2^n)*c)`.
The group laws hold over every commutative ring of characteristic two.
-/

namespace Suzuki

variable {k : Type*} [CommRing k] [CharP k 2]

theorem add_pow_h (n : ℕ) (a b : k) : (a + b) ^ h n = a ^ h n + b ^ h n :=
  (iterateFrobenius k 2 n).map_add a b

theorem add_pow_q (n : ℕ) (a b : k) : (a + b) ^ q n = a ^ q n + b ^ q n :=
  (iterateFrobenius k 2 (2 * n + 1)).map_add a b

@[ext]
structure TwoGroup (n : ℕ) (k : Type*) where
  a : k
  b : k

namespace TwoGroup

variable {n : ℕ}

instance : One (TwoGroup n k) := ⟨⟨0, 0⟩⟩
instance : Mul (TwoGroup n k) := ⟨fun x y => ⟨x.a + y.a, x.b + y.b + x.a ^ h n * y.a⟩⟩
instance : Inv (TwoGroup n k) := ⟨fun x => ⟨x.a, x.b + x.a ^ h n * x.a⟩⟩

omit [CharP k 2] in
@[simp] theorem one_a : (1 : TwoGroup n k).a = 0 := rfl
omit [CharP k 2] in
@[simp] theorem one_b : (1 : TwoGroup n k).b = 0 := rfl
omit [CharP k 2] in
@[simp] theorem mul_a (x y : TwoGroup n k) : (x * y).a = x.a + y.a := rfl
omit [CharP k 2] in
@[simp] theorem mul_b (x y : TwoGroup n k) :
    (x * y).b = x.b + y.b + x.a ^ h n * y.a := rfl
omit [CharP k 2] in
@[simp] theorem inv_a (x : TwoGroup n k) : x⁻¹.a = x.a := rfl
omit [CharP k 2] in
@[simp] theorem inv_b (x : TwoGroup n k) : x⁻¹.b = x.b + x.a ^ h n * x.a := rfl

instance : Group (TwoGroup n k) where
  mul_assoc x y z := by
    ext <;> simp only [mul_a, mul_b, add_pow_h] <;> ring
  one_mul x := by
    ext <;> simp [zero_pow (h_pos n).ne']
  mul_one x := by
    ext <;> simp
  inv_mul_cancel x := by
    ext <;> simp [CharTwo.add_self_eq_zero, CharTwo.add_cancel_left, add_comm]

/-- Underlying points, used to count the group without assuming a group order. -/
def equivProd : TwoGroup n k ≃ k × k where
  toFun x := (x.a, x.b)
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

omit [CommRing k] [CharP k 2] in
theorem card : Nat.card (TwoGroup n k) = Nat.card k ^ 2 := by
  rw [Nat.card_congr equivProd, Nat.card_prod, pow_two]

/-- The central copy of the additive coefficient ring. -/
def central (b : k) : TwoGroup n k := ⟨0, b⟩

omit [CharP k 2] in
theorem central_commutes (b : k) (x : TwoGroup n k) :
    central b * x = x * central b := by
  ext <;> simp [central, zero_pow (h_pos n).ne', add_comm]

theorem square (x : TwoGroup n k) : x * x = central (x.a ^ h n * x.a) := by
  ext <;> simp [central, CharTwo.add_self_eq_zero]

theorem exponent_four (x : TwoGroup n k) : x ^ 4 = 1 := by
  have hc (b : k) : (central b : TwoGroup n k) * central b = 1 := by
    ext <;> simp [central, CharTwo.add_self_eq_zero, zero_pow (h_pos n).ne']
  calc
    x ^ 4 = (x * x) * (x * x) := by simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    _ = central (x.a ^ h n * x.a) * central (x.a ^ h n * x.a) := by rw [square x]
    _ = 1 := hc _

/-- The group commutator determines the alternating pairing used in the
central-character calculation. -/
theorem commutator (x y : TwoGroup n k) :
    x * y * x⁻¹ * y⁻¹ = central (x.a ^ h n * y.a + y.a ^ h n * x.a) := by
  ext <;>
    simp [central, add_pow_h, add_mul, CharTwo.add_self_eq_zero,
      CharTwo.add_cancel_left, add_assoc, add_left_comm, add_comm]

end TwoGroup

/-- The finite field of order `2^(2*n+1)`, constructed as a splitting field. -/
abbrev SuzukiField (n : ℕ) := GaloisField 2 (2 * n + 1)

theorem field_card (n : ℕ) : Nat.card (SuzukiField n) = q n :=
  GaloisField.card 2 (2 * n + 1) (by omega)

theorem twoGroup_card (n : ℕ) : Nat.card (TwoGroup n (SuzukiField n)) = q n ^ 2 := by
  rw [TwoGroup.card, field_card]

end Suzuki
