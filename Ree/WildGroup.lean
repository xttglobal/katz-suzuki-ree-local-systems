/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.Parameters
public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.GroupTheory.SemidirectProduct

@[expose] public section

/-! # The Ree wild group `P`, its centre and its abelian normal subgroup `Q`

The coordinate tower used in the Ree local calculation is

    R^q - R = S,   U^q - U = R^h S,   V^q - V = R^(2h) S,

and the standard Ree wild coordinate transformations are

    (R, U, V) ↦ (R + A, U + A^h R + B, V + 2 A^h U + A^(2h) R + C).

[The paper, §1; Supplement D, §4; Eid–Duursma §4.]

`ThreeGroup n k` is the group of those transformations, in the composition
convention for points: composing the transformation labelled `x` after the one
labelled `y` is the transformation labelled `x * y`.  The group law holds over
every commutative ring of characteristic three; only the Frobenius additivity
`(x+y)^h = x^h + y^h` and the oddness of `h = 3^n` are used.

Proved here, all unconditionally:

* `ThreeGroup` is a group of order `q^3` over a field of order `q`;
* `Q = {(0, B, C)}` is abelian and normal, and is the kernel of
  the projection onto the `A`-coordinate;
* conjugation by any element acts on `Q` by `(0, B, C) ↦ (0, B, C + 2 A^h B)`,
  where `A` is the conjugating element's first coordinate — the translation that
  produces the corrected chart character of `Ree.ChartCharacter`;
* the centre is exactly `Z = {(0, 0, C)}` (over a domain in which the
  `h`-th power map is not the identity).

This module constructs a group model. Identifying it with field automorphisms
requires reversing composition, as done in `Ree.LaurentBorelGroup`. It does not
identify the Fourier sheaf or the Gross cover.
-/

namespace Ree

variable {k : Type*} [CommRing k] [CharP k 3]

/-- Frobenius additivity at the `h`-th power. -/
theorem add_pow_h (n : ℕ) (x y : k) : (x + y) ^ h n = x ^ h n + y ^ h n :=
  (iterateFrobenius k 3 n).map_add x y

/-- Frobenius additivity at the `q`-th power. -/
theorem add_pow_q (n : ℕ) (x y : k) : (x + y) ^ q n = x ^ q n + y ^ q n :=
  (iterateFrobenius k 3 (2 * n + 1)).map_add x y

omit [CharP k 3] in
theorem pow_two_h (n : ℕ) (x : k) : x ^ (2 * h n) = (x ^ h n) ^ 2 := by
  rw [two_mul, pow_add, sq]

/-- `h = 3^n` is odd, so `(-x)^h = -x^h`. -/
theorem odd_h (n : ℕ) : Odd (h n) := Odd.pow (by decide)

omit [CharP k 3] in
theorem neg_pow_h (n : ℕ) (x : k) : (-x) ^ h n = -x ^ h n := (odd_h n).neg_pow x

omit [CharP k 3] in
@[simp] theorem zero_pow_h (n : ℕ) : (0 : k) ^ h n = 0 := zero_pow (h_pos n).ne'

omit [CharP k 3] in
@[simp] theorem zero_pow_two_h (n : ℕ) : (0 : k) ^ (2 * h n) = 0 :=
  zero_pow (by have := h_pos n; omega)

/-- The Ree wild group: the transformations of the degree-`q^3` local tower. -/
@[ext]
structure ThreeGroup (n : ℕ) (k : Type*) where
  /-- the translation of `R`. -/
  A : k
  /-- the translation of `U`. -/
  B : k
  /-- the translation of `V`. -/
  C : k

namespace ThreeGroup

variable {n : ℕ}

instance : One (ThreeGroup n k) := ⟨⟨0, 0, 0⟩⟩
instance : Mul (ThreeGroup n k) := ⟨fun x y =>
  ⟨x.A + y.A, x.B + y.B + x.A ^ h n * y.A,
    x.C + y.C + 2 * x.A ^ h n * y.B + x.A ^ (2 * h n) * y.A⟩⟩
instance : Inv (ThreeGroup n k) := ⟨fun x =>
  ⟨-x.A, -x.B + x.A ^ (h n + 1),
    -x.C + 2 * x.A ^ h n * x.B - x.A ^ (2 * h n + 1)⟩⟩

omit [CharP k 3] in
@[simp] theorem one_A : (1 : ThreeGroup n k).A = 0 := rfl
omit [CharP k 3] in
@[simp] theorem one_B : (1 : ThreeGroup n k).B = 0 := rfl
omit [CharP k 3] in
@[simp] theorem one_C : (1 : ThreeGroup n k).C = 0 := rfl
omit [CharP k 3] in
@[simp] theorem mul_A (x y : ThreeGroup n k) : (x * y).A = x.A + y.A := rfl
omit [CharP k 3] in
@[simp] theorem mul_B (x y : ThreeGroup n k) :
    (x * y).B = x.B + y.B + x.A ^ h n * y.A := rfl
omit [CharP k 3] in
@[simp] theorem mul_C (x y : ThreeGroup n k) :
    (x * y).C = x.C + y.C + 2 * x.A ^ h n * y.B + x.A ^ (2 * h n) * y.A := rfl
omit [CharP k 3] in
@[simp] theorem inv_A (x : ThreeGroup n k) : x⁻¹.A = -x.A := rfl
omit [CharP k 3] in
@[simp] theorem inv_B (x : ThreeGroup n k) : x⁻¹.B = -x.B + x.A ^ (h n + 1) := rfl
omit [CharP k 3] in
@[simp] theorem inv_C (x : ThreeGroup n k) :
    x⁻¹.C = -x.C + 2 * x.A ^ h n * x.B - x.A ^ (2 * h n + 1) := rfl

instance : Group (ThreeGroup n k) where
  mul_assoc x y z := by
    ext <;>
      simp only [mul_A, mul_B, mul_C, pow_two_h, add_pow_h] <;> ring
  one_mul x := by
    ext <;> simp [zero_pow_h, zero_pow_two_h]
  mul_one x := by
    ext <;> simp
  inv_mul_cancel x := by
    ext <;>
      simp only [mul_A, mul_B, mul_C, inv_A, inv_B, inv_C, one_A, one_B, one_C,
        pow_two_h, pow_succ, neg_pow_h] <;> ring

/-- Underlying points, used to count the group without assuming a group order. -/
def equivProd : ThreeGroup n k ≃ k × k × k where
  toFun x := (x.A, x.B, x.C)
  invFun x := ⟨x.1, x.2.1, x.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

omit [CommRing k] [CharP k 3] in
theorem card : Nat.card (ThreeGroup n k) = Nat.card k ^ 3 := by
  rw [Nat.card_congr equivProd, Nat.card_prod, Nat.card_prod]
  ring

/-- The centre of the tower: translations of `V` alone. -/
def central (c : k) : ThreeGroup n k := ⟨0, 0, c⟩

omit [CharP k 3] in
@[simp] theorem central_A (c : k) : (central c : ThreeGroup n k).A = 0 := rfl
omit [CharP k 3] in
@[simp] theorem central_B (c : k) : (central c : ThreeGroup n k).B = 0 := rfl
omit [CharP k 3] in
@[simp] theorem central_C (c : k) : (central c : ThreeGroup n k).C = c := rfl

omit [CharP k 3] in
theorem central_mul (b c : k) :
    (central b : ThreeGroup n k) * central c = central (b + c) := by
  ext <;> simp [central, zero_pow_h, zero_pow_two_h]

/-- The projection of the wild group onto the translations of `R`. -/
def projA : ThreeGroup n k →* Multiplicative k where
  toFun x := Multiplicative.ofAdd x.A
  map_one' := rfl
  map_mul' _ _ := rfl

/-- **`Q = {(0, B, C)}`**, the normal kernel of `projA`. -/
def Qsub (n : ℕ) (k : Type*) [CommRing k] [CharP k 3] : Subgroup (ThreeGroup n k) :=
  (projA (n := n) (k := k)).ker

theorem mem_Qsub {x : ThreeGroup n k} : x ∈ Qsub n k ↔ x.A = 0 := by
  rw [Qsub, MonoidHom.mem_ker]
  constructor
  · intro hx
    exact congrArg Multiplicative.toAdd hx
  · intro hx
    show Multiplicative.ofAdd x.A = 1
    rw [hx]
    rfl

instance : (Qsub n k).Normal := (projA (n := n) (k := k)).normal_ker

omit [CharP k 3] in
/-- **`Q` is abelian.** -/
theorem Qsub_mul_comm {x y : ThreeGroup n k} (hx : x.A = 0) (hy : y.A = 0) :
    x * y = y * x := by
  ext <;> simp [hx, hy, zero_pow_h, zero_pow_two_h,
    add_comm]

omit [CharP k 3] in
/-- **The conjugation action on `Q`, in closed form.** Conjugating `(0, B, C)`
by any element whose first coordinate is `A` gives `(0, B, C + 2 A^h B)`. This
is the translation of the chart character: the chart labelled by `R + A₀` is
trivialized by `V_{A₀} = V + 2 A₀^h U + A₀^(2h) R`, and its `Q`-character is
the base chart's character composed with this map. [Supplement D, §4] -/
theorem conj_of_mem_Qsub (g : ThreeGroup n k) {x : ThreeGroup n k} (hx : x.A = 0) :
    g * x * g⁻¹ = ⟨0, x.B, x.C + 2 * g.A ^ h n * x.B⟩ := by
  ext <;>
    simp only [mul_A, mul_B, mul_C, inv_A, inv_B, inv_C, hx, pow_two_h, pow_succ,
      add_zero, mul_zero] <;> ring

omit [CharP k 3] in
/-- Conjugation keeps `Q` inside `Q`, explicitly. -/
theorem conj_mem_Qsub (g : ThreeGroup n k) {x : ThreeGroup n k} (hx : x.A = 0) :
    (g * x * g⁻¹).A = 0 := by rw [conj_of_mem_Qsub g hx]

section Centre

variable [IsDomain k]

/-- **The centre of the Ree wild group is `Z = {(0, 0, C)}`.** The hypothesis is
that the `h`-th power map is not the identity; it is retained explicitly here. -/
theorem mem_center_iff (hfrob : ∃ t : k, t ^ h n ≠ t) (x : ThreeGroup n k) :
    x ∈ Subgroup.center (ThreeGroup n k) ↔ x.A = 0 ∧ x.B = 0 := by
  constructor
  · intro hx
    have hcomm : ∀ y : ThreeGroup n k, x * y = y * x := fun y =>
      (Subgroup.mem_center_iff.mp hx y).symm
    -- commuting with the wild translations forces `A = 0`
    have hA : x.A = 0 := by
      obtain ⟨t, ht⟩ := hfrob
      have h1 := congrArg ThreeGroup.B (hcomm ⟨1, 0, 0⟩)
      have h2 := congrArg ThreeGroup.B (hcomm ⟨t, 0, 0⟩)
      simp only [mul_B, one_pow, mul_one, add_zero, zero_add] at h1 h2
      have hxa : x.A ^ h n = x.A := by linear_combination h1
      have : x.A * (t - t ^ h n) = 0 := by linear_combination h2 - t * hxa
      rcases mul_eq_zero.mp this with hz | hz
      · exact hz
      · exact absurd (by linear_combination -hz) ht
    refine ⟨hA, ?_⟩
    have h3 := congrArg ThreeGroup.C (hcomm ⟨1, 0, 0⟩)
    simp only [mul_C, hA, one_pow, mul_one, mul_zero, add_zero, zero_add,
      zero_pow_h, zero_pow_two_h] at h3
    have h2ne : (2 : k) ≠ 0 := by
      intro hcon
      have hc : ((2 : ℕ) : k) = 0 := by exact_mod_cast hcon
      have := (CharP.cast_eq_zero_iff k 3 2).mp hc
      omega
    have hB2 : (2 : k) * x.B = 0 := by linear_combination -h3
    rcases mul_eq_zero.mp hB2 with hz | hz
    · exact absurd hz h2ne
    · exact hz
  · rintro ⟨hA, hB⟩
    rw [Subgroup.mem_center_iff]
    intro y
    ext <;> simp [hA, hB, add_comm]

end Centre

end ThreeGroup

/-- The field of order `q = 3^(2n+1)`, as a splitting field. -/
abbrev ReeField (n : ℕ) := GaloisField 3 (2 * n + 1)

theorem reeField_card (n : ℕ) : Nat.card (ReeField n) = q n :=
  GaloisField.card 3 (2 * n + 1) (by omega)

/-- **The Ree wild group has order `q^3`.** -/
theorem threeGroup_card (n : ℕ) : Nat.card (ThreeGroup n (ReeField n)) = q n ^ 3 := by
  rw [ThreeGroup.card, reeField_card]

end Ree
