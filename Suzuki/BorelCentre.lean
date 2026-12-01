/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Suzuki.BorelGroup
public import Mathlib.FieldTheory.Finite.Basic

@[expose] public section

/-! The centre of the local tower's Suzuki 2-group inside the Borel group.

Everything here is finite-group and finite-field arithmetic: the centre as a
homomorphism from the additive group of `𝔽_q`, the conjugation action of the
Borel group on it, and the fact that the tame torus acts transitively on the
nonzero central elements, because `t ↦ t^(h+1)` is a bijection of `𝔽_q^*`.

These are the inputs to the character computation in
`BorelCharacterTheory.lean`, which is ledger row 19.
-/

namespace Suzuki

section Central

variable {k : Type*} [CommRing k] [CharP k 2]

/-- The centre of the Suzuki 2-group as a homomorphism from the additive group
of coefficients. -/
def twoGroupCentral (n : ℕ) (k : Type*) [CommRing k] [CharP k 2] :
    Multiplicative k →* TwoGroup n k where
  toFun b := TwoGroup.central (Multiplicative.toAdd b)
  map_one' := by ext <;> simp [TwoGroup.central]
  map_mul' b b' := by ext <;> simp [TwoGroup.central, zero_pow (h_pos n).ne']

@[simp] theorem twoGroupCentral_apply (n : ℕ) (b : Multiplicative k) :
    twoGroupCentral n k b = TwoGroup.central (Multiplicative.toAdd b) := rfl

theorem twoGroupCentral_injective (n : ℕ) :
    Function.Injective (twoGroupCentral n k) := by
  intro b b' hbb
  have : (TwoGroup.central (Multiplicative.toAdd b) : TwoGroup n k).b =
      (TwoGroup.central (Multiplicative.toAdd b') : TwoGroup n k).b := congrArg TwoGroup.b hbb
  exact Multiplicative.toAdd.injective this

theorem twoGroupCentral_inv (n : ℕ) (b : Multiplicative k) :
    (twoGroupCentral n k b)⁻¹ = twoGroupCentral n k b := by
  ext <;> simp [twoGroupCentral, TwoGroup.central, zero_pow (h_pos n).ne']

end Central

variable {n : ℕ}

/-- The centre of the wild part of the Borel group, as a homomorphism from the
additive group of `𝔽_q`. -/
noncomputable def borelCentre (n : ℕ) : Multiplicative (SuzukiField n) →* BorelGroup n :=
  (SemidirectProduct.inl).comp (twoGroupCentral n (SuzukiField n))

@[simp] theorem borelCentre_apply (b : Multiplicative (SuzukiField n)) :
    borelCentre n b =
      SemidirectProduct.inl (TwoGroup.central (Multiplicative.toAdd b)) := rfl

theorem borelCentre_injective : Function.Injective (borelCentre n) :=
  SemidirectProduct.inl_injective.comp (twoGroupCentral_injective n)

theorem borelCentre_inv (b : Multiplicative (SuzukiField n)) :
    (borelCentre n b)⁻¹ = borelCentre n b := by
  show (SemidirectProduct.inl (twoGroupCentral n (SuzukiField n) b))⁻¹ =
    SemidirectProduct.inl (twoGroupCentral n (SuzukiField n) b)
  rw [← map_inv, twoGroupCentral_inv]

theorem borelCentre_right (b : Multiplicative (SuzukiField n)) :
    (borelCentre n b).right = 1 := rfl

/-- Conjugation by the tame torus scales the centre by `t^(h+1)`. -/
theorem borelCentre_conj_inr (t : (SuzukiField n)ˣ) (b : Multiplicative (SuzukiField n)) :
    SemidirectProduct.inr t * borelCentre n b * (SemidirectProduct.inr t)⁻¹ =
      borelCentre n (Multiplicative.ofAdd
        ((t : SuzukiField n) ^ (h n + 1) * Multiplicative.toAdd b)) := by
  rw [borelCentre_apply, borelCentre_apply, ← map_inv,
    ← SemidirectProduct.inl_aut]
  congr 1
  exact TwoGroup.scaleAut_central t (Multiplicative.toAdd b)

/-- Conjugation by the wild part fixes the centre. -/
theorem borelCentre_conj_inl (x : TwoGroup n (SuzukiField n))
    (b : Multiplicative (SuzukiField n)) :
    SemidirectProduct.inl x * borelCentre n b * (SemidirectProduct.inl x)⁻¹ =
      borelCentre n b := by
  rw [borelCentre_apply, ← map_inv, ← map_mul, ← map_mul]
  congr 1
  rw [← TwoGroup.central_commutes, mul_assoc, mul_inv_cancel, mul_one]

/-- Every conjugate of a central element is central, with the label scaled by
`t^(h+1)` where `t` is the tame part. -/
theorem borelCentre_conj (g : BorelGroup n) (b : Multiplicative (SuzukiField n)) :
    g * borelCentre n b * g⁻¹ =
      borelCentre n (Multiplicative.ofAdd
        ((g.right : SuzukiField n) ^ (h n + 1) * Multiplicative.toAdd b)) := by
  have hstep :
      g * borelCentre n b * g⁻¹ =
        SemidirectProduct.inl g.left *
          (SemidirectProduct.inr g.right * borelCentre n b *
            (SemidirectProduct.inr g.right)⁻¹) * (SemidirectProduct.inl g.left)⁻¹ := by
    conv_lhs => rw [← SemidirectProduct.inl_left_mul_inr_right g]
    group
  rw [hstep, borelCentre_conj_inr, borelCentre_conj_inl]

/-- The exponent identity behind the inverse of `t ↦ t^(h+1)` on `𝔽_q^*`:
`(h+1)·2(h-1) = q-2` and `(q-2)^2 = (q-1)(q-3)+1`. -/
theorem tame_exponent_identity (hn : 1 ≤ n) :
    2 * (h n - 1) * (q n - 2) * (h n + 1) = (q n - 1) * (q n - 3) + 1 := by
  have hq : q n = 2 * h n ^ 2 := q_eq n
  have hh : 2 ≤ h n := h_ge_two hn
  obtain ⟨m, hm⟩ : ∃ m, h n = m + 1 := ⟨h n - 1, by omega⟩
  have hm1 : 1 ≤ m := by omega
  have hQ : q n = 2 * (m + 1) ^ 2 := by rw [hq, hm]
  obtain ⟨A, hA⟩ : ∃ A : ℕ, A = 2 * m ^ 2 + 4 * m := ⟨_, rfl⟩
  have hQA : q n = A + 2 := by rw [hQ, hA]; ring
  have hmA : 2 * m * (m + 2) = A := by rw [hA]; ring
  have hA1 : 1 ≤ A := by rw [hA]; nlinarith
  have e1 : h n - 1 = m := by omega
  have e2 : h n + 1 = m + 2 := by omega
  have e3 : q n - 2 = A := by omega
  have e4 : q n - 1 = A + 1 := by omega
  have e5 : q n - 3 = A - 1 := by omega
  rw [e1, e2, e3, e4, e5]
  have key : (A + 1) * (A - 1) + 1 = A * A := by
    obtain ⟨B, rfl⟩ : ∃ B, A = B + 1 := ⟨A - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    ring
  rw [key, ← hmA]
  ring

theorem suzukiField_pow_card_sub_one (b : SuzukiField n) (hb : b ≠ 0) :
    b ^ (q n - 1) = 1 := by
  letI := Fintype.ofFinite (SuzukiField n)
  have hc : Fintype.card (SuzukiField n) = q n := by
    rw [← Nat.card_eq_fintype_card]; exact field_card n
  rw [← hc]
  exact FiniteField.pow_card_sub_one_eq_one b hb

/-- `b ↦ b ^ (2(h-1)(q-2))` is a two-sided inverse of `t ↦ t^(h+1)`. -/
theorem pow_tame_exponent (hn : 1 ≤ n) (b : SuzukiField n) (hb : b ≠ 0) :
    (b ^ (2 * (h n - 1) * (q n - 2))) ^ (h n + 1) = b := by
  rw [← pow_mul, tame_exponent_identity hn, pow_add, pow_mul, pow_one,
    suzukiField_pow_card_sub_one b hb, one_pow, one_mul]

/-- `t ↦ t^(h+1)` is surjective on `𝔽_q^*`. -/
theorem exists_tame_pow (hn : 1 ≤ n) (b : SuzukiField n) (hb : b ≠ 0) :
    ∃ t : SuzukiField n, t ≠ 0 ∧ t ^ (h n + 1) = b :=
  ⟨b ^ (2 * (h n - 1) * (q n - 2)), pow_ne_zero _ hb, pow_tame_exponent hn b hb⟩

/-- `t ↦ t^(h+1)` is injective on `𝔽_q^*`. -/
theorem tame_pow_eq_one (hn : 1 ≤ n) (t : SuzukiField n) (ht : t ≠ 0)
    (h1 : t ^ (h n + 1) = 1) : t = 1 :=
  calc t = (t ^ (2 * (h n - 1) * (q n - 2))) ^ (h n + 1) := (pow_tame_exponent hn t ht).symm
    _ = (t ^ (h n + 1)) ^ (2 * (h n - 1) * (q n - 2)) := by
        rw [← pow_mul, ← pow_mul]
        congr 1
        ring
    _ = 1 := by rw [h1, one_pow]

/-- The tame torus acts transitively on the nonzero central elements. -/
theorem borelCentre_conj_transitive (hn : 1 ≤ n) (b b' : SuzukiField n)
    (hb : b ≠ 0) (hb' : b' ≠ 0) :
    ∃ g : BorelGroup n,
      g * borelCentre n (Multiplicative.ofAdd b) * g⁻¹ =
        borelCentre n (Multiplicative.ofAdd b') := by
  obtain ⟨t, ht0, ht⟩ := exists_tame_pow (n := n) hn (b' * b⁻¹) (by
    exact mul_ne_zero hb' (inv_ne_zero hb))
  refine ⟨SemidirectProduct.inr (Units.mk0 t ht0), ?_⟩
  rw [borelCentre_conj]
  congr 2
  show (t : SuzukiField n) ^ (h n + 1) * b = b'
  rw [ht]
  field_simp

end Suzuki
