/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Suzuki.TwoGroup
public import Mathlib.GroupTheory.SemidirectProduct

@[expose] public section

/-! The tame action and the explicit semidirect product used in the
local cover. Its construction does not assert an identification with
geometric inertia or with a subgroup of the full Suzuki simple group.
-/

namespace Suzuki

namespace TwoGroup

variable {k : Type*} [CommRing k] {n : ℕ}

def scale (t : k) (g : TwoGroup n k) : TwoGroup n k := ⟨t * g.a, t ^ (h n + 1) * g.b⟩

theorem scale_one (g : TwoGroup n k) : scale 1 g = g := by ext <;> simp [scale]

theorem scale_scale (t u : k) (g : TwoGroup n k) : scale t (scale u g) = scale (t * u) g := by
  ext <;> simp only [scale, mul_pow] <;> ring

theorem scale_mul (t : k) (g f : TwoGroup n k) : scale t (g * f) = scale t g * scale t f := by
  ext <;> simp only [scale, mul_a, mul_b, mul_pow, pow_succ] <;> ring

def scaleAut (t : kˣ) : MulAut (TwoGroup n k) where
  toFun := scale (t : k)
  invFun := scale (↑t⁻¹ : k)
  left_inv g := by rw [scale_scale]; simpa using scale_one g
  right_inv g := by rw [scale_scale]; simpa using scale_one g
  map_mul' := scale_mul (t : k)

theorem scaleAut_a (t : kˣ) (g : TwoGroup n k) : (scaleAut t g).a = (t : k) * g.a := rfl

theorem scaleAut_b (t : kˣ) (g : TwoGroup n k) : (scaleAut t g).b = (t : k) ^ (h n + 1) * g.b := rfl

def scaleAction : kˣ →* MulAut (TwoGroup n k) where
  toFun := scaleAut
  map_one' := by ext g <;> simp [scaleAut, scale]
  map_mul' t u := by
    apply MulEquiv.ext
    intro g
    change scale ((t * u : kˣ) : k) g = scale (t : k) (scale (u : k) g)
    exact (scale_scale _ _ _).symm

theorem scaleAut_central (t : kˣ) (b : k) : scaleAut t (central b : TwoGroup n k) = central ((t : k) ^ (h n + 1) * b) := by
  ext <;> simp [scaleAut, scale, central]

end TwoGroup

noncomputable def tameTwoGroupAction (n : ℕ) : (SuzukiField n)ˣ →* MulAut (TwoGroup n (SuzukiField n)) :=
  TwoGroup.scaleAction

abbrev BorelGroup (n : ℕ) := TwoGroup n (SuzukiField n) ⋊[tameTwoGroupAction n] (SuzukiField n)ˣ

instance borelGroup_finite (n : ℕ) : Finite (BorelGroup n) := by
  letI : Finite (TwoGroup n (SuzukiField n)) := Finite.of_equiv (SuzukiField n × SuzukiField n) TwoGroup.equivProd.symm
  exact Finite.of_equiv (TwoGroup n (SuzukiField n) × (SuzukiField n)ˣ) SemidirectProduct.equivProd.symm

theorem borelGroup_card (n : ℕ) : Nat.card (BorelGroup n) = q n ^ 2 * (q n - 1) := by
  classical
  rw [Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod, twoGroup_card]
  congr 1
  letI := Fintype.ofFinite (SuzukiField n)
  rw [Nat.card_eq_fintype_card, Fintype.card_units, Fintype.card_eq_nat_card, field_card]

noncomputable def borelWild (n : ℕ) : TwoGroup n (SuzukiField n) →* BorelGroup n := SemidirectProduct.inl

noncomputable def borelTame (n : ℕ) : (SuzukiField n)ˣ →* BorelGroup n := SemidirectProduct.inr

theorem borel_tame_conjugation (n : ℕ) (η : (SuzukiField n)ˣ) (g : TwoGroup n (SuzukiField n)) :
    borelTame n η * borelWild n g * (borelTame n η)⁻¹ = borelWild n (TwoGroup.scaleAut η g) := by
  change SemidirectProduct.inr η * SemidirectProduct.inl g * (SemidirectProduct.inr η : BorelGroup n)⁻¹ = _
  rw [← map_inv, ← SemidirectProduct.inl_aut]
  rfl

end Suzuki
