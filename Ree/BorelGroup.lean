/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.CoordinateBorelGroup

@[expose] public section

/-! The Ree Borel group. The group and scaling action reuse the coordinate
model of `Ree.WildGroup`. -/

namespace Ree
namespace ThreeGroup

variable {k : Type*} [CommRing k] {n : ℕ}

@[simp] theorem scale_A (t : k) (g : ThreeGroup n k) : (scale t g).A = t * g.A := rfl
@[simp] theorem scale_B (t : k) (g : ThreeGroup n k) :
    (scale t g).B = t ^ (h n + 1) * g.B := rfl
@[simp] theorem scale_C (t : k) (g : ThreeGroup n k) :
    (scale t g).C = t ^ (2 * h n + 1) * g.C := rfl

theorem scaleAut_central (t : kˣ) (c : k) :
    scaleAut t (central c : ThreeGroup n k) = central ((t : k) ^ (2 * h n + 1) * c) := by
  ext <;> simp [scaleAut, scale, central]

end ThreeGroup

noncomputable def tameAction (n : ℕ) :
    (ReeField n)ˣ →* MulAut (ThreeGroup n (ReeField n)) := ThreeGroup.scaleAction

abbrev BorelGroup (n : ℕ) := CoordinateBorelGroup n

instance borelGroup_finite (n : ℕ) : Finite (BorelGroup n) := by
  letI : Finite (ThreeGroup n (ReeField n)) :=
    Finite.of_equiv (ReeField n × ReeField n × ReeField n) ThreeGroup.equivProd.symm
  exact Finite.of_equiv (ThreeGroup n (ReeField n) × (ReeField n)ˣ)
    SemidirectProduct.equivProd.symm

theorem borelGroup_card (n : ℕ) : Nat.card (BorelGroup n) = borelOrder n :=
  CoordinateBorelGroup.card n

noncomputable def borelWild (n : ℕ) : ThreeGroup n (ReeField n) →* BorelGroup n :=
  SemidirectProduct.inl

noncomputable def borelTame (n : ℕ) : (ReeField n)ˣ →* BorelGroup n :=
  SemidirectProduct.inr

theorem borel_tame_conjugation (n : ℕ) (η : (ReeField n)ˣ)
    (g : ThreeGroup n (ReeField n)) :
    borelTame n η * borelWild n g * (borelTame n η)⁻¹ =
      borelWild n (ThreeGroup.scaleAut η g) := by
  change SemidirectProduct.inr η * SemidirectProduct.inl g *
    (SemidirectProduct.inr η : BorelGroup n)⁻¹ = _
  rw [← map_inv, ← SemidirectProduct.inl_aut]
  rfl

theorem centralWeight_bijective (n : ℕ) :
    Function.Bijective (fun t : (ReeField n)ˣ => t ^ (2 * h n + 1)) := by
  classical
  letI := Fintype.ofFinite (ReeField n)
  have hcard : Nat.card (ReeField n)ˣ = q n - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units, Fintype.card_eq_nat_card, reeField_card]
  have hcop : Nat.Coprime (2 * h n + 1) (Nat.card (ReeField n)ˣ) := by
    rw [hcard]
    exact coprime_two_h_add_one n
  exact (powCoprime hcop.symm).bijective

end Ree
