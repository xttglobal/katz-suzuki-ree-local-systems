/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.WildGroup
public import Ree.TowerCoordinateAction

@[expose] public section

/-! The explicit wild-by-tame semidirect product and its action on coordinate
points. The formulas are classical (Eid–Duursma, arXiv:1311.1999v1, Lemma 7.1;
that source credits Tits and Wilson for the Borel action). -/

namespace Ree

namespace ThreeGroup

variable {k : Type*} [CommRing k] {n : ℕ}

def scale (t : k) (g : ThreeGroup n k) : ThreeGroup n k :=
  ⟨t * g.A, t ^ (h n + 1) * g.B, t ^ (2 * h n + 1) * g.C⟩

theorem scale_one (g : ThreeGroup n k) : scale 1 g = g := by
  ext <;> simp [scale]

theorem scale_scale (t u : k) (g : ThreeGroup n k) :
    scale t (scale u g) = scale (t * u) g := by
  ext <;> simp only [scale, mul_pow] <;> ring

theorem scale_mul (t : k) (g f : ThreeGroup n k) :
    scale t (g * f) = scale t g * scale t f := by
  ext <;> simp only [scale, mul_A, mul_B, mul_C, mul_pow, pow_succ, pow_two_h] <;> ring

def scaleAut (t : kˣ) : MulAut (ThreeGroup n k) where
  toFun := scale (t : k)
  invFun := scale (↑t⁻¹ : k)
  left_inv g := by rw [scale_scale]; simpa using scale_one g
  right_inv g := by rw [scale_scale]; simpa using scale_one g
  map_mul' := scale_mul (t : k)

def scaleAction : kˣ →* MulAut (ThreeGroup n k) where
  toFun := scaleAut
  map_one' := by ext g <;> simp [scaleAut, scale]
  map_mul' t u := by
    apply MulEquiv.ext
    intro g
    change scale ((t * u : kˣ) : k) g = scale (t : k) (scale (u : k) g)
    exact (scale_scale _ _ _).symm

end ThreeGroup

abbrev CoordinateBorelGroup (n : ℕ) :=
  ThreeGroup n (ReeField n) ⋊[ThreeGroup.scaleAction] (ReeField n)ˣ

namespace CoordinateBorelGroup

theorem card (n : ℕ) : Nat.card (CoordinateBorelGroup n) = q n ^ 3 * (q n - 1) := by
  classical
  rw [Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod, threeGroup_card]
  congr 1
  letI := Fintype.ofFinite (ReeField n)
  rw [Nat.card_eq_fintype_card, Fintype.card_units, Fintype.card_eq_nat_card, reeField_card]

variable {n : ℕ}

theorem mul_A (g f : CoordinateBorelGroup n) :
    (g * f).left.A = g.left.A + g.right.val * f.left.A := rfl

theorem mul_B (g f : CoordinateBorelGroup n) :
    (g * f).left.B = g.left.B + g.right.val ^ (h n + 1) * f.left.B +
      g.left.A ^ h n * (g.right.val * f.left.A) := rfl

theorem mul_C (g f : CoordinateBorelGroup n) :
    (g * f).left.C = g.left.C + g.right.val ^ (2 * h n + 1) * f.left.C +
      2 * g.left.A ^ h n * (g.right.val ^ (h n + 1) * f.left.B) +
      g.left.A ^ (2 * h n) * (g.right.val * f.left.A) := rfl

open CoordinateChange

variable {K : Type*} [Field K]

noncomputable def action (c : ReeField n →+* K) (g : CoordinateBorelGroup n) (x : Coordinates K) :
    Coordinates K :=
  wild n (c g.left.A) (c g.left.B) (c g.left.C) (tame n (c g.right.val) x)

theorem action_one (c : ReeField n →+* K) (x : Coordinates K) : action c 1 x = x := by
  ext <;> simp [action, wild, tame]

theorem action_mul [CharP K 3] (c : ReeField n →+* K)
    (g f : CoordinateBorelGroup n) (x : Coordinates K) :
    action c (g * f) x = action c g (action c f x) := by
  ext <;>
    simp only [action, wild, tame, mul_A, mul_B, mul_C, SemidirectProduct.mul_right,
      Units.val_mul, map_add, map_mul, map_pow, map_ofNat, mul_pow, pow_two_h,
      add_pow_h, pow_succ] <;> ring

theorem map_action (c : ReeField n →+* K) (f : K →+* K) (hf : ∀ a, f (c a) = c a)
    (g : CoordinateBorelGroup n) (x : Coordinates K) :
    map f (action c g x) = action c g (map f x) := by
  ext <;> simp only [map, action, wild, tame, map_add, map_mul, map_pow, map_ofNat, hf]

end CoordinateBorelGroup
end Ree
