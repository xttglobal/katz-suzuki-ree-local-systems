/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.TwoGroup

/-! Equivariance identities for the explicit two-stage additive tower.
These are polynomial identities; extension degrees and local ramification
are separate statements and are.
-/

namespace Suzuki

variable {k : Type*} [CommRing k] [CharP k 2]

theorem first_equation_translate (n : ℕ) (R a : k) (ha : a ^ q n = a) :
    (R + a) ^ q n + (R + a) = R ^ q n + R := by
  rw [add_pow_q, ha]
  simp [add_assoc, add_left_comm, add_comm, CharTwo.add_cancel_left]

theorem second_equation_translate (n : ℕ) (R Z s a b : k)
    (hR : R ^ q n + R = s) (hZ : Z ^ q n + Z = R ^ h n * s)
    (ha : a ^ q n = a) (hb : b ^ q n = b) :
    (Z + a ^ h n * R + b) ^ q n + (Z + a ^ h n * R + b) =
      (R + a) ^ h n * s := by
  have hah : (a ^ h n) ^ q n = a ^ h n := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, ha]
  rw [add_pow_q, add_pow_q, mul_pow, hah, hb]
  calc
    _ = (Z ^ q n + Z) + a ^ h n * (R ^ q n + R) + (b + b) := by ring
    _ = R ^ h n * s + a ^ h n * s := by rw [hZ, hR, CharTwo.add_self_eq_zero, add_zero]
    _ = (R + a) ^ h n * s := by rw [add_pow_h, add_mul]

/-- A point of the equations, rather than a group supplied abstractly. -/
structure TowerPoint (n : ℕ) (k : Type*) [CommRing k] (s : k) where
  R : k
  Z : k
  first : R ^ q n + R = s
  second : Z ^ q n + Z = R ^ h n * s

namespace TowerPoint

variable {n : ℕ} {s : k}

omit [CharP k 2] in
@[ext] theorem ext {x y : TowerPoint n k s} (hR : x.R = y.R) (hZ : x.Z = y.Z) : x = y := by
  cases x; cases y; cases hR; cases hZ; rfl

def translate (a b : k) (ha : a ^ q n = a) (hb : b ^ q n = b)
    (x : TowerPoint n k s) : TowerPoint n k s where
  R := x.R + a
  Z := x.Z + a ^ h n * x.R + b
  first := (first_equation_translate n x.R a ha).trans x.first
  second := second_equation_translate n x.R x.Z s a b x.first x.second ha hb

end TowerPoint

theorem field_pow_q (n : ℕ) (a : SuzukiField n) : a ^ q n = a := by
  letI := Fintype.ofFinite (SuzukiField n)
  have hc : Fintype.card (SuzukiField n) = q n := by
    rw [Fintype.card_eq_nat_card, field_card]
  rw [← hc]
  exact FiniteField.pow_card a

variable {n : ℕ} [Algebra (SuzukiField n) k]

omit [CharP k 2] in
theorem mapped_field_pow_q (a : SuzukiField n) :
    (algebraMap (SuzukiField n) k a) ^ q n = algebraMap (SuzukiField n) k a := by
  rw [← map_pow, field_pow_q]

namespace TowerPoint

variable {s : k}

/-- The Suzuki 2-group acts on the tower over any coefficient algebra. -/
noncomputable instance : MulAction (TwoGroup n (SuzukiField n)) (TowerPoint n k s) where
  smul g x := translate (algebraMap _ _ g.a) (algebraMap _ _ g.b)
    (mapped_field_pow_q g.a) (mapped_field_pow_q g.b) x
  one_smul x := by
    change translate (algebraMap _ _ 0) (algebraMap _ _ 0) _ _ x = x
    ext <;> simp [translate, zero_pow (h_pos n).ne']
  mul_smul g f x := by
    change translate (algebraMap _ _ (g * f).a) (algebraMap _ _ (g * f).b) _ _ x =
      translate (algebraMap _ _ g.a) (algebraMap _ _ g.b) _ _
        (translate (algebraMap _ _ f.a) (algebraMap _ _ f.b) _ _ x)
    ext <;> simp [translate, add_pow_h, add_mul, mul_add] <;> ring

theorem action_free [Nontrivial k] (g : TwoGroup n (SuzukiField n))
    (x : TowerPoint n k s) (hx : g • x = x) : g = 1 := by
  have hR := congrArg TowerPoint.R hx
  have hZ := congrArg TowerPoint.Z hx
  change x.R + algebraMap _ k g.a = x.R at hR
  have ha : g.a = 0 := by
    apply (algebraMap (SuzukiField n) k).injective
    simpa using add_left_cancel (show x.R + algebraMap _ k g.a = x.R + 0 by simpa using hR)
  change x.Z + (algebraMap _ k g.a) ^ h n * x.R + algebraMap _ k g.b = x.Z at hZ
  have hb : g.b = 0 := by
    apply (algebraMap (SuzukiField n) k).injective
    simpa [ha, zero_pow (h_pos n).ne'] using hZ
  ext <;> assumption

end TowerPoint
end Suzuki
