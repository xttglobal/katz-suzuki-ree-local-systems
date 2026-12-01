/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.RingTheory.Henselian
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Tactic.Ring

@[expose] public section

/-! # The unique positive Lang correction

The map `x ↦ x^(p^r) - x` is bijective on the maximal ideal of a Henselian
local ring of characteristic `p`, when `p^r > 1`. Its inverse is additive,
linear for Frobenius-fixed scalars, and natural for local ring maps. This
supplies the uniqueness mechanism in the Suzuki/Ree completed-cover
coordinate correction. This is standard Hensel lifting, not a novelty
claim.
-/

namespace Ladic.PositiveLang

open Polynomial IsLocalRing

variable {R : Type*} [CommRing R]

/-- Hensel lifting at zero; no characteristic assumption is needed here. -/
theorem exists_root [HenselianLocalRing R] (q : ℕ) (hq : 1 < q)
    (b : R) (hb : residue R b = 0) :
    ∃ x : R, x ^ q - x = b ∧ residue R x = 0 := by
  let f : R[X] := X ^ q - (X + C b)
  have hm : f.Monic := monic_X_pow_sub (by
    rw [degree_X_add_C]
    exact_mod_cast hq)
  have hf : f.eval 0 ∈ maximalIdeal R := by
    rw [← residue_eq_zero_iff]
    simp [f, hb, show q ≠ 0 by omega]
  have hd : IsUnit (f.derivative.eval 0) := by
    simpa [f, derivative_pow, show q - 1 ≠ 0 by omega] using
      (isUnit_one : IsUnit (1 : R)).neg
  obtain ⟨x, hx, hx₀⟩ := HenselianLocalRing.is_henselian f hm 0 hf hd
  refine ⟨x, ?_, ?_⟩
  · have : x ^ q - (x + b) = 0 := by simpa [f, IsRoot] using hx
    exact sub_eq_iff_eq_add.mpr ((sub_eq_zero.mp this).trans (add_comm x b))
  · exact (residue_eq_zero_iff x).mpr (by simpa using hx₀)

theorem map_residue_zero [IsLocalRing R] {S : Type*} [CommRing S] [IsLocalRing S]
    (f : R →+* S) [IsLocalHom f]
    {b : R} (hb : residue R b = 0) : residue S (f b) = 0 := by
  rw [← ResidueField.map_residue, hb, map_zero]

section Uniqueness

variable [IsLocalRing R]

/-- A Frobenius-fixed element in the maximal ideal is zero. -/
theorem fixed_eq_zero (q : ℕ) (hq : 1 < q) {x : R}
    (hx : residue R x = 0) (he : x ^ q = x) : x = 0 := by
  have hu : IsUnit (x ^ (q - 1) - 1) := by
    apply (residue_ne_zero_iff_isUnit _).mp
    simp [hx, show q - 1 ≠ 0 by omega]
  apply hu.mul_left_eq_zero.mp
  rw [mul_sub, mul_one, ← pow_succ', Nat.sub_add_cancel (by omega), he, sub_self]

variable (p r : ℕ) [Fact p.Prime] [CharP R p]

/-- Equal Lang values and zero residues determine the same correction. -/
theorem root_unique (hq : 1 < p ^ r) {x y : R}
    (hx : residue R x = 0) (hy : residue R y = 0)
    (he : x ^ (p ^ r) - x = y ^ (p ^ r) - y) : x = y := by
  apply sub_eq_zero.mp
  apply fixed_eq_zero (p ^ r) hq
  · simp [hx, hy]
  · rw [sub_pow_char_pow]
    calc
      x ^ (p ^ r) - y ^ (p ^ r) =
          (x ^ (p ^ r) - x) - (y ^ (p ^ r) - y) + (x - y) := by ring
      _ = x - y := by rw [he, sub_self, zero_add]

end Uniqueness

section Corrections

variable (p r : ℕ) [HenselianLocalRing R]

/-- The chosen root is canonical by `root_unique`. -/
noncomputable def correction (hq : 1 < p ^ r) (b : R)
    (hb : residue R b = 0) : R := (exists_root (p ^ r) hq b hb).choose

theorem correction_equation (hq : 1 < p ^ r) (b : R) (hb : residue R b = 0) :
    correction p r hq b hb ^ (p ^ r) - correction p r hq b hb = b :=
  (exists_root (p ^ r) hq b hb).choose_spec.1

theorem correction_residue (hq : 1 < p ^ r) (b : R) (hb : residue R b = 0) :
    residue R (correction p r hq b hb) = 0 :=
  (exists_root (p ^ r) hq b hb).choose_spec.2

/-- The root and input differ by a unit factor, so all ideal bounds agree. -/
theorem correction_mem_ideal_iff (hq : 1 < p ^ r) (b : R)
    (hb : residue R b = 0) (I : Ideal R) :
    correction p r hq b hb ∈ I ↔ b ∈ I := by
  let x := correction p r hq b hb
  have hu : IsUnit (x ^ (p ^ r - 1) - 1) := by
    apply (residue_ne_zero_iff_isUnit _).mp
    rw [map_sub, map_pow, map_one, correction_residue]
    simp only [zero_pow (show p ^ r - 1 ≠ 0 by omega), zero_sub, neg_ne_zero]
    exact one_ne_zero
  have he : x * (x ^ (p ^ r - 1) - 1) = b := by
    rw [mul_sub, mul_one, ← pow_succ', Nat.sub_add_cancel (by omega)]
    exact correction_equation p r hq b hb
  obtain ⟨u, hu⟩ := hu
  have he' : x * (u : R) = b := by rw [hu]; exact he
  constructor
  · intro hx
    rw [← he']
    exact I.mul_mem_right _ hx
  · intro hbI
    have hh := I.mul_mem_right (↑u⁻¹ : R) hbI
    rw [← he'] at hh
    simpa [mul_assoc] using hh

variable [Fact p.Prime] [CharP R p]

theorem correction_eq (hq : 1 < p ^ r) (b : R) (hb : residue R b = 0)
    {x : R} (hx : residue R x = 0) (he : x ^ (p ^ r) - x = b) :
    correction p r hq b hb = x :=
  root_unique p r hq (correction_residue p r hq b hb) hx
    ((correction_equation p r hq b hb).trans he.symm)

theorem correction_zero (hq : 1 < p ^ r) :
    correction p r hq (0 : R) (map_zero _) = 0 := by
  apply correction_eq
  · exact map_zero _
  · rw [zero_pow (show p ^ r ≠ 0 by omega), sub_zero]

theorem correction_add (hq : 1 < p ^ r) (b c : R)
    (hb : residue R b = 0) (hc : residue R c = 0) :
    correction p r hq (b + c) (by simp [hb, hc]) =
      correction p r hq b hb + correction p r hq c hc := by
  apply correction_eq
  · simp only [map_add, correction_residue, zero_add]
  · rw [add_pow_char_pow]
    calc
      _ = (correction p r hq b hb ^ (p ^ r) - correction p r hq b hb) +
          (correction p r hq c hc ^ (p ^ r) - correction p r hq c hc) := by ring
      _ = b + c := by rw [correction_equation, correction_equation]

theorem correction_mul_fixed (hq : 1 < p ^ r) (a b : R)
    (ha : a ^ (p ^ r) = a) (hb : residue R b = 0) :
    correction p r hq (a * b) (by simp [hb]) = a * correction p r hq b hb := by
  apply correction_eq
  · simp only [map_mul, correction_residue, mul_zero]
  · rw [mul_pow, ha, ← mul_sub, correction_equation]

variable {S : Type*} [CommRing S] [HenselianLocalRing S] [CharP S p]

/-- Naturality supplies equivariance for local automorphisms. -/
theorem correction_map (hq : 1 < p ^ r) (f : R →+* S) [IsLocalHom f]
    (b : R) (hb : residue R b = 0) :
    correction p r hq (f b) (map_residue_zero f hb) = f (correction p r hq b hb) := by
  apply correction_eq
  · exact map_residue_zero f (correction_residue p r hq b hb)
  · rw [← map_pow, ← map_sub, correction_equation]

end Corrections

end Ladic.PositiveLang
