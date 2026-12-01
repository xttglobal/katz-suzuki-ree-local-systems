/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.WittCoordinates
import Mathlib.GroupTheory.QuotientGroup.Defs

/-! The Suzuki Witt phase and its Artin--Schreier--Witt class.

In particular, the scalar telescoping identity of Supplement C1, §6, is
proved with an explicit coboundary, uniformly in n.
-/

namespace Suzuki

variable {k : Type*} [CommRing k] [CharP k 2]

/-- The second coordinate of the source's Witt polynomial, written in factored form. -/
def quadraticSecond (n : ℕ) (y : k) : k := y * frobeniusSum n (y ^ 2)

omit [CharP k 2] in
theorem quadraticSecond_eq_sum (n : ℕ) (y : k) :
    quadraticSecond n y = ∑ j ∈ Finset.range n, y ^ (1 + 2 ^ (j + 1)) := by
  simp only [quadraticSecond, frobeniusSum, Finset.mul_sum, pow_add, pow_one]
  congr 1
  ext j
  rw [← pow_mul, Nat.mul_comm 2]

/-- `Q_n(y) = [y, sum_(j=1)^n y^(1+2^j)]` in the truncated Witt ring. -/
def Q (n : ℕ) (y : k) : W₂ k := W₂.pair y (quadraticSecond n y)

omit [CharP k 2] in
theorem Q_coordinates (n : ℕ) (y : k) :
    (Q n y).coeff 0 = y ∧
      (Q n y).coeff 1 = ∑ j ∈ Finset.range n, y ^ (1 + 2 ^ (j + 1)) := by
  exact ⟨rfl, quadraticSecond_eq_sum n y⟩

theorem quadraticSecond_add (n : ℕ) (u t : k) :
    quadraticSecond n (u + t) = quadraticSecond n u + quadraticSecond n t +
      u * frobeniusSum n (t ^ 2) + t * frobeniusSum n (u ^ 2) := by
  simp only [quadraticSecond, CharTwo.add_sq, frobeniusSum_add]
  ring

/-- Exact Witt polarization, including the carry term `u*t`. -/
theorem Q_polarization (n : ℕ) (u t : k) :
    Q n (u + t) = Q n u + Q n t +
      W₂.pair 0 (u * t + u * frobeniusSum n (t ^ 2) + t * frobeniusSum n (u ^ 2)) := by
  simp only [Q, W₂.pair_add_charTwo, add_zero, mul_zero]
  congr 1
  rw [quadraticSecond_add]
  simp [add_assoc, add_left_comm, add_comm, CharTwo.add_cancel_left]

theorem quadraticSecond_artinSchreier (n : ℕ) (r : k) :
    quadraticSecond n (r ^ 2 + r) =
      (r ^ 2 + r) * ((r ^ 2) ^ h n + r ^ 2) := by
  rw [quadraticSecond, CharTwo.add_sq, frobeniusSum_artinSchreier]
  rfl

/-- An explicit Witt coboundary witness for the uniform scalar reduction. -/
def scalarCorrection (n : ℕ) (r : k) : W₂ k := W₂.pair r (r ^ (h n + 1) + r ^ 2)

/-- The exact identity behind the scalar AS-Witt reduction; even the
coboundary is given explicitly. -/
theorem Q_artinSchreier_exact (n : ℕ) (r : k) :
    Q n (r ^ 2 + r) =
      W₂.pair 0 (r ^ (h n + 1) + r ^ (2 * h n + 1)) +
        W₂.artinSchreier (scalarCorrection n r) := by
  rw [Q, scalarCorrection, W₂.artinSchreier_pair, W₂.pair_add_charTwo,
    zero_add, zero_mul, add_zero, quadraticSecond_artinSchreier]
  congr 1
  simp only [pow_add, pow_one, pow_mul]
  ring_nf
  simp [CharTwo.two_eq_zero]

namespace W₂

/-- The additive cokernel of Frobenius minus identity on W₂. -/
abbrev ASClass (k : Type*) [CommRing k] [CharP k 2] :=
  W₂ k ⧸ (artinSchreier (k := k)).range

noncomputable def classMap : W₂ k →+ ASClass k :=
  QuotientAddGroup.mk' (artinSchreier (k := k)).range

theorem classMap_artinSchreier (x : W₂ k) : classMap (artinSchreier x) = 0 := by
  exact (QuotientAddGroup.eq_zero_iff (N := (artinSchreier (k := k)).range) _).mpr ⟨x, rfl⟩

theorem classMap_frobenius (x : W₂ k) : classMap (frobenius x) = classMap x := by
  have hx := classMap_artinSchreier x
  change classMap (frobenius x - x) = 0 at hx
  rw [map_sub] at hx
  exact sub_eq_zero.mp hx

/-- The ordinary AS phase embedded into the second Witt coordinate. -/
noncomputable def second : k →+ W₂ k where
  toFun := pair 0
  map_zero' := pair_zero
  map_add' x y := by simp [pair_add_charTwo]

noncomputable def secondClass : k →+ ASClass k := (classMap (k := k)).comp second

theorem secondClass_apply (x : k) : secondClass x = classMap (pair 0 x) := rfl

theorem secondClass_pow_two (x : k) : secondClass (x ^ 2) = secondClass x := by
  simpa [secondClass_apply] using classMap_frobenius (pair 0 x)

theorem secondClass_pow_two_pow (m : ℕ) (x : k) : secondClass (x ^ (2 ^ m)) = secondClass x := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, pow_mul, secondClass_pow_two, ih]

theorem secondClass_pow_h (n : ℕ) (x : k) : secondClass (x ^ h n) = secondClass x :=
  secondClass_pow_two_pow n x

theorem secondClass_pow_h_sq (n : ℕ) (x : k) : secondClass (x ^ (h n ^ 2)) = secondClass x := by
  rw [pow_two, pow_mul, secondClass_pow_h, secondClass_pow_h]

theorem secondClass_pow_q (n : ℕ) (x : k) : secondClass (x ^ q n) = secondClass x :=
  secondClass_pow_two_pow (2 * n + 1) x

theorem secondClass_add_self (x : k) : secondClass x + secondClass x = 0 := by
  rw [← map_add, CharTwo.add_self_eq_zero, map_zero]

/-- Over F₂, Witt Frobenius is the identity, so the AS-Witt quotient retains
the full length-two Witt group. This also checks that the quotient used in
the scalar calculation has not been replaced by a trivial target. -/
theorem artinSchreier_zmod_two (x : W₂ (ZMod 2)) : artinSchreier x = 0 := by
  change frobenius x - x = 0
  apply sub_eq_zero.mpr
  apply ext
  · change (frobeniusFun x).coeff 0 = _
    rw [frobeniusFun_coeff]
    exact ZMod.pow_card _
  · change (frobeniusFun x).coeff 1 = _
    rw [frobeniusFun_coeff]
    exact ZMod.pow_card _

theorem classMap_zmod_two_injective : Function.Injective (classMap (k := ZMod 2)) := by
  intro x y hxy
  have hz : classMap (x - y) = 0 := by rw [map_sub, hxy, sub_self]
  obtain ⟨w, hw⟩ :=
    (QuotientAddGroup.eq_zero_iff (N := (artinSchreier (k := ZMod 2)).range) _).mp hz
  rw [artinSchreier_zmod_two] at hw
  exact sub_eq_zero.mp hw.symm

theorem secondClass_one_zmod_two_ne_zero : secondClass (1 : ZMod 2) ≠ 0 := by
  intro he
  have hp : (pair 0 (1 : ZMod 2) : W₂ (ZMod 2)) = 0 :=
    classMap_zmod_two_injective (by simpa [secondClass_apply] using he)
  have hc := congrArg (TruncatedWittVector.coeff (1 : Fin 2)) hp
  simp at hc

end W₂

/-- Supplement C1, §6: the all-n scalar identity, in the AS-Witt quotient. -/
theorem Q_artinSchreier_class (n : ℕ) (r : k) :
    W₂.classMap (Q n (r ^ 2 + r)) =
      W₂.classMap (W₂.pair 0 (r ^ (h n + 1) + r ^ (2 * h n + 1))) := by
  rw [Q_artinSchreier_exact, map_add, W₂.classMap_artinSchreier, add_zero]

/-- Frobenius reduction of the scalar at the explicit approximate center. -/
theorem Q_recentered_class (n : ℕ) (x : k) :
    W₂.classMap (Q n (x ^ q n + x ^ (h n ^ 2))) =
      W₂.secondClass (x ^ (h n + 1) + x ^ (2 * h n + 1)) := by
  have hq : x ^ q n = (x ^ (h n ^ 2)) ^ 2 := by
    rw [← pow_mul, q_eq, Nat.mul_comm 2]
  rw [hq, Q_artinSchreier_class]
  change W₂.secondClass _ = _
  have hs (d : ℕ) : (x ^ (h n ^ 2)) ^ d = (x ^ d) ^ (h n ^ 2) := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
  rw [map_add, hs, hs, W₂.secondClass_pow_h_sq, W₂.secondClass_pow_h_sq, map_add]

end Suzuki
