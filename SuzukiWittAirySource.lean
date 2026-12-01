/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiPointedAffineStalks
import Mathlib.Algebra.Polynomial.BigOperators

/-! The original Suzuki Fourier sheaf as the Airy transform of a
polynomial Witt character. Katz's rank and local irreducibility statements
use the conductor of this input, not the degree of its first coordinate.
Alpöge–Katz–Navarro–O'Brien–Tiep, *Local systems and Suzuki groups*, §1. -/
noncomputable section
namespace Katz.WittAiry
open Suzuki Polynomial CategoryTheory AlgebraicGeometry Ladic
variable {k : Type} [Field k] [CharP k 2]

def fourierSheaf (ℓ : ℕ) [Fact ℓ.Prime] [NeZero (ℓ : k)] (a b : k[X]) :=
  let phase := W₂.map (Polynomial.mapRingHom (C : k →+* k[X])) (W₂.pair a b) +
    W₂.pair 0 (C (X : k[X]) * X)
  CoverInclusion.V phase ℓ

/-- The highest odd pole in the second Witt coordinate dominates twice
the degree of the first. The Artin–Schreier–Witt conductor is then d. -/
def ReducedLeadingDegree (a b : k[X]) (d : ℕ) : Prop :=
  b.natDegree = d ∧ 2 * a.natDegree < d ∧ Odd d

/-- Rank part of the general Airy theorem for a polynomial Witt character
of conductor d in characteristic two (Alpöge et al., introduction and §1). -/
def WittAiryRank : Prop :=
  ∀ {k : Type} [Field k] [IsAlgClosed k] [CharP k 2] (ℓ : ℕ) [Fact ℓ.Prime] [NeZero (ℓ : k)],
    ℓ ≠ 2 → ∀ (a b : k[X]) (d : ℕ), 2 ≤ d → ReducedLeadingDegree a b d →
      IsLisseOfRank (fourierSheaf ℓ a b) (d - 1)

end Katz.WittAiry

namespace Suzuki.GrossMonodromy
open Katz.WittAiry Polynomial AlgebraicGeometry Ladic
variable (k : Type) [Field k] [CharP k 2]
def wittFirst (n : ℕ) : k[X] := X ^ e n
def wittSecond (n : ℕ) : k[X] := quadraticSecond n (wittFirst k n)

variable {k} (n ℓ : ℕ) [Fact ℓ.Prime] [NeZero (ℓ : k)]

theorem suzukiWittAiry_identification :
    katzOriginalAirySheaf (k := k) n ℓ = fourierSheaf ℓ (wittFirst k n) (wittSecond k n) := by
  unfold katzOriginalAirySheaf fourierSheaf actualAiryFamilyPhase
  congr 2
  change Q n (X^e n) = W₂.map (Polynomial.mapRingHom (C : k →+* k[X])) (Q n (X^e n))
  rw [map_Q]
  simp

private theorem quadDegree (m p : ℕ) (hp : 0 < p) :
    (quadraticSecond (m+1) (X^p : k[X])).natDegree = p * (1 + 2^(m+1)) := by
  induction m with
  | zero =>
    rw [quadraticSecond_eq_sum]
    simp [← pow_mul]
  | succ m ih =>
    rw [quadraticSecond_eq_sum, Finset.sum_range_succ, ← quadraticSecond_eq_sum,
      natDegree_add_eq_right_of_natDegree_lt]
    · rw [← pow_mul, natDegree_X_pow]
    · rw [ih, ← pow_mul, natDegree_X_pow, Nat.mul_lt_mul_left hp]
      have h := Nat.pow_lt_pow_right (by decide : 1 < 2) (show m+1<m+1+1 by omega)
      omega

theorem suzukiWittAiry_degree (hn : 1 ≤ n) :
    ReducedLeadingDegree (wittFirst k n) (wittSecond k n) (D n+1) := by
  obtain ⟨m,rfl⟩ : ∃ m, n=m+1 := ⟨n-1, by omega⟩
  let j := m+1
  have deg : (wittSecond k j).natDegree = e j * (h j+1) := by
    simpa [wittSecond, wittFirst, h, j, Nat.add_comm] using quadDegree (k := k) m (e j) (e_pos j)
  have eq := descent_exponent j
  have he := e_pos j
  have hh := h_ge_two (n := j) (by simp [j])
  refine ⟨deg.trans eq, ?_, ?_⟩
  · change 2 * (X^e j : k[X]).natDegree < D j + 1
    rw [natDegree_X_pow, ← eq]
    nlinarith
  · change Odd (D j+1)
    unfold D
    have even : Even (h j) := by simp [h,j,pow_succ]
    exact (even.mul_right _).add_one

theorem suzukiWittAiry_lisse [IsAlgClosed k] (hn : 1 ≤ n) (hℓ : ℓ ≠ 2) (source : WittAiryRank) :
    IsLisseOfRank (katzOriginalAirySheaf (k := k) n ℓ) (D n) := by
  rw [suzukiWittAiry_identification]
  have hd : 0<D n := Nat.mul_pos (h_pos n) (by have := q_gt_one n; omega)
  simpa using source ℓ hℓ (wittFirst k n) (wittSecond k n) (D n+1) (by omega)
    (suzukiWittAiry_degree (k := k) n hn)

end Suzuki.GrossMonodromy
