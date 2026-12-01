/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.RingTheory.Filtration
public import Mathlib.Algebra.Ring.Aut
public import Mathlib.Tactic.Ring

/-! A ring automorphism trivial on the residue ring and the first ideal
graded piece acts trivially on every associated graded piece. -/

@[expose] public section
namespace Ladic
variable {R : Type*} [CommRing R]

theorem automorphism_mem_ideal_pow (I : Ideal R) (σ : R ≃+* R)
    (hres : ∀ x : R, σ x - x ∈ I) (n : ℕ) {x : R} (hx : x ∈ I ^ n) :
    σ x ∈ I ^ n := by
  have hm : Ideal.map σ.toRingHom I ≤ I := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro a ha
    change σ a ∈ I
    simpa only [sub_add_cancel] using I.add_mem (hres a) ha
  have hn : Ideal.map σ.toRingHom (I ^ n) ≤ I ^ n := by
    rw [Ideal.map_pow]
    exact pow_le_pow_left' hm n
  exact hn (Ideal.mem_map_of_mem σ.toRingHom hx)

theorem automorphism_sub_mem_ideal_pow_succ (I : Ideal R) (σ : R ≃+* R)
    (hres : ∀ x : R, σ x - x ∈ I)
    (hfirst : ∀ x ∈ I, σ x - x ∈ I ^ 2)
    (n : ℕ) {x : R} (hx : x ∈ I ^ n) : σ x - x ∈ I ^ (n + 1) := by
  induction n generalizing x with
  | zero => simpa only [zero_add, pow_one] using hres x
  | succ n ih =>
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro a ha b hb
      have h₁ : (σ a - a) * σ b ∈ I ^ (n + 1 + 1) := by
        rw [pow_succ]
        exact Ideal.mul_mem_mul (ih ha) (by
          simpa only [pow_one] using
            (automorphism_mem_ideal_pow I σ hres 1 (by simpa only [pow_one] using hb)))
      have h₂ : a * (σ b - b) ∈ I ^ (n + 1 + 1) := by
        rw [show n + 1 + 1 = n + 2 by omega, pow_add]
        exact Ideal.mul_mem_mul ha (hfirst b hb)
      have he : σ (a * b) - a * b = (σ a - a) * σ b + a * (σ b - b) := by
        rw [map_mul]
        ring
      rw [he]
      exact Ideal.add_mem _ h₁ h₂
    · intro a b ha hb
      rw [map_add, add_sub_add_comm]
      exact Ideal.add_mem _ ha hb

theorem automorphism_pow_sub_mem (J : Ideal R) (σ : R ≃+* R)
    (hstable : ∀ x ∈ J, σ x ∈ J) {d : R} (hd : σ d - d ∈ J) (j : ℕ) :
    (σ ^ j) d - d ∈ J := by
  induction j with
  | zero => simp only [pow_zero, RingAut.one_apply, sub_self, Ideal.zero_mem]
  | succ j ih =>
    rw [pow_succ', RingAut.mul_apply]
    have he : σ ((σ ^ j) d) - d = σ ((σ ^ j) d - d) + (σ d - d) := by
      rw [map_sub]
      ring
    rw [he]
    exact J.add_mem (hstable _ ih) hd

theorem automorphism_sum_difference (σ : R ≃+* R) (x : R) (m : ℕ) :
    ∑ j ∈ Finset.range m, (σ ^ j) (σ x - x) = (σ ^ m) x - x := by
  induction m with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, pow_zero, RingAut.one_apply, sub_self]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, map_sub, pow_succ, RingAut.mul_apply]
    ring

end Ladic
