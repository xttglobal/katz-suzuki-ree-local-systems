/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.Tower
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! The additive polynomial `V = 1 + F + ... + F^(2n)` in the center
calculation is the field trace. Its kernel has exactly `h²` elements.
-/

namespace Suzuki

variable {k : Type*} [CommRing k] [CharP k 2]

def frobeniusSum (m : ℕ) (x : k) : k := ∑ i ∈ Finset.range m, x ^ (2 ^ i)

omit [CharP k 2] in
@[simp] theorem frobeniusSum_zero (x : k) : frobeniusSum 0 x = 0 := by
  simp [frobeniusSum]

omit [CharP k 2] in
theorem frobeniusSum_succ (m : ℕ) (x : k) :
    frobeniusSum (m + 1) x = frobeniusSum m x + x ^ (2 ^ m) := by
  exact Finset.sum_range_succ _ _

theorem frobeniusSum_add (m : ℕ) (x y : k) :
    frobeniusSum m (x + y) = frobeniusSum m x + frobeniusSum m y := by
  simp only [frobeniusSum, add_pow_char_pow, Finset.sum_add_distrib]

theorem frobeniusSum_sq (m : ℕ) (x : k) :
    frobeniusSum m (x ^ 2) = (frobeniusSum m x) ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [frobeniusSum_succ, frobeniusSum_succ, CharTwo.add_sq, ih]
    rw [← pow_mul, ← pow_mul, Nat.mul_comm 2]

/-- Exact telescoping, before passing to Artin--Schreier classes. -/
theorem frobeniusSum_artinSchreier (m : ℕ) (x : k) :
    frobeniusSum m (x ^ 2 + x) = x ^ (2 ^ m) + x := by
  induction m with
  | zero => simp [CharTwo.add_self_eq_zero]
  | succ m ih =>
    rw [frobeniusSum_succ, ih, add_pow_char_pow]
    have hp : (x ^ 2) ^ (2 ^ m) = x ^ (2 ^ (m + 1)) := by
      rw [← pow_mul, pow_succ, Nat.mul_comm 2]
    rw [hp]
    simp [add_assoc, add_left_comm, add_comm, CharTwo.add_cancel_left]

theorem frobeniusSum_sq_add (m : ℕ) (x : k) :
    (frobeniusSum m x) ^ 2 + frobeniusSum m x = x ^ (2 ^ m) + x := by
  rw [← frobeniusSum_sq, ← frobeniusSum_add, frobeniusSum_artinSchreier]

omit [CharP k 2] in
theorem frobeniusSum_add_length (m t : ℕ) (x : k) :
    frobeniusSum (m + t) x = frobeniusSum m x + frobeniusSum t (x ^ (2 ^ m)) := by
  simp only [frobeniusSum, Finset.sum_range_add, pow_add, pow_mul]

theorem frobeniusSum_shift_cancel (m : ℕ) (x : k) :
    frobeniusSum (m + 1) (x ^ (2 ^ m) + x) =
      frobeniusSum m (x ^ (2 ^ (m + 1)) + x) := by
  rw [frobeniusSum_add, frobeniusSum_add]
  calc
    _ = frobeniusSum (m + (m + 1)) x + x ^ (2 ^ m) := by
      rw [frobeniusSum_add_length m (m + 1) x, frobeniusSum_succ m x]
      ring
    _ = _ := by
      rw [Nat.add_comm m (m + 1), frobeniusSum_add_length (m + 1) m x,
        frobeniusSum_succ m x]
      simp [add_assoc, add_comm, CharTwo.add_cancel_left]

def V (n : ℕ) (x : k) : k := frobeniusSum (2 * n + 1) x

theorem V_add (n : ℕ) (x y : k) : V n (x + y) = V n x + V n y :=
  frobeniusSum_add _ _ _

theorem V_sq_add (n : ℕ) (x : k) : (V n x) ^ 2 + V n x = x ^ q n + x :=
  frobeniusSum_sq_add _ _

/-- The exact additive cancellation in the approximate-center construction,
Supplement C1, §3, equation (7). -/
theorem approximate_center_trace (n : ℕ) (c R s : k)
    (hc : c ^ q n = c) (hR : R ^ q n + R = s) :
    V n ((c * R) ^ (h n ^ 2) + c * R) = frobeniusSum (2 * n) (s * c) := by
  have he : h n ^ 2 = 2 ^ (2 * n) := by simp [h, pow_mul, Nat.mul_comm]
  rw [V, he, frobeniusSum_shift_cancel]
  congr 1
  change (c * R) ^ q n + c * R = s * c
  rw [mul_pow, hc, ← mul_add, hR, mul_comm]

/-- Every zero of `V` in any characteristic-two ring is fixed by q-Frobenius. -/
theorem root_V_fixed (n : ℕ) (x : k) (hx : V n x = 0) : x ^ q n = x := by
  have hv := V_sq_add n x
  rw [hx, zero_pow (by decide : 2 ≠ 0), zero_add] at hv
  exact CharTwo.add_eq_zero.mp hv.symm

noncomputable def fieldTrace (n : ℕ) : SuzukiField n →ₗ[ZMod 2] ZMod 2 :=
  Algebra.trace (ZMod 2) (SuzukiField n)

theorem V_eq_trace (n : ℕ) (x : SuzukiField n) :
    V n x = algebraMap (ZMod 2) (SuzukiField n) (fieldTrace n x) := by
  symm
  simpa [fieldTrace, V, frobeniusSum, GaloisField.finrank 2 (by omega : 2 * n + 1 ≠ 0),
    Nat.card_eq_fintype_card] using
    FiniteField.algebraMap_trace_eq_sum_pow (ZMod 2) (SuzukiField n) x

theorem V_zero_iff_trace_zero (n : ℕ) (x : SuzukiField n) :
    V n x = 0 ↔ fieldTrace n x = 0 := by
  rw [V_eq_trace, map_eq_zero]

theorem fieldTrace_one (n : ℕ) : fieldTrace n 1 = 1 := by
  apply (algebraMap (ZMod 2) (SuzukiField n)).injective
  rw [← V_eq_trace]
  simp [V, frobeniusSum, CharTwo.two_eq_zero]

theorem fieldTrace_ne_zero (n : ℕ) : fieldTrace n ≠ 0 := by
  intro hz
  have hone := fieldTrace_one n
  rw [hz, LinearMap.zero_apply] at hone
  exact zero_ne_one hone

theorem trace_kernel_finrank (n : ℕ) :
    Module.finrank (ZMod 2) (LinearMap.ker (fieldTrace n)) = 2 * n := by
  have hd := Module.Dual.finrank_ker_add_one_of_ne_zero (fieldTrace_ne_zero n)
  rw [GaloisField.finrank 2 (by omega : 2 * n + 1 ≠ 0)] at hd
  omega

theorem trace_kernel_card (n : ℕ) :
    Nat.card (LinearMap.ker (fieldTrace n)) = h n ^ 2 := by
  letI := Fintype.ofFinite (LinearMap.ker (fieldTrace n))
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 2),
    ZMod.card, trace_kernel_finrank]
  simp [h, pow_mul, Nat.mul_comm]

/-- The root count used for each cluster; no enumeration or finite-n check. -/
theorem V_roots_card (n : ℕ) :
    Nat.card {x : SuzukiField n // V n x = 0} = h n ^ 2 := by
  let eqv : {x : SuzukiField n // V n x = 0} ≃ LinearMap.ker (fieldTrace n) :=
    Equiv.subtypeEquivRight (fun x => V_zero_iff_trace_zero n x)
  rw [Nat.card_congr eqv, trace_kernel_card]

end Suzuki
