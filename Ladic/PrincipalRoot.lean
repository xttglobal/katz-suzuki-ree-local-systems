/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ValuedLang
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.Algebra.CharP.Lemmas

@[expose] public section

/-! The principal `(p^r-1)`-st root and its exact error valuation. This
is ordinary simple-root Hensel lifting. Its application to the Gross
quotient still requires the Henselian completed valuation ring. -/

namespace Ladic

open Polynomial IsLocalRing

section LocalRing
variable {R : Type*} [CommRing R] [HenselianLocalRing R]

theorem henselian_principal_root (m : ℕ) (hm : m ≠ 0) (hunit : IsUnit (m : R))
    (b : R) (hb : residue R b = 0) :
    ∃ u : R, u ^ m = 1 + b ∧ residue R u = 1 := by
  let f : R[X] := X ^ m - C (1 + b)
  have hmonic : f.Monic := monic_X_pow_sub_C _ hm
  have he : f.eval 1 ∈ maximalIdeal R := by
    rw [← residue_eq_zero_iff]
    simp [f, hb]
  have hd : IsUnit (f.derivative.eval 1) := by simpa [f, derivative_pow] using hunit
  obtain ⟨u, hu, hr⟩ := HenselianLocalRing.is_henselian f hmonic 1 he hd
  refine ⟨u, sub_eq_zero.mp (by simpa [f, IsRoot] using hu), ?_⟩
  rw [← residue_eq_zero_iff, map_sub, map_one, sub_eq_zero] at hr
  exact hr

theorem prime_power_pred_unit (p r : ℕ) [CharP R p] (hq : 1 < p ^ r) :
    IsUnit ((p ^ r - 1 : ℕ) : R) := by
  have hr : r ≠ 0 := by intro hz; simp [hz] at hq
  have hp : ((p ^ r : ℕ) : R) = 0 := by
    rw [Nat.cast_pow, CharP.cast_eq_zero, zero_pow hr]
  rw [Nat.cast_sub (show 1 ≤ p ^ r by omega), Nat.cast_one, hp, zero_sub]
  exact isUnit_one.neg

end LocalRing

section Field
variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]

theorem lang_of_principal_root (q : ℕ) (hq : 1 < q) {u b : K}
    (hu : u ^ (q - 1) = 1 + b) : u ^ q - u = b * u := by
  rw [show q = (q - 1) + 1 by omega, pow_succ, hu]
  ring

variable (v : Valuation K Γ) (p r : ℕ) [Fact p.Prime] [CharP K p]

theorem principal_root_error_valuation (hq : 1 < p ^ r) {u b : K}
    (hu : u ^ (p ^ r - 1) = 1 + b) (hnear : v (u - 1) < 1) :
    v (u - 1) = v b := by
  have hvu : v u = 1 := by
    simpa only [map_one] using v.map_eq_of_sub_lt (x := 1) (y := u)
      (by simpa only [map_one] using hnear)
  have he : (u - 1) ^ (p ^ r) - (u - 1) = b * u := by
    rw [sub_pow_char_pow, one_pow]
    calc
      _ = u ^ (p ^ r) - u := by ring
      _ = b * u := lang_of_principal_root (p ^ r) hq hu
  rw [← valuation_lang_of_lt_one v (p ^ r) hq hnear, he, map_mul, hvu, mul_one]

theorem principal_root_unique (hq : 1 < p ^ r) {u w b : K}
    (hu : u ^ (p ^ r - 1) = 1 + b) (hw : w ^ (p ^ r - 1) = 1 + b)
    (hbu : v (u - 1) < 1) (hbw : v (w - 1) < 1) (hb : v b < 1) : u = w := by
  have hnear : v (u - w) < 1 := by
    have := v.map_sub_lt hbu hbw
    rw [show (u - 1) - (w - 1) = u - w by ring] at this
    exact this
  have he : (u - w) ^ (p ^ r) - (u - w) = b * (u - w) := by
    rw [sub_pow_char_pow]
    calc
      _ = (u ^ (p ^ r) - u) - (w ^ (p ^ r) - w) := by ring
      _ = b * (u - w) := by
        rw [lang_of_principal_root (p ^ r) hq hu, lang_of_principal_root (p ^ r) hq hw]
        ring
  have hv := valuation_lang_of_lt_one v (p ^ r) hq hnear
  rw [he, map_mul] at hv
  by_contra hne
  have hpos : 0 < v (u - w) := zero_lt_iff.mpr (v.ne_zero_iff.mpr (sub_ne_zero.mpr hne))
  have hlt := mul_lt_mul_of_pos_right hb hpos
  rw [hv, one_mul] at hlt
  exact lt_irrefl _ hlt

theorem valued_principal_root_exists [HenselianLocalRing v.valuationSubring]
    (hq : 1 < p ^ r) (b : K) (hb : v b < 1) :
    ∃ u : K, u ^ (p ^ r - 1) = 1 + b ∧ v (u - 1) < 1 ∧ v (u - 1) = v b := by
  letI : CharP v.valuationSubring p := v.valuationSubring.subtype.charP Subtype.val_injective p
  let b₀ : v.valuationSubring := ⟨b, hb.le⟩
  have hb₀ : residue v.valuationSubring b₀ = 0 :=
    (residue_eq_zero_iff _).mpr (v.mem_maximalIdeal_iff.mpr hb)
  obtain ⟨u, hu, hr⟩ := henselian_principal_root (p ^ r - 1) (by omega)
    (prime_power_pred_unit p r hq) b₀ hb₀
  have hnear : v ((u : K) - 1) < 1 := by
    apply (v.mem_maximalIdeal_iff (a := u - 1)).mp
    rw [← residue_eq_zero_iff, map_sub, map_one, hr, sub_self]
  have he : (u : K) ^ (p ^ r - 1) = 1 + b := congrArg (fun z : v.valuationSubring => (z : K)) hu
  exact ⟨u, he, hnear, principal_root_error_valuation v p r hq he hnear⟩

/-- A valuation-preserving map fixing the error fixes its principal root. -/
theorem principal_root_fixed (hq : 1 < p ^ r) {u b : K}
    (hu : u ^ (p ^ r - 1) = 1 + b) (hnear : v (u - 1) < 1) (hb : v b < 1)
    (f : K →+* K) (hf : ∀ a, v (f a) = v a) (hfb : f b = b) : f u = u := by
  apply principal_root_unique v p r hq (w := u) (b := b)
  · simpa only [map_pow, map_add, map_one, hfb] using congrArg f hu
  · exact hu
  · rw [← map_one f, ← map_sub, hf]
    exact hnear
  · exact hnear
  · exact hb

end Field
end Ladic
