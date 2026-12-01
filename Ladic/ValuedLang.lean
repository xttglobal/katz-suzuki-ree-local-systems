/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.PositiveLang
public import Ladic.ValuationPerturbation
public import Mathlib.RingTheory.Valuation.ValuationSubring

@[expose] public section

/-! Positive Lang lifting inside a field with a Henselian valuation ring.
The root is constructed in the valuation subring and coerced into the
same field. -/

namespace Ladic

open IsLocalRing

variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
variable (v : Valuation K Γ) [HenselianLocalRing v.valuationSubring]

theorem valued_lang_exists (q : ℕ) (hq : 1 < q) (b : K) (hb : v b < 1) :
    ∃ x : K, x ^ q - x = b ∧ v x < 1 ∧ v x = v b := by
  let b₀ : v.valuationSubring := ⟨b, hb.le⟩
  have hb₀ : residue v.valuationSubring b₀ = 0 :=
    (residue_eq_zero_iff _).mpr (v.mem_maximalIdeal_iff.mpr hb)
  obtain ⟨x, hx, hx₀⟩ := PositiveLang.exists_root q hq b₀ hb₀
  have hxv : v (x : K) < 1 :=
    v.mem_maximalIdeal_iff.mp ((residue_eq_zero_iff _).mp hx₀)
  have he : (x : K) ^ q - x = b := by
    exact congrArg (fun z : v.valuationSubring => (z : K)) hx
  refine ⟨x, he, hxv, ?_⟩
  rw [← he, valuation_lang_of_lt_one v q hq hxv]

end Ladic
