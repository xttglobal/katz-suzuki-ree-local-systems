/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.Algebra.GroupWithZero.Action.Units

/-! The kernel of rational scalar extension of any p-adic module. The
localization kernel gives a nonzero scalar annihilator; the p-adic
unit-times-power factorization reduces this to p-power torsion. -/
noncomputable section
namespace Ladic
open scoped TensorProduct
universe u
variable (p : ℕ) [Fact p.Prime] {M : Type u} [AddCommGroup M] [Module ℤ_[p] M]

theorem padicRationalTensor_one_tmul_eq_zero_iff (x : M) :
    (1 ⊗ₜ[ℤ_[p]] x : ℚ_[p] ⊗[ℤ_[p]] M) = 0 ↔ ∃ N : ℕ, p ^ N • x = 0 := by
  have hloc : (1 ⊗ₜ[ℤ_[p]] x : ℚ_[p] ⊗[ℤ_[p]] M) = 0 ↔
      ∃ s : nonZeroDivisors ℤ_[p], s • x = 0 :=
    IsLocalizedModule.eq_zero_iff (nonZeroDivisors ℤ_[p])
      (TensorProduct.mk ℤ_[p] ℚ_[p] M 1)
  constructor
  · intro hx
    obtain ⟨s, hs⟩ := hloc.mp hx
    have hne : (s : ℤ_[p]) ≠ 0 := nonZeroDivisors.coe_ne_zero s
    let u := PadicInt.unitCoeff hne
    have hf : (s : ℤ_[p]) = (u : ℤ_[p]) * (p : ℤ_[p]) ^ (s : ℤ_[p]).valuation :=
      PadicInt.unitCoeff_spec hne
    have hu : (u : ℤ_[p]) • ((p : ℤ_[p]) ^ (s : ℤ_[p]).valuation • x) = 0 := by
      rw [← mul_smul, ← hf]
      exact hs
    have hp : (p : ℤ_[p]) ^ (s : ℤ_[p]).valuation • x = 0 :=
      (u.isUnit.smul_eq_zero).mp hu
    refine ⟨(s : ℤ_[p]).valuation, ?_⟩
    simpa only [← Nat.cast_pow, Nat.cast_smul_eq_nsmul] using hp
  · rintro ⟨N, hN⟩
    apply hloc.mpr
    let s : nonZeroDivisors ℤ_[p] := ⟨(p : ℤ_[p]) ^ N,
      mem_nonZeroDivisors_iff_ne_zero.mpr
        (pow_ne_zero N (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero))⟩
    refine ⟨s, ?_⟩
    change (p : ℤ_[p]) ^ N • x = 0
    simpa only [← Nat.cast_pow, Nat.cast_smul_eq_nsmul] using hN

theorem padicRationalTensor_one_tmul_ne_zero
    (x : M) (hx : ∀ N : ℕ, p ^ N • x ≠ 0) :
    (1 ⊗ₜ[ℤ_[p]] x : ℚ_[p] ⊗[ℤ_[p]] M) ≠ 0 := by
  intro h
  obtain ⟨N, hN⟩ := (padicRationalTensor_one_tmul_eq_zero_iff p x).mp h
  exact hx N hN

end Ladic
