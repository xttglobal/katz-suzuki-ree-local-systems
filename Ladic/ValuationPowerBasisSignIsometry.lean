/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.ValuationPowerBasis

/-! Negating a generator of a sharp valuation power basis preserves the
extending valuation. This follows from the distinct-value dominant-term
theorem, rather than assuming invariance of an extension. -/
noncomputable section
namespace Ladic
set_option autoImplicit false
variable {B K Gamma : Type*} [Field B] [Field K] [Algebra B K]
  [LinearOrderedCommGroupWithZero Gamma] [Module.Finite B K]
  (v : Valuation K Gamma) (w : K) (m : ℕ) (hw : 1 < v w)
  (hbase : ∀ b : B, b ≠ 0 → ∃ k : ℤ, v (algebraMap B K b) = v w ^ ((m : ℤ) * k))
  (hd : m = Module.finrank B K)

include m hw hbase hd in
private theorem sign_automorphism_le (sigma : K ≃ₐ[B] K) (hsigma : sigma w = -w) (x : K) :
    v (sigma x) ≤ v x := by
  classical
  by_cases hx : x = 0
  · simp only [hx, map_zero, le_refl]
  let b := valuationPowerBasis v w m hw hbase hd
  let f : Fin m → B := fun i => b.basis.repr x i
  have hs : ∑ i, algebraMap B K (f i) * w ^ i.val = x := by
    change ∑ i : Fin b.dim, algebraMap B K (b.basis.repr x i) * b.gen ^ i.val = x
    simpa only [PowerBasis.basis_eq_pow, Algebra.smul_def] using b.basis.sum_repr x
  have hf : ∃ i, f i ≠ 0 := by
    by_contra! hh
    have hz : ∑ i, algebraMap B K (f i) * w ^ i.val = 0 := by simp [hh]
    exact hx (hs.symm.trans hz)
  obtain ⟨i, k, hi, hv, hdom⟩ := valuation_powers_dominant v w m hw hbase f hf
  have ht (j : Fin m) :
      v (sigma (algebraMap B K (f j) * w ^ j.val)) =
        v (algebraMap B K (f j) * w ^ j.val) := by
    simp only [map_mul, map_pow, sigma.commutes, hsigma, v.map_neg]
  have hsum : sigma x = ∑ j, sigma (algebraMap B K (f j) * w ^ j.val) := by
    rw [← map_sum, hs]
  rw [hsum]
  exact v.map_sum_le (fun j _ => by rw [ht]; simpa only [hs] using hdom j)

include m hw hbase hd in
theorem valuationPowerBasis_sign_automorphism (sigma : K ≃ₐ[B] K)
    (hsigma : sigma w = -w) (x : K) : v (sigma x) = v x := by
  have hsymm : sigma.symm w = -w := by
    apply sigma.injective
    rw [AlgEquiv.apply_symm_apply, map_neg, hsigma, neg_neg]
  apply le_antisymm (sign_automorphism_le v w m hw hbase hd sigma hsigma x)
  have h := sign_automorphism_le v w m hw hbase hd sigma.symm hsymm (sigma x)
  simpa only [AlgEquiv.symm_apply_apply] using h

end Ladic
