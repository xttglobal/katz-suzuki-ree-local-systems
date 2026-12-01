/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.NonmonicSimpleRootUnitLift
import Mathlib.Tactic

namespace Ladic
open Polynomial IsLocalRing

/-- Recover the small root in the original ring from the normalized unit root;
no extension of the ambient field is used. -/
theorem nonmonicSimpleRoot_fieldRecovery
    {R K : Type*} [CommRing R] [IsDomain R] [HenselianLocalRing R] [Field K]
    (φ : R →+* K) (hφ : Function.Injective φ) (f : R[X])
    (hc : f.coeff 0 ≠ 0) (hm : f.coeff 0 ∈ maximalIdeal R)
    (ha : IsUnit (f.coeff 1)) :
    ∃ u : Rˣ, f.IsRoot (f.coeff 0 * (u⁻¹ : Rˣ)) := by
  obtain ⟨y, hy, hu⟩ := nonmonicSimpleRoot_normalizedUnitLift f hc hm ha
  obtain ⟨u, rfl⟩ := hu
  let c := φ (f.coeff 0)
  let b := φ (u : R)
  have hcK : c ≠ 0 := by intro h; exact hc (hφ (by simpa [c] using h))
  have hbK : b ≠ 0 := (u.isUnit.map φ).ne_zero
  have hN : 1 ≤ f.natDegree := le_natDegree_of_ne_zero ha.ne_zero
  have ht : f.natTrailingDegree = 0 := natTrailingDegree_eq_zero.mpr (Or.inr hc)
  have hd : f.reverse.natDegree = f.natDegree := by rw [reverse_natDegree, ht, Nat.sub_zero]
  have hlc : f.reverse.leadingCoeff = f.coeff 0 := by
    rw [reverse_leadingCoeff, trailingCoeff, ht]
  have hyK : f.reverse.integralNormalization.eval₂ φ b = 0 := by
    rw [eval₂_at_apply]
    simpa only [map_zero] using congrArg φ hy
  have hnorm := integralNormalization_eval₂_leadingCoeff_mul
    (p := f.reverse) (by simpa [hd] using hN) φ (b / c)
  rw [hlc] at hnorm
  have he : φ (f.coeff 0) * (b / c) = b := by
    change c * (b / c) = b
    field_simp
  rw [he, hyK] at hnorm
  have hr : f.reverse.eval₂ φ (b / c) = 0 :=
    (mul_eq_zero.mp hnorm.symm).resolve_left (pow_ne_zero _ hcK)
  let x := c / b
  have hx : x ≠ 0 := div_ne_zero hcK hbK
  letI : Invertible x := invertibleOfNonzero hx
  have hi : ⅟x = b / c := by simp [invOf_eq_inv, x]
  have hrev := eval₂_reverse_mul_pow φ x f
  rw [hi, hr, zero_mul] at hrev
  have hfx : f.eval₂ φ x = 0 := hrev.symm
  refine ⟨u, ?_⟩
  apply hφ
  rw [map_zero]
  change φ (f.eval (f.coeff 0 * (u⁻¹ : Rˣ))) = 0
  rw [← eval₂_at_apply]
  have harg : φ (f.coeff 0 * (u⁻¹ : Rˣ)) = x := by
    rw [map_mul]
    change c * φ ((u⁻¹ : Rˣ) : R) = c / b
    have hinv : φ ((u⁻¹ : Rˣ) : R) = b⁻¹ := by
      have hv : b * φ ((u⁻¹ : Rˣ) : R) = 1 := by
        dsimp [b]
        rw [← map_mul]
        simp
      have hi := congrArg (fun z : K => b⁻¹ * z) hv
      simpa only [← mul_assoc, inv_mul_cancel₀ hbK, one_mul, mul_one] using hi
    rw [hinv, div_eq_mul_inv]
  rw [harg]
  exact hfx

end Ladic
