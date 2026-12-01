/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.PhaseDerivative
import Mathlib.Tactic

/-! The semilinear action on the local Ree product cover. The original
Kummer coordinate has square `z^e/u`. After `z=s^a W` its root is
divided by `W^((e-1)/2)`. The resulting multiplier on X also determines
the tame sign on the origin chart.
-/
namespace Ree
open Polynomial

variable {K : Type} [Field K]

private theorem odd_three_h (n : ℕ) : Odd (3 * h n) :=
  (by decide : Odd (3 : ℕ)).mul (Odd.pow (by decide : Odd (3 : ℕ)))

private theorem stalk_odd_e (n : ℕ) : Odd (e n) := by
  have hq := Nat.odd_iff.mp (odd_q n)
  have hh := Nat.odd_iff.mp (odd_three_h n)
  exact Nat.odd_iff.mpr (by have := e_add n; omega)

private theorem stalk_odd_a (n : ℕ) : Odd (a n) := by
  have hq := Nat.odd_iff.mp (odd_q n)
  have hh := Nat.odd_iff.mp (odd_three_h n)
  exact Nat.odd_iff.mpr (by unfold a; omega)

private theorem localStalkPower (n : ℕ) (η : Kˣ) (hη : η ^ (q n - 1) = 1) :
    η ^ (e n * a n) = η := by
  rw [e_mul_a_sub, pow_succ, mul_comm (q n) (q n - 1), pow_mul, hη, one_pow, one_mul]

/-- The local cubic phase is unchanged when the coefficient `s` moves to
`η*s` and the integration coordinate is scaled by `η^(-a)`. -/
theorem localStalkCubicCovariance [CharP K 3] (n : ℕ) (s η : Kˣ) (hη : η ^ (q n - 1) = 1) :
    (descentPhase n ((η * s : Kˣ) : K)).comp (C (((η ^ a n)⁻¹ : Kˣ) : K) * X) =
      descentPhase n (s : K) := by
  have hp : η * ((η ^ a n)⁻¹) ^ e n = 1 := by
    rw [inv_pow, ← pow_mul, mul_comm (a n) (e n), localStalkPower n η hη, mul_inv_cancel]
  have c₁ : ((η * s : Kˣ) : K) * (((η ^ a n)⁻¹ : Kˣ) : K) ^ e n = (s : K) := by
    have hu : (η * s) * ((η ^ a n)⁻¹) ^ e n = s := by
      calc
        (η * s) * ((η ^ a n)⁻¹) ^ e n = s * (η * ((η ^ a n)⁻¹) ^ e n) := by ac_rfl
        _ = s := by rw [hp, mul_one]
    simpa only [Units.val_mul, Units.val_pow_eq_pow_val] using congrArg (fun v : Kˣ => (v : K)) hu
  have c₂ : ((η * s : Kˣ) : K) ^ a n * (((η ^ a n)⁻¹ : Kˣ) : K) = (s : K) ^ a n := by
    have hu : (η * s) ^ a n * (η ^ a n)⁻¹ = s ^ a n := by
      rw [mul_pow, mul_comm (η ^ a n), mul_assoc, mul_inv_cancel, mul_one]
    simpa only [Units.val_mul, Units.val_pow_eq_pow_val] using congrArg (fun v : Kˣ => (v : K)) hu
  have hinner : (C ((η * s : Kˣ) : K) * X ^ e n).comp
      (C (((η ^ a n)⁻¹ : Kˣ) : K) * X) = C (s : K) * X ^ e n := by
    simp only [mul_comp, C_comp, pow_comp, X_comp, mul_pow, ← C_pow]
    rw [← mul_assoc, ← C_mul, c₁]
  rw [descentPhase_eq n ((η * s : Kˣ) : K), descentPhase_eq n (s : K), add_comp, comp_assoc, hinner]
  simp only [mul_comp, C_comp, X_comp, ← mul_assoc, ← C_mul, c₂]

/-- The root of the original Kummer factor is fixed before the coordinate
substitution. Hence the multiplier on the local X is `η^[a(e−1)/2]`.
Its square gives the correct multiplier for the local equation `X²=sW`. -/
theorem localStalkKummerCovariance (n : ℕ) (η : Kˣ) (hη : η ^ (q n - 1) = 1) :
    (η ^ (a n * ((e n - 1) / 2))) ^ 2 = η * (η ^ a n)⁻¹ := by
  have he := Nat.odd_iff.mp (stalk_odd_e n)
  have ee : (e n - 1) / 2 * 2 + 1 = e n := by omega
  have hpow : a n * (((e n - 1) / 2) * 2) + a n = e n * a n := by
    calc
      _ = a n * (((e n - 1) / 2) * 2 + 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ = _ := by rw [ee, Nat.mul_comm]
  apply (eq_mul_inv_iff_mul_eq).mpr
  rw [← pow_mul, ← pow_add, Nat.mul_assoc, hpow]
  exact localStalkPower n η hη

/-- The extra normalization at the origin multiplies X by `s^((a−1)/2)`.
Combining its semilinear action with the Kummer root gives the quadratic
character on the same tame quotient. -/
theorem localStalkOriginMultiplier (n : ℕ) (η : Kˣ) (hη : η ^ (q n - 1) = 1) :
    η ^ ((a n - 1) / 2) * η ^ (a n * ((e n - 1) / 2)) = η ^ ((q n - 1) / 2) := by
  have he := Nat.odd_iff.mp (stalk_odd_e n)
  have ha := Nat.odd_iff.mp (stalk_odd_a n)
  have hq := Nat.odd_iff.mp (odd_q n)
  have ee : 2 * ((e n - 1) / 2) + 1 = e n := by omega
  have ea : 2 * ((a n - 1) / 2) + 1 = a n := by omega
  have eq : 2 * ((q n - 1) / 2) = q n - 1 := by omega
  have hs : (a n - 1) / 2 + a n * ((e n - 1) / 2) = q n * ((q n - 1) / 2) := by
    nlinarith [e_mul_a_sub n, congrArg ((a n) * ·) ee, congrArg ((q n) * ·) eq]
  obtain ⟨d, hd⟩ := odd_q n
  have hhalf : (η ^ ((q n - 1) / 2)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, eq, hη]
  rw [← pow_add, hs, mul_comm (q n), pow_mul]
  generalize hbase : η ^ ((q n - 1) / 2) = b at hhalf ⊢
  rw [hd, pow_succ, pow_mul, hhalf, one_pow, one_mul]

/-- The reconstructed integration coordinate and Kummer root are fixed
under the semilinear multipliers on the local product algebra. -/
theorem localStalkOriginalGenerators {R : Type} [CommRing R] [Algebra K R]
    (n : ℕ) (s η : Kˣ) (σ : R →+* R) (W X Y : R)
    (hs : σ (algebraMap K R (s : K)) = algebraMap K R ((η * s : Kˣ) : K))
    (hw : σ W = algebraMap K R (((η ^ a n)⁻¹ : Kˣ) : K) * W)
    (hx : σ X = algebraMap K R ((η ^ (a n * ((e n - 1) / 2)) : Kˣ) : K) * X)
    (hy : σ Y = Y) :
    σ ((algebraMap K R (s : K)) ^ a n * W) = (algebraMap K R (s : K)) ^ a n * W ∧
    σ (X * W ^ ((e n - 1) / 2)) = X * W ^ ((e n - 1) / 2) ∧ σ Y = Y := by
  let φ := algebraMap K R
  let m := (e n - 1) / 2
  have hcancel (u : Kˣ) : φ (u : K) * φ ((u⁻¹ : Kˣ) : K) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  have hpow (u : Kˣ) (d : ℕ) : φ (↑(u ^ d) : K) = (φ (↑u : K)) ^ d := by
    rw [Units.val_pow_eq_pow_val, map_pow]
  refine ⟨?_, ?_, hy⟩
  · rw [map_mul, map_pow, hs, hw, Units.val_mul, map_mul, mul_pow, ← hpow]
    change φ (↑(η ^ a n) : K) * φ (s : K) ^ a n * (φ (↑(η ^ a n)⁻¹ : K) * W) = _
    calc
      _ = (φ (↑(η ^ a n) : K) * φ (↑(η ^ a n)⁻¹ : K)) * (φ (s : K) ^ a n * W) := by ac_rfl
      _ = _ := by rw [hcancel, one_mul]
  · rw [map_mul, map_pow, hx, hw, mul_pow]
    change (φ (↑(η ^ (a n * m)) : K) * X) * (φ (↑(η ^ a n)⁻¹ : K) ^ m * W ^ m) = _
    rw [← hpow, inv_pow, ← pow_mul]
    calc
      _ = (φ (↑(η ^ (a n * m)) : K) * φ (↑(η ^ (a n * m))⁻¹ : K)) * (X * W ^ m) := by ac_rfl
      _ = _ := by rw [hcancel, one_mul]

end Ree
