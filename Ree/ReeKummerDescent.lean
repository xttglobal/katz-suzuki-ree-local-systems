/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.QuadraticKummerGauge
public import Ree.KummerInput

@[expose] public section

/-! # The quadratic factor in the concrete Ree descent

These are isomorphisms of associated character sheaves, retaining the sign
character. They verify the quadratic parameters in the two substitutions of
the paper, §1.
-/

namespace Ree
open CategoryTheory AlgebraicGeometry Ladic

theorem odd_e_for_kummer (n : ℕ) : Odd (e n) := by
  apply Nat.odd_iff.mpr
  have hq : q n % 2 = 1 := Nat.odd_iff.mp (odd_q n)
  have hh : h n % 2 = 1 := by
    apply Nat.odd_iff.mp
    exact Odd.pow (by decide : Odd (3 : ℕ))
  have he := e_add n
  omega

variable {A : Type} [CommRing A] [Nontrivial A] [CharP A 3]

/-- Under z=t*x, u=t^e, the descended Kummer parameter z^e/u is x^e. -/
theorem kummerDescentParameter (n : ℕ) (t x : Aˣ) :
    (t * x) ^ e n * (t ^ e n)⁻¹ = x ^ e n := by
  rw [mul_pow]
  simp [mul_assoc, mul_comm, mul_left_comm]

/-- Under u=s^(q*(q-1)), z=s^a*w, the descended parameter is s*w^e. -/
theorem kummerLocalParameter (n : ℕ) (s w : Aˣ) :
    (s ^ a n * w) ^ e n * (s ^ (q n * (q n - 1)))⁻¹ = s * w ^ e n := by
  have hp : (s ^ a n) ^ e n = s ^ (q n * (q n - 1)) * s := by
    rw [← pow_mul, Nat.mul_comm (a n), ← D_eq_e_mul_a, D_sub_one, pow_succ]
  rw [mul_pow, hp]
  simp [mul_assoc, mul_comm, mul_left_comm]

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- Oddness of e removes the precise square factor from z^e/u after z=t*x. -/
noncomputable def quadraticSheaf_descentIso (n : ℕ) (t x : Aˣ) :
    quadraticKummerLadicSheaf ℓ ((t * x)^e n * (t^e n)⁻¹) ≅
      quadraticKummerLadicSheaf ℓ x :=
  eqToIso (congrArg (quadraticKummerLadicSheaf ℓ) (kummerDescentParameter n t x)) ≪≫
    quadraticKummerLadicSheaf_oddPowerIso ℓ x (e n) (odd_e_for_kummer n)

/-- The local quadratic factor is exactly L_chi2(s*w), not the trivial line. -/
noncomputable def quadraticSheaf_localIso (n : ℕ) (s w : Aˣ) :
    quadraticKummerLadicSheaf ℓ
        ((s^a n * w)^e n * (s^(q n * (q n - 1)))⁻¹) ≅
      quadraticKummerLadicSheaf ℓ (s * w) :=
  eqToIso (congrArg (quadraticKummerLadicSheaf ℓ) (kummerLocalParameter n s w)) ≪≫
    quadraticKummerLadicSheaf_mulOddPowerIso ℓ s w (e n) (odd_e_for_kummer n)

end Ree
