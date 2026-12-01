/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeSignedSelectedComparison
import ReeSelectedGaussianCoordinates
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-! The eigenvalue selected by the Fourier cover is the inverse of the
value of its finite cubic character on the generator. -/
noncomputable section
namespace Ree.RationalEquationField
open Ladic Ree.FourierGrossStalk
set_option autoImplicit false
variable (ℓ : ℕ) [Fact ℓ.Prime]

theorem signedCubicEigenvalue_primitive : IsPrimitiveRoot (signedCubicEigenvalue ℓ) 3 := by
  let E := primeCoefficientField 3 ℓ
  let t := Multiplicative.ofAdd (1 : ZMod 3)
  let χ := primeCoefficientCharacter 3 ℓ
  have value : (originalFourierProductCharacter ℓ) cubic = χ t := by
    change quadraticSignCharacter E 1 * χ t = _
    rw [map_one, one_mul]
  have hne : (χ t)⁻¹ ≠ 1 := by
    simpa using (primeCoefficientCharacter_ne_one 3 ℓ (by decide : t ≠ 1))
  have cube : ((χ t)⁻¹) ^ 3 = 1 := by
    rw [inv_pow, ← map_pow, show t ^ 3 = 1 by decide, map_one, inv_one]
  have hc : signedCubicEigenvalue ℓ ^ 3 = 1 := by
    simpa only [signedCubicEigenvalue, value, Units.val_pow_eq_pow_val, Units.val_one] using
      congrArg Units.val cube
  have hn : signedCubicEigenvalue ℓ ≠ 1 := by
    intro h
    apply hne
    apply Units.ext
    simpa only [signedCubicEigenvalue, value, Units.val_one] using h
  apply IsPrimitiveRoot.mk_of_lt _ (by decide : 0 < 3) hc
  intro m hm h3
  have split : m = 1 ∨ m = 2 := by omega
  rcases split with rfl | rfl
  · simpa only [pow_one] using hn
  · intro h2
    apply hn
    simpa only [pow_succ (signedCubicEigenvalue ℓ) 2, h2, one_mul] using hc

end Ree.RationalEquationField
