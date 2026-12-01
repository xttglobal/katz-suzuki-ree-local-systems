/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.RationalMarkedDifferentExponent
public import Ladic.MonogenicDifferentKaehler

/-! The marked Borel extension: its relative Kähler module is cyclic,
annihilated by the different, and its length is the classical Hilbert
different exponent already computed from the action. -/

@[expose] public noncomputable section
namespace Ree.RationalEquationField

theorem markedDifferent_eq_kaehler_annihilator (n : ℕ) :
    differentIdeal (baseValuationRing n) (valuationRing n) =
      Module.annihilator (valuationRing n) Ω[valuationRing n⁄baseValuationRing n] :=
  Ladic.differentIdeal_eq_annihilator_kaehler_of_adjoin
    (K := Base n) (L := embeddedField n)
    (integralUniformizer n) (integralUniformizer_adjoin n)

theorem markedKaehler_annihilator (n : ℕ) :
    Module.annihilator (valuationRing n) Ω[valuationRing n⁄baseValuationRing n] =
      IsLocalRing.maximalIdeal (valuationRing n) ^ markedDifferentExponent n := by
  rw [← markedDifferent_eq_kaehler_annihilator, markedDifferent_eq_maximalIdeal_pow]

def markedKaehlerEquiv (n : ℕ) :
    Ω[valuationRing n⁄baseValuationRing n] ≃ₗ[valuationRing n]
      valuationRing n ⧸ IsLocalRing.maximalIdeal (valuationRing n) ^
        markedDifferentExponent n := by
  rw [← markedDifferent_eq_maximalIdeal_pow, markedDifferent_eq_derivative]
  exact Ladic.integralMonogenicKaehlerEquiv (integralUniformizer n)
    (IsIntegralClosure.isIntegral (baseValuationRing n) (embeddedField n) _)
    (integralUniformizer_adjoin n)

theorem markedKaehler_length (n : ℕ) :
    Module.length (valuationRing n) Ω[valuationRing n⁄baseValuationRing n] =
      (markedDifferentExponent n : ℕ∞) := by
  rw [(markedKaehlerEquiv n).length_eq,
    IsDiscreteValuationRing.length_quotient_pow_maximalIdeal]

end Ree.RationalEquationField
