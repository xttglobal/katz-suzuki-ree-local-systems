/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.ValuationPolynomialScaledBlock
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/- A quadratic phase with strictly small error has an integral
polynomial model, whose residue polynomial is X². -/
noncomputable section
namespace Ladic
open Polynomial
set_option autoImplicit false
variable {K G : Type*} [Field K] [LinearOrderedCommGroupWithZero G]

theorem valuationQuadraticPhase_integral (v : Valuation K G) (p : K[X])
    (hp : ∀ i, v ((p - X ^ 2).coeff i) < 1) :
    ∃ q : v.valuationSubring[X], q.map v.valuationSubring.subtype = p := by
  apply (mem_lifts p).mp
  apply (lifts_iff_coeff_lifts p).mpr
  intro i
  have hi : v (p.coeff i) ≤ 1 := by
    have h2 : v ((X ^ 2 : K[X]).coeff i) ≤ 1 := by
      rw [coeff_X_pow]
      split_ifs <;> simp only [map_one, map_zero, le_refl, zero_le_one]
    have he : p.coeff i = (p - X ^ 2).coeff i + (X ^ 2 : K[X]).coeff i := by
      rw [coeff_sub]
      ring
    rw [he]
    exact v.map_add_le (hp i).le h2
  exact ⟨⟨p.coeff i, hi⟩, rfl⟩

def valuationQuadraticIntegralPhase (v : Valuation K G) (p : K[X])
    (hp : ∀ i, v ((p - X ^ 2).coeff i) < 1) : v.valuationSubring[X] :=
  Classical.choose (valuationQuadraticPhase_integral v p hp)

theorem valuationQuadraticIntegralPhase_generic (v : Valuation K G) (p : K[X])
    (hp : ∀ i, v ((p - X ^ 2).coeff i) < 1) :
    (valuationQuadraticIntegralPhase v p hp).map v.valuationSubring.subtype = p :=
  Classical.choose_spec (valuationQuadraticPhase_integral v p hp)

theorem valuationQuadraticIntegralPhase_special (v : Valuation K G) (p : K[X])
    (hp : ∀ i, v ((p - X ^ 2).coeff i) < 1) :
    (valuationQuadraticIntegralPhase v p hp).map (IsLocalRing.residue v.valuationSubring) = X ^ 2 := by
  let q := valuationQuadraticIntegralPhase v p hp
  have hm : (q - X ^ 2).map v.valuationSubring.subtype = p - X ^ 2 := by
    rw [Polynomial.map_sub, valuationQuadraticIntegralPhase_generic,
      Polynomial.map_pow, Polynomial.map_X]
  have hz : (q - X ^ 2).map (IsLocalRing.residue v.valuationSubring) = 0 := by
    ext i
    rw [coeff_map, coeff_zero]
    apply (IsLocalRing.residue_eq_zero_iff _).mpr
    apply (Valuation.mem_maximalIdeal_iff K v).mpr
    have he := congrArg (fun f : K[X] => f.coeff i) hm
    rw [coeff_map] at he
    change v (v.valuationSubring.subtype ((q - X ^ 2).coeff i)) < 1
    rw [he]
    exact hp i
  rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X] at hz
  exact sub_eq_zero.mp hz

end Ladic
