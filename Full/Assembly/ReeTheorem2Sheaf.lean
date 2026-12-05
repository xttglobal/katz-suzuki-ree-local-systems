/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReePolynomialFourierTheorems
import ReeTrace
import ReeDefiningFieldCoefficientTrace
import Mathlib.NumberTheory.LegendreSymbol.Complex

/-! # Theorem 2 for the stalk traces of Katz's Ree sheaf

The paper states Theorem 2 for the normalized exponential sum
`T(t) = −β^{−r} Σ_x χ(x) ψ(P(x^e) + t x)`, and Lean proves it outright
(`Ree.DefiningField.katz_ree_trace`). The paper then reads `T(t)` as the normalized Frobenius trace
of Katz's Ree sheaf at `t ∈ 𝔽_q`; the link is the Fourier trace formula. Here that link is made
in Lean: from the standard `PolynomialFourierRankTrace` (Katz–Rojas-León–Tiep, §1; R15 of
`HYPOTHESES.md`), the trace of Frobenius on the stalk of the defining-field Fourier sheaf at `t` is
`β^{2n+1} (#{y : y² + y^{3h} = 1 − t} − 1)`, where `β = ζ − ζ⁻¹` is the image of Katz's `β` in the
coefficient field (`definingBeta`, `definingBeta_sq : β² = −3`). -/

noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry Ladic Polynomial Katz.PolynomialFourier Ree.DefiningField
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} (ℓ : ℕ) [Fact ℓ.Prime]
local notation "T" => primeCoefficientField 3 ℓ
local instance (m : ℕ) : Fintype (FieldOf m) := Fintype.ofFinite _
local instance (m : ℕ) : DecidableEq (FieldOf m) := Classical.decEq _

/-- **Theorem 2, for the sheaf.** For every `t ∈ 𝔽_q`, the trace of Frobenius on the stalk at `t`
of the defining-field Fourier sheaf (the operator of `PolynomialFourierRankTrace`) equals
`β^{2n+1} (#{y ∈ 𝔽_q : y² + y^{3h} = 1 − t} − 1)`. Only hypothesis: the polynomial Fourier rank and
trace theorem (R15). -/
theorem reeTheorem2_stalkTrace (hℓ : ℓ ≠ 3) (fourier : PolynomialFourierRankTrace)
    (t : FieldOf n) :
    LinearMap.trace T _ (rationalFourierStalkOperator ℓ t) =
      definingBeta ℓ ^ (2*n+1) *
        ((((Finset.univ.filter fun y : FieldOf n => y^2 + y^(3*h n) = 1 - t).card : ℤ) - 1 : ℤ) : T) := by
  rw [(katzPolynomialFourier_rank_trace (n := n) ℓ fourier hℓ).2 t]
  let φ := AddChar.FiniteField.primitiveChar_to_Complex (ZMod 3)
  have hp : φ ≠ 0 := by
    intro h
    have prim := AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive (ZMod 3)
    exact (prim (a := 1) one_ne_zero) (by change AddChar.mulShift φ 1 = 1; rw [h]; rfl)
  have hq : Fintype.card (FieldOf n) = q n :=
    Fintype.card_eq_nat_card.trans (reeField_card n)
  apply definingCoefficientSum_of_normalizedTrace ℓ n φ hp t
  rw [katz_ree_trace n hq φ hp t]
  push_cast
  ring

end Ree.RationalEquationField

#print axioms Ree.RationalEquationField.reeTheorem2_stalkTrace
