/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.NormedCharacteristicTwoWittGauge
import Ladic.ValuationPolynomialUnitGaussCompletion

/-! AS-Witt correction on the bounded polynomial disc, using unit Gauss
norm completion rather than formal degree-adic completion. -/
noncomputable section
namespace Ladic
open Suzuki UniformSpace Polynomial
set_option autoImplicit false
variable {K : Type} [Field K] [CharP K 2] (v : Valuation K NNReal)

instance unitGaussPolynomialCharTwo : CharP (unitGaussPolynomial v) 2 :=
  charP_of_injective_ringHom (f := (WithAbs.equiv (polynomialUnitGaussAbsoluteValue v)).symm.toRingHom)
    (WithAbs.equiv (polynomialUnitGaussAbsoluteValue v)).symm.injective 2

instance unitGaussCompletionCharTwo : CharP (unitGaussCompletion v) 2 :=
  charP_of_injective_ringHom (f := Completion.coeRingHom) (Completion.coe_injective _) 2

theorem unitGaussWittPositiveError_coboundary (E : W₂ K[X])
    (hE : ∀ i : Fin 2, ∀ j : ℕ, v ((E.coeff i).coeff j) < 1) :
    ∃ b : W₂ (unitGaussCompletion v),
      W₂.artinSchreier b = W₂.map (polynomialUnitGaussEmbedding v) E := by
  refine ⟨smallWittGauge (W₂.map (polynomialUnitGaussEmbedding v) E),
    smallWittGauge_equation _ ?_ (unitGaussCompletion_norm_nonarchimedean v)⟩
  intro i
  fin_cases i
  · exact polynomialUnitGaussEmbedding_strict v (E.coeff 0) (hE 0)
  · exact polynomialUnitGaussEmbedding_strict v (E.coeff 1) (hE 1)

end Ladic
