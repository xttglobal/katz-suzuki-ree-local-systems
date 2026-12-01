/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.RationalInversion

/-! Compatibility of the polynomial and inverse-coordinate charts with
the rational function field automorphism. -/

@[expose] public noncomputable section
namespace Ladic.RationalInversion
open Polynomial
variable (K : Type*) [Field K]

theorem coordinateInversion_polynomial (p : K[X]) :
    coordinateInversion K (algebraMap K[X] (RatFunc K) p) =
      (polynomialEquiv K p : RatFunc K) := by
  have he : (coordinateInversion K).toAlgHom.comp
        (IsScalarTower.toAlgHom K K[X] (RatFunc K)) =
      (polynomialRing K).val.comp (polynomialEquiv K).toAlgHom := by
    apply Polynomial.algHom_ext
    exact (coordinateInversion_X K).trans (polynomialEquiv_X K).symm
  exact AlgHom.congr_fun he p

theorem coordinateInversion_symm_infinity (p : polynomialRing K) :
    (coordinateInversion K).symm (p : RatFunc K) =
      algebraMap K[X] (RatFunc K) ((polynomialEquiv K).symm p) := by
  apply (coordinateInversion K).injective
  rw [AlgEquiv.apply_symm_apply, coordinateInversion_polynomial,
    AlgEquiv.apply_symm_apply]

theorem coordinateInversion_symm_X :
    (coordinateInversion K).symm RatFunc.X = (RatFunc.X : RatFunc K)⁻¹ := by
  apply (coordinateInversion K).injective
  rw [AlgEquiv.apply_symm_apply, map_inv₀, coordinateInversion_X, inv_inv]

end Ladic.RationalInversion
