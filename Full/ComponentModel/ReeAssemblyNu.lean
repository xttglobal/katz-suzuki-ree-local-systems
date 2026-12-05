/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.ComponentModel.ReeNuCusp

/-! # `ν₀` with the exponent written as an arbitrary `M = m' + 1`

`nu0 K m'` lands in `asModel K 3 (m'+1) (X²)`; the component models use the exponent
`M = scaleExponent n`. `nuM K m' M hM h₂` is `nu0` transported along `hM : m' + 1 = M`,
with its three properties (integral, universally injective, surjective), its affine chart
(`affine_nuM`) and its value at the point at infinity (`gaussianInfinityPoint_nuM`, the cusp
`cuspRingM`: `w ↦ 0`, `V ↦ 0`).
-/
noncomputable section
namespace Ree.ComponentModel.Nu
open Polynomial Ladic Katz.ComponentModel CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false

local instance reeNuMFactThree : Fact (Nat.Prime 3) := ⟨by decide⟩

variable (K : Type) [Field K] [CharP K 3]

theorem asReflect_sq_eval_zero (M : ℕ) :
    (asReflect K 3 M (X ^ 2 : K[X])).eval 0 = 0 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, asReflect, Polynomial.coeff_reflect,
    Polynomial.revAt_le (Nat.zero_le _), Nat.sub_zero, Polynomial.coeff_X_pow]
  rw [if_neg]
  omega

/-- The cusp `(w, V) = (0, 0)` of the chart at infinity of `asModel K 3 M (X²)`. -/
def cuspRingM (M : ℕ) : asInfinityRing K 3 M (X ^ 2 : K[X]) →+* K :=
  AdjoinRoot.lift (Polynomial.evalRingHom (0 : K)) 0 (by
    rw [asInfinityPolynomial, eval₂_sub, eval₂_sub, eval₂_X_pow, eval₂_mul, eval₂_C, eval₂_C,
      eval₂_X]
    change _ - _ - (asReflect K 3 M (X ^ 2 : K[X])).eval 0 = 0
    rw [asReflect_sq_eval_zero]
    simp)

variable (m' M : ℕ) (hM : m' + 1 = M) (h₂ : (X ^ 2 : K[X]).natDegree ≤ 3 * M)

/-- `ν₀` into `asModel K 3 M (X²)`. -/
def nuM : GaussianProper.curve (K := K) ⟶ asModel K 3 M (X ^ 2 : K[X]) h₂ := by
  subst hM
  exact nu0 K m'

theorem nuM_isIntegralHom : IsIntegralHom (nuM K m' M hM h₂) := by
  subst hM
  exact (nu0_universalHomeomorphism K m').1

theorem nuM_universallyInjective : UniversallyInjective (nuM K m' M hM h₂) := by
  subst hM
  exact (nu0_universalHomeomorphism K m').2.1

theorem nuM_surjective : Surjective (nuM K m' M hM h₂) := by
  subst hM
  exact (nu0_universalHomeomorphism K m').2.2

theorem affine_nuM : GaussianProper.affineInclusion ≫ nuM K m' M hM h₂ =
    affineIsoMap K ≫ asAffineChart K 3 M (X ^ 2 : K[X]) h₂ := by
  subst hM
  exact affine_nu0 K m'

theorem gaussianInfinityPoint_nuM :
    Ree.LaurentTower.gaussianInfinityPoint (K := K) ≫ nuM K m' M hM h₂ =
      Spec.map (CommRingCat.ofHom (cuspRingM K M)) ≫ asInfinityChart K 3 M (X ^ 2 : K[X]) h₂ := by
  subst hM
  exact gaussianInfinityPoint_nu0 K m'

end Ree.ComponentModel.Nu

#print axioms Ree.ComponentModel.Nu.nuM_isIntegralHom
#print axioms Ree.ComponentModel.Nu.affine_nuM
#print axioms Ree.ComponentModel.Nu.gaussianInfinityPoint_nuM
