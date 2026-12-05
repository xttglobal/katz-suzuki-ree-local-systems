/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.ComponentModel.ASModel
import Ladic.QuadraticASProperSpecialFiberOpen
import Ladic.QuadraticASProperCurve

/-! # The ring maps of `ν₀`: the Gaussian curve onto the cuspidal Artin–Schreier model

The closed fibre model is `M = asModel K 3 (m'+1) (Z²)`: `W³ − W = Z²` with the
chart at infinity `V³ − w^{2(m'+1)} V − w^{3m'+1} = 0` (`w = 1/Z`, `V = w^{m'+1} W`).
The Gaussian curve `Ē` has charts `y² = x³ − x` and `g² = u − u³`
(`u = 1/x`, `g = y/x²`). Put `s = 1 − u²`.

* Affine chart: `Z ↦ y`, `W ↦ x` (`Ladic.GaussianProper.asAffineEquiv`, an isomorphism).
* Chart at infinity, on `D(s)` of the Gaussian infinity chart:
  `w ↦ g³ s⁻²`, `V ↦ g^{3m'+1} s^{−(2m'+1)}` (`nuInfinity`). Indeed `1/y = u²/g = g³/s²`
  and `x/y^{m} = g^{3m−2}/s^{2m−1}` because `g² = u s`.

On the common localisation `T = (Inf_s)_u` both chart maps factor through the
Artin–Schreier overlap ring (`nuOverlap`: `T ↦ 1/y = u g/s`, `W ↦ 1/u`); this gives
the gluing of the scheme map in `ReeNuScheme.lean`.
-/
noncomputable section
namespace Ree.ComponentModel.Nu
open Polynomial Ladic Katz.ComponentModel
open scoped LaurentPolynomial
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-- `3` is prime (local instance with a unique name). -/
local instance reeNuFactThree : Fact (Nat.Prime 3) := ⟨by decide⟩

/-! ## Identities in a commutative ring -/

section Identities
variable {R : Type} [CommRing R]

/-- The equation of the chart at infinity for `w = g³σ²`, `V = g^{3m'+1}σ^{2m'+1}`. -/
theorem infinity_equation (u g σ : R) (m' : ℕ) (hg : g ^ 2 = u - u ^ 3)
    (hσ : (1 - u ^ 2) * σ = 1) :
    (g ^ (3 * m' + 1) * σ ^ (2 * m' + 1)) ^ 3 -
        (g ^ 3 * σ ^ 2) ^ (2 * (m' + 1)) * (g ^ (3 * m' + 1) * σ ^ (2 * m' + 1)) -
      (g ^ 3 * σ ^ 2) ^ (3 * m' + 1) = 0 := by
  set P := g ^ (9 * m' + 3) * σ ^ (6 * m' + 2)
  have hE : (g ^ (3 * m' + 1) * σ ^ (2 * m' + 1)) ^ 3 -
        (g ^ 3 * σ ^ 2) ^ (2 * (m' + 1)) * (g ^ (3 * m' + 1) * σ ^ (2 * m' + 1)) -
      (g ^ 3 * σ ^ 2) ^ (3 * m' + 1) = P * (σ - (g ^ 2) ^ 2 * σ ^ 3 - 1) := by
    simp only [P]
    ring
  rw [hE]
  linear_combination (-(P * σ ^ 3 * (g ^ 2 + (u - u ^ 3)))) * hg +
    (P * (1 - u ^ 2 * σ * (1 + σ * (1 - u ^ 2)))) * hσ

/-- `1/y` for `y = u⁻² g`: `(u σ g)(u⁻² g) = 1`. -/
theorem yinv_mul (U Ui S G : R) (hU : U * Ui = 1) (hS : (1 - U ^ 2) * S = 1)
    (hG : G ^ 2 = U - U ^ 3) : (U * S * G) * (Ui ^ 2 * G) = 1 := by
  linear_combination (U * Ui ^ 2 * S) * hG + ((U * Ui + 1) * (1 - U ^ 2) * S) * hU + hS

/-- The Artin–Schreier overlap equation `W³ − W = y²` at `W = u⁻¹`, `y = u⁻² g`. -/
theorem overlap_equation (U Ui G : R) (hU : U * Ui = 1) (hG : G ^ 2 = U - U ^ 3) :
    Ui ^ 3 - Ui - (Ui ^ 2 * G) ^ 2 = 0 := by
  linear_combination (-Ui ^ 4) * hG + (-Ui ^ 3 + Ui * ((U * Ui) ^ 2 + U * Ui + 1)) * hU

/-- `u⁻¹ (u σ g)^{m'+1} = g^{3m'+1} σ^{2m'+1}`. -/
theorem root_identity (U Ui S G : R) (m' : ℕ) (hU : U * Ui = 1) (hS : (1 - U ^ 2) * S = 1)
    (hG : G ^ 2 = U - U ^ 3) :
    Ui * (U * S * G) ^ (m' + 1) = G ^ (3 * m' + 1) * S ^ (2 * m' + 1) := by
  have h1 : G ^ 2 * S = U := by linear_combination S * hG + U * hS
  calc Ui * (U * S * G) ^ (m' + 1) = (U * Ui) * U ^ m' * S ^ (m' + 1) * G ^ (m' + 1) := by ring
    _ = U ^ m' * S ^ (m' + 1) * G ^ (m' + 1) := by rw [hU, one_mul]
    _ = (G ^ 2 * S) ^ m' * S ^ (m' + 1) * G ^ (m' + 1) := by rw [h1]
    _ = G ^ (3 * m' + 1) * S ^ (2 * m' + 1) := by ring

/-- `u σ g = g³ σ²`. -/
theorem coordinate_identity (U S G : R) (hS : (1 - U ^ 2) * S = 1)
    (hG : G ^ 2 = U - U ^ 3) : U * S * G = G ^ 3 * S ^ 2 := by
  have h1 : G ^ 2 * S = U := by linear_combination S * hG + U * hS
  linear_combination (-(G * S)) * h1

end Identities

/-! ## The rings -/

section Rings
variable (K : Type) [Field K] [CharP K 3]

/-- The Gaussian infinity chart `K[u][g]/(g² − (u − u³))`. -/
abbrev Inf := GaussianProper.InfinityAlgebra K
/-- `u`. -/
abbrev uI : Inf K := algebraMap K[X] (Inf K) X
/-- `g`. -/
abbrev gI : Inf K := quadraticKummerGenerator (X - X ^ 3 : K[X])
/-- `s = 1 − u²`. -/
abbrev sI : Inf K := 1 - uI K ^ 2
/-- The open `D(s)` of the Gaussian infinity chart. -/
abbrev InfS := Localization.Away (sI K)
/-- `(Inf_s)_u`. -/
abbrev Tr := Localization.Away (algebraMap (Inf K) (InfS K) (uI K))

theorem gI_sq : gI K ^ 2 = uI K - uI K ^ 3 := by
  rw [quadraticKummerGenerator_equation, map_sub, map_pow]

/-- `s⁻¹` in `Inf_s`. -/
abbrev σS : InfS K := IsLocalization.Away.invSelf (sI K)

theorem σS_spec : (1 - algebraMap (Inf K) (InfS K) (uI K) ^ 2) * σS K = 1 := by
  have h := IsLocalization.Away.mul_invSelf (S := InfS K) (sI K)
  simpa only [map_sub, map_one, map_pow] using h

theorem gS_sq : algebraMap (Inf K) (InfS K) (gI K) ^ 2 =
    algebraMap (Inf K) (InfS K) (uI K) - algebraMap (Inf K) (InfS K) (uI K) ^ 3 := by
  rw [← map_pow, gI_sq, map_sub, map_pow]

/-- `w ↦ g³ s⁻²`. -/
abbrev wS : InfS K := algebraMap (Inf K) (InfS K) (gI K) ^ 3 * σS K ^ 2
/-- `V ↦ g^{3m'+1} s^{−(2m'+1)}`. -/
abbrev VS (m' : ℕ) : InfS K :=
  algebraMap (Inf K) (InfS K) (gI K) ^ (3 * m' + 1) * σS K ^ (2 * m' + 1)

theorem asReflect_sq (m' : ℕ) : asReflect K 3 (m' + 1) (X ^ 2 : K[X]) = X ^ (3 * m' + 1) := by
  rw [asReflect, reflect_monomial, revAt_le (by omega)]
  congr 1

theorem natDegree_sq_le (m' : ℕ) : (X ^ 2 : K[X]).natDegree ≤ 3 * (m' + 1) := by
  rw [natDegree_X_pow]
  omega

/-- **The chart at infinity of `ν`**: `w ↦ g³ s⁻²`, `V ↦ g^{3m'+1} s^{−(2m'+1)}`. -/
def nuInfinity (m' : ℕ) : asInfinityRing K 3 (m' + 1) (X ^ 2 : K[X]) →+* InfS K :=
  AdjoinRoot.lift (Polynomial.eval₂RingHom (algebraMap K (InfS K)) (wS K)) (VS K m') (by
    rw [asInfinityPolynomial, eval₂_sub, eval₂_sub, eval₂_X_pow, eval₂_mul, eval₂_C, eval₂_C,
      eval₂_X, asReflect_sq]
    simp only [coe_eval₂RingHom, eval₂_X_pow]
    have h3 : (3 - 1) * (m' + 1) = 2 * (m' + 1) := by norm_num
    rw [h3]
    exact infinity_equation _ _ _ m' (gS_sq K) (σS_spec K))

theorem nuInfinity_of (m' : ℕ) (q : K[X]) :
    nuInfinity K m' (algebraMap K[X] _ q) = q.eval₂ (algebraMap K (InfS K)) (wS K) :=
  AdjoinRoot.lift_of _

theorem nuInfinity_root (m' : ℕ) :
    nuInfinity K m' (AdjoinRoot.root _) = VS K m' :=
  AdjoinRoot.lift_root _

/-! ### Units of `T` -/

/-- `u` in `T`. -/
abbrev UT : Tr K := algebraMap (InfS K) (Tr K) (algebraMap (Inf K) (InfS K) (uI K))
/-- `u⁻¹` in `T`. -/
abbrev UiT : Tr K := IsLocalization.Away.invSelf (algebraMap (Inf K) (InfS K) (uI K))
/-- `s⁻¹` in `T`. -/
abbrev ST : Tr K := algebraMap (InfS K) (Tr K) (σS K)
/-- `g` in `T`. -/
abbrev GT : Tr K := algebraMap (InfS K) (Tr K) (algebraMap (Inf K) (InfS K) (gI K))

theorem UT_mul : UT K * UiT K = 1 := IsLocalization.Away.mul_invSelf _

theorem ST_spec : (1 - UT K ^ 2) * ST K = 1 := by
  have h := congrArg (algebraMap (InfS K) (Tr K)) (σS_spec K)
  simpa only [map_mul, map_sub, map_one, map_pow] using h

theorem GT_sq : GT K ^ 2 = UT K - UT K ^ 3 := by
  have h := congrArg (algebraMap (InfS K) (Tr K)) (gS_sq K)
  simpa only [map_mul, map_sub, map_one, map_pow] using h

/-- `1/y = u σ g`, a unit of `T` with inverse `y = u⁻² g`. -/
def yinvUnit : (Tr K)ˣ where
  val := UT K * ST K * GT K
  inv := UiT K ^ 2 * GT K
  val_inv := yinv_mul _ _ _ _ (UT_mul K) (ST_spec K) (GT_sq K)
  inv_val := by rw [mul_comm]; exact yinv_mul _ _ _ _ (UT_mul K) (ST_spec K) (GT_sq K)

/-- **The overlap map** `asOverlapRing → T`: `T ↦ 1/y`, `W ↦ u⁻¹`. -/
def nuOverlap : asOverlapRing K 3 (X ^ 2 : K[X]) →+* Tr K :=
  AdjoinRoot.lift (LaurentPolynomial.eval₂ (algebraMap K (Tr K)) (yinvUnit K)) (UiT K) (by
    rw [primeASPolynomial_eval₂]
    have h : LaurentPolynomial.eval₂ (algebraMap K (Tr K)) (yinvUnit K) (asOpposite K (X ^ 2)) =
        (UiT K ^ 2 * GT K) ^ 2 := by
      simp only [asOpposite, coe_eval₂RingHom, map_pow]
      rw [eval₂_X, LaurentPolynomial.eval₂_T, zpow_neg_one]
      rfl
    rw [h]
    exact overlap_equation _ _ _ (UT_mul K) (GT_sq K))

theorem nuOverlap_laurent :
    (nuOverlap K).comp (algebraMap K[T;T⁻¹] (asOverlapRing K 3 (X ^ 2 : K[X]))) =
      LaurentPolynomial.eval₂ (algebraMap K (Tr K)) (yinvUnit K) := by
  refine RingHom.ext fun x => ?_
  simp only [RingHom.comp_apply, AdjoinRoot.algebraMap_eq, nuOverlap, AdjoinRoot.lift_of]

theorem nuOverlap_generator :
    nuOverlap K (primeASGenerator 3 (asOpposite K (X ^ 2 : K[X]))) = UiT K :=
  AdjoinRoot.lift_root _

/-! ### The two chart maps into `T` -/

/-- The Gaussian overlap `Ov = Inf_u` into `T`. -/
def ovT : GaussianProper.OverlapAlgebra K →+* Tr K :=
  IsLocalization.Away.lift (uI K) (S := GaussianProper.OverlapAlgebra K)
    (g := (algebraMap (InfS K) (Tr K)).comp (algebraMap (Inf K) (InfS K)))
    (IsLocalization.Away.algebraMap_isUnit (S := Tr K) (algebraMap (Inf K) (InfS K) (uI K)))

theorem ovT_of (x : Inf K) :
    ovT K (algebraMap (Inf K) (GaussianProper.OverlapAlgebra K) x) =
      algebraMap (InfS K) (Tr K) (algebraMap (Inf K) (InfS K) x) :=
  IsLocalization.lift_eq _ _

theorem ovT_comp : (ovT K).comp (algebraMap (Inf K) (GaussianProper.OverlapAlgebra K)) =
    (algebraMap (InfS K) (Tr K)).comp (algebraMap (Inf K) (InfS K)) :=
  RingHom.ext (ovT_of K)

theorem ovT_inv :
    ovT K (↑(GaussianReciprocal.infinityCoordinateUnit (K := K))⁻¹) = UiT K := by
  have h1 : UT K * ovT K (↑(GaussianReciprocal.infinityCoordinateUnit (K := K))⁻¹) = 1 := by
    rw [show UT K = ovT K (algebraMap (Inf K) (GaussianProper.OverlapAlgebra K) (uI K)) from
      (ovT_of K _).symm, ← map_mul]
    change ovT K (↑(GaussianReciprocal.infinityCoordinateUnit (K := K)) *
      ↑(GaussianReciprocal.infinityCoordinateUnit (K := K))⁻¹) = 1
    rw [Units.mul_inv, map_one]
  calc ovT K (↑(GaussianReciprocal.infinityCoordinateUnit (K := K))⁻¹)
      = (UT K * UiT K) * ovT K (↑(GaussianReciprocal.infinityCoordinateUnit (K := K))⁻¹) := by
        rw [UT_mul, one_mul]
    _ = UiT K * (UT K * ovT K (↑(GaussianReciprocal.infinityCoordinateUnit (K := K))⁻¹)) := by
        ring
    _ = UiT K := by rw [h1, mul_one]

theorem algebraMap_Tr (a : K) : algebraMap K (Tr K) a =
    algebraMap (InfS K) (Tr K) (algebraMap (Inf K) (InfS K) (algebraMap K[X] (Inf K) (C a))) := by
  rw [IsScalarTower.algebraMap_apply K (InfS K) (Tr K),
    IsScalarTower.algebraMap_apply K (Inf K) (InfS K),
    IsScalarTower.algebraMap_apply K K[X] (Inf K), Polynomial.algebraMap_eq]

/-- The affine chart of `ν` read on `T`: `Z ↦ y`, `W ↦ x`. -/
def ra : asAffineRing K 3 (X ^ 2 : K[X]) →+* Tr K :=
  (ovT K).comp ((GaussianReciprocal.affineOverlapMap (K := K)).comp
    (GaussianProper.asAffineEquiv (K := K)).toAlgHom.toRingHom)

/-- The chart at infinity of `ν` read on `T`. -/
def rb (m' : ℕ) : asInfinityRing K 3 (m' + 1) (X ^ 2 : K[X]) →+* Tr K :=
  (algebraMap (InfS K) (Tr K)).comp (nuInfinity K m')

theorem asAffineOverlap_generator :
    asAffineOverlap (O := K) (p := 3) (F := (X ^ 2 : K[X])) (primeASGenerator 3 (X ^ 2 : K[X])) =
      primeASGenerator 3 (asOpposite K (X ^ 2 : K[X])) := by
  letI := (asOpposite K).toAlgebra
  letI : Module K[X] K[T;T⁻¹] := Algebra.toModule
  exact primeASTensorForward_generator 3 (B := K[T;T⁻¹]) (X ^ 2 : K[X])

theorem asInfinityOverlap_root (m' : ℕ) :
    asInfinityOverlap (natDegree_sq_le K m')
        (AdjoinRoot.root (asInfinityPolynomial K 3 (m' + 1) (X ^ 2 : K[X]))) =
      primeASGenerator 3 (asOpposite K (X ^ 2 : K[X])) *
        algebraMap K[T;T⁻¹] (asOverlapRing K 3 (X ^ 2 : K[X]))
          (LaurentPolynomial.T ((m' + 1 : ℕ) : ℤ)) := by
  letI := (asLaurent K).toAlgebra
  letI : Module K[X] K[T;T⁻¹] := Algebra.toModule
  change (asInfinityTensorEquiv (natDegree_sq_le K m'))
    (1 ⊗ₜ AdjoinRoot.root (asInfinityPolynomial K 3 (m' + 1) (X ^ 2 : K[X]))) = _
  rw [asInfinityTensorEquiv, AlgEquiv.trans_apply, AlgEquiv.trans_apply,
    Ree.InfinityChart.rootBaseChange_root]
  have h := AdjoinRoot.algEquivOfEq_root (R := K[T;T⁻¹])
    (Polynomial.map (asLaurent K) (asInfinityPolynomial K 3 (m' + 1) (X ^ 2 : K[X])))
    (scaledASPolynomial 3 (asOpposite K (X ^ 2 : K[X])) (asScale K (m' + 1)))
    (asInfinityPolynomial_laurent (natDegree_sq_le K m'))
  exact (congrArg (scaledASEquiv 3 (asOpposite K (X ^ 2 : K[X])) (asScale K (m' + 1))) h).trans
    (scaledASForward_root _ _ _)

/-- **Affine half of the gluing identity**: `nuOverlap ∘ asAffineOverlap = ra`. -/
theorem nuOverlap_affine :
    (nuOverlap K).comp (asAffineOverlap (O := K) (p := 3) (F := (X ^ 2 : K[X]))) = ra K := by
  apply AdjoinRoot.ringHom_ext
  · rw [RingHom.comp_assoc, ← AdjoinRoot.algebraMap_eq, asAffineOverlap_base,
      ← RingHom.comp_assoc, nuOverlap_laurent]
    apply Polynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, asOpposite, coe_eval₂RingHom, eval₂_C,
        LaurentPolynomial.eval₂_C]
      rw [algebraMap_Tr, ← ovT_of]
      have h := (GaussianProper.asAffineEquiv (K := K)).commutes a
      change _ = ovT K (GaussianReciprocal.affineOverlapMap
        ((GaussianProper.asAffineEquiv (K := K)) (algebraMap K _ a)))
      rw [h]
      have h2 := GaussianReciprocal.affineOverlapMap_coefficient (K := K) (C a)
      rw [eval₂_C] at h2
      change _ = ovT K (GaussianReciprocal.affineOverlapMap
        (algebraMap K[X] (GaussianProper.AffineAlgebra K) (C a)))
      rw [h2]
      rfl
    · simp only [RingHom.comp_apply, asOpposite, coe_eval₂RingHom, eval₂_X, ra]
      rw [LaurentPolynomial.eval₂_T, zpow_neg_one]
      change UiT K ^ 2 * GT K = ovT K (GaussianReciprocal.affineOverlapMap
        ((GaussianProper.asAffineEquiv (K := K)) (quadraticASCurveX K)))
      rw [GaussianProper.asAffineEquiv_X, GaussianReciprocal.affineOverlapMap_root, map_mul,
        map_pow, ovT_inv]
      rw [GaussianReciprocal.infinityRoot, ovT_of]
  · change nuOverlap K (asAffineOverlap (primeASGenerator 3 (X ^ 2 : K[X]))) =
      ovT K (GaussianReciprocal.affineOverlapMap
        ((GaussianProper.asAffineEquiv (K := K)) (quadraticASCurveY K)))
    rw [asAffineOverlap_generator, nuOverlap_generator, GaussianProper.asAffineEquiv_Y,
      GaussianReciprocal.affineOverlapMap_coefficient, eval₂_X, ovT_inv]

/-- **Infinity half of the gluing identity**: `nuOverlap ∘ asInfinityOverlap = rb`. -/
theorem nuOverlap_infinity (m' : ℕ) :
    (nuOverlap K).comp (asInfinityOverlap (natDegree_sq_le K m')) = rb K m' := by
  apply AdjoinRoot.ringHom_ext
  · rw [RingHom.comp_assoc, ← AdjoinRoot.algebraMap_eq, asInfinityOverlap_base,
      ← RingHom.comp_assoc, nuOverlap_laurent]
    apply Polynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, asLaurent, coe_eval₂RingHom, eval₂_C,
        LaurentPolynomial.eval₂_C, rb]
      rw [nuInfinity_of, eval₂_C,
        IsScalarTower.algebraMap_apply K (InfS K) (Tr K)]
    · simp only [RingHom.comp_apply, asLaurent, coe_eval₂RingHom, eval₂_X, rb]
      rw [LaurentPolynomial.eval₂_T, zpow_one, nuInfinity_of,
        eval₂_X, map_mul, map_pow, map_pow]
      exact coordinate_identity _ _ _ (ST_spec K) (GT_sq K)
  · simp only [RingHom.comp_apply, rb]
    rw [asInfinityOverlap_root, map_mul, nuOverlap_generator,
      ← RingHom.comp_apply (nuOverlap K), nuOverlap_laurent, LaurentPolynomial.eval₂_T_n,
      nuInfinity_root, map_mul, map_pow, map_pow]
    exact root_identity _ _ _ _ m' (UT_mul K) (ST_spec K) (GT_sq K)

end Rings

end Ree.ComponentModel.Nu
