/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeOriginAmbientSquare
import ReeProductDeckEquivs

/-! The two original deck arrows on the normalized origin. -/

noncomputable section
namespace Ree.LaurentTower
open Ladic Polynomial
open scoped TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 160000

variable {L : Type} [Field L] [CharP L 3]
variable (v : Valuation L NNReal) (n : ℕ) (sv : Lˣ) (hs : 1 < v (sv : L))
local notation "s" => (sv : L)
local notation "G" => unitGaussCompletion v
local notation "φ" => polynomialUnitGaussEmbedding v
local notation "AFF" => OriginalLocalFourierProductAlgebra n s
local notation "BA" => PrimeASAlgebra 3 (φ X)
local notation "BQ" => QuadraticKummerAlgebra (φ X)
local notation "D" => reeOriginPureAlgebra v
local notation "R" => originalOriginPureRestrict v n sv hs
local notation "σ" => RingEquiv.refl L
local notation "hσ" => (fun _ : L => rfl)
local notation "X₀" => ((1 : LocalQuotientCurveAlgebra n s) ⊗ₜ[L[X]] quadraticKummerGenerator (C s * X))
local notation "Y₀" => (localQuotientCurveY n s ⊗ₜ[L[X]] (1 : OriginalLocalFourierQuadraticAlgebra s))

private theorem originDeckRestrict_base (p : L[X]) :
    R (algebraMap L[X] AFF p) = algebraMap G D (originProductDiscMap v n s p) := by
  letI : Algebra L[X] G := (originProductDiscMap v n s).toAlgebra
  let i : AFF →ₐ[L[X]] G ⊗[L[X]] AFF := Algebra.TensorProduct.includeRight
  let E := (originalOriginProductPackage v n s sv.ne_zero hs).equiv
  change E (i (algebraMap L[X] AFF p)) = _
  rw [i.commutes, IsScalarTower.algebraMap_apply L[X] G (G ⊗[L[X]] AFF), E.commutes]
  rfl

private theorem originPureDeck_base (sign : Bool) (d : ZMod 3) (x : G) :
    reeOriginPureAction v σ hσ sign d (algebraMap G D x) = algebraMap G D x := by
  rw [reeOriginPureAction_base, reeGaussSignedIdentity]

/-- The original quadratic deck reflects the normalized origin root. -/
theorem originalOriginQuadraticDeckSquare :
    (reeOriginPureAction v σ hσ true 0).toRingHom.comp R =
      (R).comp (originalProductQuadraticDeckEquiv n s sv.ne_zero).toRingHom := by
  letI : Algebra L[X] G := (originProductDiscMap v n s).toAlgebra
  let p := originalOriginProductPackage v n s sv.ne_zero hs
  rw [originalProductQuadraticDeckEquiv_hom]
  apply originalReeProductRingHom_ext n s
  · apply RingHom.ext
    intro w
    change reeOriginPureAction v σ hσ true 0 (R (algebraMap L[X] AFF w)) =
      R (originalLocalFourierQuadraticTensorReflection n s (algebraMap L[X] AFF w))
    rw [originalProductQuadraticDeck_base, originDeckRestrict_base, originPureDeck_base]
  · change reeOriginPureAction v σ hσ true 0 (R X₀) =
      R (originalLocalFourierQuadraticTensorReflection n s X₀)
    have h : R X₀ = (1 : BA) ⊗ₜ[G]
        (algebraMap G BQ (φ (C (zeroQuadraticChartXScale n s))) * quadraticKummerGenerator (φ X)) :=
      p.quadratic_image
    rw [originalProductQuadraticDeck_X n s sv.ne_zero, map_neg, h,
      reeOriginPureAction_quadratic, reeGaussSignedIdentity]
    simp only [↓reduceIte, mul_neg, TensorProduct.tmul_neg]
  · change reeOriginPureAction v σ hσ true 0 (R Y₀) =
      R (originalLocalFourierQuadraticTensorReflection n s Y₀)
    have h : R Y₀ = ((primeASGenerator 3 (φ X) + algebraMap G BA p.gauge) ⊗ₜ[G] (1 : BQ)) :=
      p.cubic_image
    rw [originalProductQuadraticDeck_Y, h, reeOriginPureAction_cubic, reeGaussSignedIdentity,
      map_zero, zero_add]

/-- The original cubic deck translates the normalized origin ordinate. -/
theorem originalOriginCubicDeckSquare (d : ZMod 3) :
    (reeOriginPureAction v σ hσ false d).toRingHom.comp R =
      (R).comp (originalProductCubicDeckEquiv n s d).toRingHom := by
  letI : Algebra L[X] G := (originProductDiscMap v n s).toAlgebra
  let p := originalOriginProductPackage v n s sv.ne_zero hs
  rw [originalProductCubicDeckEquiv_hom]
  apply originalReeProductRingHom_ext n s
  · apply RingHom.ext
    intro w
    change reeOriginPureAction v σ hσ false d (R (algebraMap L[X] AFF w)) =
      R (originalLocalFourierCubicTensorDeck n s (Multiplicative.ofAdd d) (algebraMap L[X] AFF w))
    rw [originalProductCubicDeck_base, originDeckRestrict_base, originPureDeck_base]
  · change reeOriginPureAction v σ hσ false d (R X₀) =
      R (originalLocalFourierCubicTensorDeck n s (Multiplicative.ofAdd d) X₀)
    have h : R X₀ = (1 : BA) ⊗ₜ[G]
        (algebraMap G BQ (φ (C (zeroQuadraticChartXScale n s))) * quadraticKummerGenerator (φ X)) :=
      p.quadratic_image
    rw [originalProductCubicDeck_X, h, reeOriginPureAction_quadratic, reeGaussSignedIdentity]
    rfl
  · change reeOriginPureAction v σ hσ false d (R Y₀) =
      R (originalLocalFourierCubicTensorDeck n s (Multiplicative.ofAdd d) Y₀)
    have h : R Y₀ = ((primeASGenerator 3 (φ X) + algebraMap G BA p.gauge) ⊗ₜ[G] (1 : BQ)) :=
      p.cubic_image
    rw [originalProductCubicDeck_Y, map_add, originDeckRestrict_base, h,
      reeOriginPureAction_cubic, reeGaussSignedIdentity]
    have hc : originProductDiscMap v n s (C (primeASConstant 3 (A := L) d)) = primeASConstant 3 d := by
      change φ ((C (primeASConstant 3 (A := L) d)).comp (C ((s ^ a n)⁻¹) * X)) = _
      rw [C_comp, ← ZMod.natCast_zmod_val d]
      simp only [map_natCast]
    rw [hc]
    change _ = ((primeASGenerator 3 (φ X) + algebraMap G BA p.gauge) ⊗ₜ[G] (1 : BQ)) +
      ((algebraMap G BA (primeASConstant 3 d)) ⊗ₜ[G] (1 : BQ))
    rw [← TensorProduct.add_tmul, map_add]
    congr 1
    ac_rfl

end Ree.LaurentTower
