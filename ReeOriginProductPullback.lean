/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.OriginalLocalFourierProductCurve
import Ree.OriginalLaurentZeroQuadraticASChart
import Ladic.ValuationPolynomialUnitGaussCompletion
import Ladic.NormedCharacteristicThreeASGauge
import Ladic.PrimeASBaseChange
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.RingTheory.TensorProduct.Maps

/-! The origin in the same input coordinate as the paired critical discs.
Keeping this coordinate gives the residue model with equations Z²=W and
Y³-Y=W, finite free over the W-line. -/
noncomputable section
namespace Ree.LaurentTower

open Ladic Polynomial
open scoped TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000

private theorem scaledKummerRoot_square {R : Type} [CommRing R] (a : R) (d : Rˣ) :
    (algebraMap R (QuadraticKummerAlgebra a) (d : R) * quadraticKummerGenerator a)^2 =
      algebraMap R (QuadraticKummerAlgebra a) ((d : R)^2 * a) := by
  rw [mul_pow, quadraticKummerGenerator_equation, ← map_pow, ← map_mul]

private def scaledKummerForward {R : Type} [CommRing R] (a : R) (d : Rˣ) :
    QuadraticKummerAlgebra ((d : R)^2 * a) →ₐ[R] QuadraticKummerAlgebra a :=
  quadraticKummerLift ((d : R)^2 * a)
    (algebraMap R (QuadraticKummerAlgebra a) (d : R) * quadraticKummerGenerator a)
    (scaledKummerRoot_square a d)

private def scaledKummerEquiv {R : Type} [CommRing R] (a : R) (d : Rˣ) :
    QuadraticKummerAlgebra ((d : R)^2 * a) ≃ₐ[R] QuadraticKummerAlgebra a := by
  let high := (d : R)^2 * a
  let f := scaledKummerForward a d
  let g := quadraticKummerLift a
    (algebraMap R (QuadraticKummerAlgebra high) (↑d⁻¹ : R) * quadraticKummerGenerator high) (by
      rw [mul_pow, quadraticKummerGenerator_equation, ← map_pow, ← map_mul]
      change algebraMap R (QuadraticKummerAlgebra high)
        ((↑d⁻¹ : R)^2 * ((d : R)^2 * a)) = _
      rw [← mul_assoc, ← mul_pow]
      simp)
  refine AlgEquiv.ofAlgHom f g ?_ ?_
  · apply quadraticKummerAlgebra_hom_ext
    change f (g (quadraticKummerGenerator a)) = quadraticKummerGenerator a
    dsimp only [f, g, scaledKummerForward]
    rw [quadraticKummerLift_generator, map_mul, AlgHom.commutes, quadraticKummerLift_generator,
      ← mul_assoc, ← map_mul]
    simp
  · apply quadraticKummerAlgebra_hom_ext
    change g (f (quadraticKummerGenerator high)) = quadraticKummerGenerator high
    dsimp only [f, g, scaledKummerForward]
    rw [quadraticKummerLift_generator, map_mul, AlgHom.commutes, quadraticKummerLift_generator,
      ← mul_assoc, ← map_mul]
    simp

private theorem scaledKummerEquiv_generator {R : Type} [CommRing R] (a : R) (d : Rˣ) :
    scaledKummerEquiv a d (quadraticKummerGenerator ((d : R)^2 * a)) =
      algebraMap R (QuadraticKummerAlgebra a) (d : R) * quadraticKummerGenerator a := by
  change scaledKummerForward a d (quadraticKummerGenerator ((d : R)^2 * a)) = _
  exact quadraticKummerLift_generator ((d : R)^2 * a)
    (algebraMap R (QuadraticKummerAlgebra a) (d : R) * quadraticKummerGenerator a)
    (scaledKummerRoot_square a d)

private def scaledKummerTransport {R : Type} [CommRing R] (a b : R) (d : Rˣ)
    (hab : b = (d : R)^2 * a) : QuadraticKummerAlgebra b ≃ₐ[R] QuadraticKummerAlgebra a := by
  subst b
  exact scaledKummerEquiv a d

private theorem scaledKummerTransport_generator {R : Type} [CommRing R] (a b : R) (d : Rˣ)
    (hab : b = (d : R)^2 * a) :
    scaledKummerTransport a b d hab (quadraticKummerGenerator b) =
      algebraMap R (QuadraticKummerAlgebra a) (d : R) * quadraticKummerGenerator a := by
  subst b
  exact scaledKummerEquiv_generator a d

variable {L : Type} [Field L] [CharP L 3]
variable (v : Valuation L NNReal) (n : ℕ) (s : L)

local notation "G" => unitGaussCompletion v
local notation "φ" => polynomialUnitGaussEmbedding v

/-- The integration coordinate is scaled by the original origin radius. -/
def originProductDiscMap : L[X] →+* G :=
  (φ).comp (Polynomial.compRingHom (C ((s ^ a n)⁻¹) * X))

private theorem originProductError_strict (hs : s ≠ 0) (hv : 1 < v s) :
    ‖originProductDiscMap v n s (descentPhase n s) - φ X‖ < 1 := by
  change ‖φ ((descentPhase n s).comp (C ((s ^ a n)⁻¹) * X)) - φ X‖ < 1
  rw [← map_sub]
  apply polynomialUnitGaussEmbedding_strict v
  intro j
  let f := (descentPhase n s).comp (C ((s ^ a n)⁻¹) * X) - X
  have he : expand L 2 f = zeroQuadraticChartPhase n s - X^2 := by
    dsimp only [f]
    rw [map_sub, expand_X, expand_eq_comp_X_pow, comp_assoc, mul_comp, C_comp, X_comp]
    rfl
  change v (f.coeff j) < 1
  rw [← coeff_expand_mul (by decide : 0 < (2 : ℕ)), he]
  exact zeroQuadraticChartPhase_error_coeff_small v n s hs hv (j * 2)

/-- The origin chart with the two original root images and its strict
cubic correction. -/
structure OriginProductGaussianPackage {R T : Type} [CommRing R] [NormedCommRing T]
    [Algebra R T] (f a : R) (reduced d error : T) where
  gauge : T
  gauge_strict : ‖gauge‖ < 1
  gauge_equation : gauge^3-gauge = error
  equiv : T ⊗[R] (PrimeASAlgebra 3 f ⊗[R] QuadraticKummerAlgebra a) ≃ₐ[T]
    PrimeASAlgebra 3 reduced ⊗[T] QuadraticKummerAlgebra reduced
  quadratic_image :
    equiv ((1 : T) ⊗ₜ[R] ((1 : PrimeASAlgebra 3 f) ⊗ₜ[R] quadraticKummerGenerator a)) =
      (1 : PrimeASAlgebra 3 reduced) ⊗ₜ[T]
        (algebraMap T (QuadraticKummerAlgebra reduced) d * quadraticKummerGenerator reduced)
  cubic_image :
    equiv ((1 : T) ⊗ₜ[R] (primeASGenerator 3 f ⊗ₜ[R] (1 : QuadraticKummerAlgebra a))) =
      (primeASGenerator 3 reduced + algebraMap T (PrimeASAlgebra 3 reduced) gauge) ⊗ₜ[T]
        (1 : QuadraticKummerAlgebra reduced)

/-- The full origin cover over the integration-line unit chart. -/
def originalOriginProductPackage (hs : s ≠ 0) (hv : 1 < v s) :
    letI : Algebra L[X] G := (originProductDiscMap v n s).toAlgebra
    OriginProductGaussianPackage (descentPhase n s) (C s * X) (φ X)
      (φ (C (zeroQuadraticChartXScale n s))) (originProductDiscMap v n s (descentPhase n s) - φ X) := by
  letI : Algebra L[X] G := (originProductDiscMap v n s).toAlgebra
  let d := zeroQuadraticChartXScale n s
  have hd0 : d ≠ 0 := inv_ne_zero (pow_ne_zero _ hs)
  let D : Gˣ := Units.map ((φ).comp Polynomial.C).toMonoidHom (Units.mk0 d hd0)
  have hq : algebraMap L[X] G (C s * X) = (D : G)^2 * φ X := by
    change φ ((C s * X).comp (C ((s ^ a n)⁻¹) * X)) = (φ (C d))^2 * φ X
    rw [mul_comp, C_comp, X_comp, ← map_pow, ← map_mul, ← C_pow, ← mul_assoc, ← C_mul,
      zeroQuadraticChartXScale_square n s hs, div_eq_mul_inv]
  let f := descentPhase n s
  let q := C s * X
  let fG := originProductDiscMap v n s f
  let qG := originProductDiscMap v n s q
  let err := fG - φ X
  have hsmall := originProductError_strict v n s hs hv
  let g := smallFrobeniusASGauge err
  have hg := smallFrobeniusASGauge_equation err hsmall
  let cubic : G ⊗[L[X]] LocalQuotientCurveAlgebra n s ≃ₐ[G] PrimeASAlgebra 3 (φ X) :=
    (primeASBaseChangeEquiv 3 f).trans (primeASPhaseShiftEquiv 3 fG (φ X) g hg)
  let quad := (quadraticKummerBaseChangeEquiv (B := G) q).trans
    (scaledKummerTransport (φ X) qG D hq)
  let changeBase := ((Algebra.TensorProduct.assoc L[X] L[X] G G
      (LocalQuotientCurveAlgebra n s) (OriginalLocalFourierQuadraticAlgebra s)).symm.trans
    (Algebra.TensorProduct.cancelBaseChange L[X] G G
      (G ⊗[L[X]] LocalQuotientCurveAlgebra n s) (OriginalLocalFourierQuadraticAlgebra s)).symm)
  refine ⟨g, (smallFrobeniusASGauge_norm err hsmall
    (unitGaussCompletion_norm_nonarchimedean v)).trans_lt hsmall, hg,
    changeBase.trans (Algebra.TensorProduct.congr cubic quad), ?_, ?_⟩
  · have hqgen : quad ((1 : G) ⊗ₜ[L[X]] quadraticKummerGenerator q) =
        algebraMap G (QuadraticKummerAlgebra (φ X)) (D : G) * quadraticKummerGenerator (φ X) := by
      have ha : quadraticKummerBaseChangeEquiv (B := G) q
          ((1 : G) ⊗ₜ[L[X]] quadraticKummerGenerator q) =
          quadraticKummerGenerator qG := quadraticKummerTensorForward_generator q
      rw [AlgEquiv.trans_apply, ha]
      exact scaledKummerTransport_generator (φ X) qG D hq
    have hc : cubic ((1 : G) ⊗ₜ[L[X]] (1 : LocalQuotientCurveAlgebra n s)) = 1 := by
      change cubic 1 = 1
      exact map_one _
    simp only [changeBase, AlgEquiv.trans_apply, Algebra.TensorProduct.assoc_symm_tmul,
      Algebra.TensorProduct.cancelBaseChange_symm_tmul, Algebra.TensorProduct.congr_apply,
      Algebra.TensorProduct.map_tmul, AlgEquiv.coe_toAlgHom, hc]
    change ((1 : PrimeASAlgebra 3 (φ X)) ⊗ₜ[G]
      quad ((1 : G) ⊗ₜ[L[X]] quadraticKummerGenerator q)) = _
    have hD : (D : G) = φ (C (zeroQuadraticChartXScale n s)) := rfl
    rw [hqgen, hD]
  · have hc : cubic ((1 : G) ⊗ₜ[L[X]] primeASGenerator 3 f) =
        primeASGenerator 3 (φ X) + algebraMap G _ g := by
      have he : (primeASBaseChangeEquiv (B := G) 3 f)
          ((1 : G) ⊗ₜ[L[X]] primeASGenerator 3 f) =
          primeASGenerator 3 fG := primeASTensorForward_generator 3 f
      rw [AlgEquiv.trans_apply, he]
      exact primeASPhaseShiftForward_generator 3 fG (φ X) g hg
    have hqu : quad ((1 : G) ⊗ₜ[L[X]] (1 : OriginalLocalFourierQuadraticAlgebra s)) = 1 := by
      change quad 1 = 1
      exact map_one _
    simp only [changeBase, AlgEquiv.trans_apply, Algebra.TensorProduct.assoc_symm_tmul,
      Algebra.TensorProduct.cancelBaseChange_symm_tmul, Algebra.TensorProduct.congr_apply,
      Algebra.TensorProduct.map_tmul, AlgEquiv.coe_toAlgHom]
    change (cubic ((1 : G) ⊗ₜ[L[X]] primeASGenerator 3 f) ⊗ₜ[G]
      quad ((1 : G) ⊗ₜ[L[X]] (1 : OriginalLocalFourierQuadraticAlgebra s))) = _
    rw [hc, hqu]

/-- The original integration-line cover at zero becomes the tensor product
of the cubic and quadratic unit-coordinate algebras. -/
def originalOriginProductDiscEquiv (hs : s ≠ 0) (hv : 1 < v s) :
    letI : Algebra L[X] G := (originProductDiscMap v n s).toAlgebra
    G ⊗[L[X]] OriginalLocalFourierProductAlgebra n s ≃ₐ[G]
      PrimeASAlgebra 3 (φ X) ⊗[G] QuadraticKummerAlgebra (φ X) :=
  letI : Algebra L[X] G := (originProductDiscMap v n s).toAlgebra
  (originalOriginProductPackage v n s hs hv).equiv

end Ree.LaurentTower
