/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeFourierGrossOverlapInertia
import ReeFourierGrossParameter

/-! The coordinate maps from the original relative torsors are invariant
under the semilinear action on the common overlap. -/

noncomputable section
namespace Ree.FourierGrossStalk
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Ladic Polynomial
open Ree.InfinityChart
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000

variable {F K : Type} [Field F] [CharP F 3] [Field K] [CharP K 3] [Algebra F K]
variable (n : ℕ) (s η : Kˣ) (σ : K ≃+* K)
variable (hs : σ (s : K) = ((η * s : Kˣ) : K)) (hη : η ^ (q n - 1) = 1)

private abbrev A := LaurentPolynomial (LaurentPolynomial F)
private abbrev L := LaurentPolynomial K
private abbrev O := OverlapAlgebra n (s : K)
private abbrev ι := originalFourierProperOverlapQuotientRingHom n s
private abbrev α := overlapInertiaRingMap n s η σ hs hη

theorem overlapQuadraticRingMap_base (v : L (K := K)) :
    overlapQuadraticRingMap n s (algebraMap (L (K := K)) (OriginalLocalFourierQuadraticLaurentAlgebra s) v) =
      ι n s v := by
  have h := AdjoinRoot.liftAlgHom_of (quadraticKummerPolynomial (↑(localQ s) : L (K := K)))
    (originalLocalFourierQuadraticLaurentAlgHom s) (LaurentPolynomial.T 1)
    (originalLocalFourierQuadraticLaurentRoot s) v
  change algebraMap (L (K := K)) (O n s) (LaurentPolynomial.invert
    (originalLocalFourierQuadraticLaurentForward s
      (algebraMap (L (K := K)) (OriginalLocalFourierQuadraticLaurentAlgebra s) v))) = _
  exact congrArg (fun u => algebraMap (L (K := K)) (O n s) (LaurentPolynomial.invert u)) h

theorem overlapCubicRingMap_base (v : L (K := K)) :
    overlapCubicRingMap n s (algebraMap (L (K := K)) (PrimeASAlgebra 3 (localAS n s)) v) =
      ι n s v := by
  change originalFourierLaurentCubicOpenAlgebraEquiv n (s : K)
    (originalLocalFourierCubicFactorNativeRingMap n s
      (algebraMap (L (K := K)) (PrimeASAlgebra 3 (localAS n s)) v)) = _
  rw [originalLocalFourierCubicFactorNativeRingMap_base]
  exact originalFourierLaurentCubicOpenAlgebraEquiv_base n (s : K) _

private theorem localIntegrationMap_constants (p : LaurentPolynomial F) :
    localIntegrationMap (F := F) n s (LaurentPolynomial.C p) =
      LaurentPolynomial.C (originalDescendedLocalParameter (F := F) n s p) := by
  let φ := originalDescendedLocalParameter (F := F) n s
  have hp : unitDescendedParameterMap φ (LaurentPolynomial.C p) = LaurentPolynomial.C (φ p) :=
    LaurentPolynomial.eval₂_C _ _ p
  change unitLaurentScale (s ^ a n) (unitDescendedParameterMap φ (LaurentPolynomial.C p)) = _
  rw [hp]
  exact LaurentPolynomial.eval₂_C _ _ (φ p)

private theorem localIntegrationMap_coordinate :
    localIntegrationMap (F := F) n s (LaurentPolynomial.T 1) =
      LaurentPolynomial.C (↑(s ^ a n) : K) * LaurentPolynomial.T 1 := by
  have h : Units.map (localIntegrationMap (F := F) n s).toMonoidHom
      (multiplicativeCoordinate (LaurentPolynomial F)) =
      unitLaurentConstant (s ^ a n) * multiplicativeCoordinate K := by
    change Units.map (unitLaurentScale (s ^ a n)).toMonoidHom
      (Units.map (unitDescendedParameterMap
        (originalDescendedLocalParameter (F := F) n s)).toMonoidHom
          (multiplicativeCoordinate (LaurentPolynomial F))) = _
    rw [unitDescendedParameterMap_coordinate, unitLaurentScale_coordinate]
  exact congrArg Units.val h

theorem invariantIntegration (fixedF : ∀ x : F, σ (algebraMap F K x) = algebraMap F K x) :
    (α n s η σ hs hη).comp ((ι n s).comp (localIntegrationMap (F := F) n s)) =
      (ι n s).comp (localIntegrationMap (F := F) n s) := by
  have hFix := descendedParameter_fixed (F := F) n s η σ hs hη fixedF
  have hgen := overlapInertia_originalGenerators n s η σ hs hη
  apply IsLocalization.ringHom_ext (Submonoid.powers (X : (LaurentPolynomial F)[X]))
  apply Polynomial.ringHom_ext
  · intro x
    simp only [RingHom.comp_apply, LaurentPolynomial.algebraMap_eq_toLaurent, Polynomial.toLaurent_C,
      localIntegrationMap_constants, overlapInput_constant, overlapInertia_constant]
    exact congrArg (algebraMap K (O n s)) (RingHom.congr_fun hFix x)
  · simp only [RingHom.comp_apply, LaurentPolynomial.algebraMap_eq_toLaurent, Polynomial.toLaurent_X,
      localIntegrationMap_coordinate, map_mul, overlapInput_constant, Units.val_pow_eq_pow_val, map_pow]
    simpa only [map_mul, map_pow] using hgen.1

end Ree.FourierGrossStalk
