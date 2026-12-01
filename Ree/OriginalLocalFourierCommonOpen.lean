/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.OriginalLocalFourierProductCurve
public import Ree.ReeCurveGluing
public import Mathlib.RingTheory.Localization.BaseChange

/-! The original proper curve's common open is precisely the local Fourier
product curve over the invertible quotient coordinate W=X²/s. The
localization and scheme pullback are constructed from the original chart map,
with its affine projection retained. -/

@[expose] public noncomputable section
namespace Ree.InfinityChart
open Polynomial Ladic CategoryTheory Limits AlgebraicGeometry
open scoped TensorProduct LaurentPolynomial
variable {K : Type} [Field K] [CharP K 3]
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

def originalLocalFourierQuotientCoordinate (n : ℕ) (s : K) :
    K[X] →+* QuadraticLocalCurveAlgebra n s :=
  (quadraticCurveQuotientHom n s).toRingHom.comp
    (algebraMap K[X] (LocalQuotientCurveAlgebra n s))

theorem originalLocalFourierQuotientCoordinate_X (n : ℕ) (s : K) :
    originalLocalFourierQuotientCoordinate n s X =
      algebraMap K (QuadraticLocalCurveAlgebra n s) s⁻¹ * quadraticLocalCurveX n s ^ 2 :=
  quadraticCurveQuotientHom_X n s

theorem originalLocalFourierCommonOpen_localization (n : ℕ) (s : K) (hs : s ≠ 0) :
    letI := (affineOverlapMap n s).toAlgebra
    IsLocalization.Away (originalLocalFourierQuotientCoordinate n s X) (OverlapAlgebra n s) := by
  letI := (affineOverlapMap n s).toAlgebra
  letI : IsLocalization.Away (quadraticLocalCurveX n s) (OverlapAlgebra n s) :=
    affineOverlapMap_localization n s
  haveI : IsLocalization.Away (quadraticLocalCurveX n s * quadraticLocalCurveX n s)
      (OverlapAlgebra n s) :=
    IsLocalization.Away.mul_of_isUnit _ _ (IsLocalization.Away.algebraMap_isUnit
      (quadraticLocalCurveX n s))
  haveI : IsLocalization.Away (quadraticLocalCurveX n s ^ 2) (OverlapAlgebra n s) := by
    simpa only [pow_two] using (inferInstanceAs
      (IsLocalization.Away (quadraticLocalCurveX n s * quadraticLocalCurveX n s)
        (OverlapAlgebra n s)))
  rw [originalLocalFourierQuotientCoordinate_X]
  exact IsLocalization.Away.of_associated
    (associated_unit_mul_left (quadraticLocalCurveX n s ^ 2)
      (algebraMap K (QuadraticLocalCurveAlgebra n s) s⁻¹)
      ((isUnit_iff_ne_zero.mpr (inv_ne_zero hs)).map
        (algebraMap K (QuadraticLocalCurveAlgebra n s)))).symm

def originalLocalFourierCommonOpenTensorEquiv (n : ℕ) (s : K) (hs : s ≠ 0) :
    letI := (originalLocalFourierQuotientCoordinate n s).toAlgebra
    letI := (affineOverlapMap n s).toAlgebra
    QuadraticLocalCurveAlgebra n s ⊗[K[X]] K[T;T⁻¹] ≃ₐ[QuadraticLocalCurveAlgebra n s]
      OverlapAlgebra n s := by
  letI := (originalLocalFourierQuotientCoordinate n s).toAlgebra
  letI := (affineOverlapMap n s).toAlgebra
  letI : IsLocalization.Away (algebraMap K[X] (QuadraticLocalCurveAlgebra n s) X)
      (OverlapAlgebra n s) := originalLocalFourierCommonOpen_localization n s hs
  exact IsLocalization.algEquiv
    (Submonoid.powers (algebraMap K[X] (QuadraticLocalCurveAlgebra n s) X))
    (QuadraticLocalCurveAlgebra n s ⊗[K[X]] K[T;T⁻¹]) (OverlapAlgebra n s)

def originalLocalFourierCurveParameterMap (n : ℕ) (s : K) :
    quadraticLocalCurve n s ⟶ Spec (.of K[X]) :=
  Spec.map (CommRingCat.ofHom (originalLocalFourierQuotientCoordinate n s))

def originalLocalFourierParameterOpen : Spec (.of K[T;T⁻¹]) ⟶ Spec (.of K[X]) :=
  Spec.map (CommRingCat.ofHom (algebraMap K[X] K[T;T⁻¹]))

def originalLocalFourierCommonOpenIso (n : ℕ) (s : K) (hs : s ≠ 0) :
    overlap n s ≅ pullback (originalLocalFourierCurveParameterMap n s)
      (originalLocalFourierParameterOpen (K := K)) := by
  letI := (originalLocalFourierQuotientCoordinate n s).toAlgebra
  letI := (affineOverlapMap n s).toAlgebra
  exact Scheme.Spec.mapIso
      (originalLocalFourierCommonOpenTensorEquiv n s hs).toRingEquiv.toCommRingCatIso.op ≪≫
    (pullbackSpecIso K[X] (QuadraticLocalCurveAlgebra n s) K[T;T⁻¹]).symm

theorem originalLocalFourierCommonOpenIso_affine (n : ℕ) (s : K) (hs : s ≠ 0) :
    (originalLocalFourierCommonOpenIso n s hs).hom ≫ pullback.fst _ _ = toAffine n s := by
  letI := (originalLocalFourierQuotientCoordinate n s).toAlgebra
  letI := (affineOverlapMap n s).toAlgebra
  change (Spec.map (CommRingCat.ofHom
    (originalLocalFourierCommonOpenTensorEquiv n s hs).toRingHom) ≫
      (pullbackSpecIso K[X] (QuadraticLocalCurveAlgebra n s) K[T;T⁻¹]).inv) ≫
        pullback.fst _ _ = _
  rw [Category.assoc, pullbackSpecIso_inv_fst', ← Spec.map_comp]
  apply congrArg (fun f : CommRingCat.of (QuadraticLocalCurveAlgebra n s) ⟶
    CommRingCat.of (OverlapAlgebra n s) => Spec.map f)
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro b
  exact (originalLocalFourierCommonOpenTensorEquiv n s hs).commutes b

end Ree.InfinityChart
