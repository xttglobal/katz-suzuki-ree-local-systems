/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.ReeFullTensorDescent
public import Ladic.QuadraticKummerAlgebra
public import Mathlib.AlgebraicGeometry.Pullbacks

/-! The quadratic torsor sqrt(sW) on the original local Fourier Gm is the
Laurent x-line under the coordinate W=x²/s. The algebra and scheme
comparisons are constructed, including the universal root and projection to
the original W-line. -/

@[expose] public noncomputable section
namespace Ree
open Polynomial Ladic CategoryTheory AlgebraicGeometry
open scoped LaurentPolynomial
variable {K : Type} [Field K] [CharP K 3]
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

def originalLocalFourierQuadraticLaurentMap (s : Kˣ) : K[T;T⁻¹] →+* K[T;T⁻¹] :=
  LaurentPolynomial.eval₂ LaurentPolynomial.C
    ((laurentConstantUnit s)⁻¹ * multiplicativeCoordinate K ^ 2)

theorem originalLocalFourierQuadraticLaurentMap_C (s : Kˣ) (a : K) :
    originalLocalFourierQuadraticLaurentMap s (LaurentPolynomial.C a) =
      LaurentPolynomial.C a := LaurentPolynomial.eval₂_C _ _ a

theorem originalLocalFourierQuadraticLaurentMap_T (s : Kˣ) :
    originalLocalFourierQuadraticLaurentMap s (LaurentPolynomial.T 1) =
      LaurentPolynomial.C (↑s⁻¹ : K) * LaurentPolynomial.T 1 ^ 2 := by
  change LaurentPolynomial.eval₂ LaurentPolynomial.C
    ((laurentConstantUnit s)⁻¹ * multiplicativeCoordinate K ^ 2)
      (LaurentPolynomial.T 1) = _
  simp only [LaurentPolynomial.eval₂_T, zpow_one, Units.val_mul,
    Units.val_pow_eq_pow_val]
  rfl

abbrev OriginalLocalFourierQuadraticLaurentAlgebra (s : Kˣ) :=
  QuadraticKummerAlgebra (↑(laurentConstantUnit s * multiplicativeCoordinate K) : K[T;T⁻¹])

def originalLocalFourierQuadraticLaurentAlgHom (s : Kˣ) : K[T;T⁻¹] →ₐ[K] K[T;T⁻¹] where
  __ := originalLocalFourierQuadraticLaurentMap s
  commutes' a := LaurentPolynomial.eval₂_C _ _ a

theorem originalLocalFourierQuadraticLaurentRoot (s : Kˣ) :
    (quadraticKummerPolynomial
      (↑(laurentConstantUnit s * multiplicativeCoordinate K) : K[T;T⁻¹])).eval₂
        (originalLocalFourierQuadraticLaurentMap s) (LaurentPolynomial.T 1) = 0 := by
  rw [quadraticKummerPolynomial_eval₂]
  change LaurentPolynomial.T 1 ^ 2 -
    originalLocalFourierQuadraticLaurentMap s
      (LaurentPolynomial.C (s : K) * LaurentPolynomial.T 1) = 0
  rw [map_mul, originalLocalFourierQuadraticLaurentMap_C,
    originalLocalFourierQuadraticLaurentMap_T]
  change LaurentPolynomial.T 1 ^ 2 - LaurentPolynomial.C (s : K) *
    (LaurentPolynomial.C (↑s⁻¹ : K) * LaurentPolynomial.T 1 ^ 2) = 0
  rw [← mul_assoc, ← map_mul]
  simp

def originalLocalFourierQuadraticLaurentForward (s : Kˣ) :
    OriginalLocalFourierQuadraticLaurentAlgebra s →ₐ[K] K[T;T⁻¹] :=
  AdjoinRoot.liftAlgHom
    (quadraticKummerPolynomial (↑(laurentConstantUnit s * multiplicativeCoordinate K) : K[T;T⁻¹]))
    (originalLocalFourierQuadraticLaurentAlgHom s) (LaurentPolynomial.T 1)
    (originalLocalFourierQuadraticLaurentRoot s)

def originalLocalFourierQuadraticLaurentBackward (s : Kˣ) :
    K[T;T⁻¹] →ₐ[K] OriginalLocalFourierQuadraticLaurentAlgebra s where
  __ := LaurentPolynomial.eval₂ (algebraMap K (OriginalLocalFourierQuadraticLaurentAlgebra s))
    (quadraticKummerRootUnit (laurentConstantUnit s * multiplicativeCoordinate K))
  commutes' a := LaurentPolynomial.eval₂_C _ _ a

theorem originalLocalFourierQuadraticLaurentForward_root (s : Kˣ) :
    originalLocalFourierQuadraticLaurentForward s
      (quadraticKummerGenerator (↑(laurentConstantUnit s * multiplicativeCoordinate K) : K[T;T⁻¹])) =
        LaurentPolynomial.T 1 := AdjoinRoot.liftAlgHom_root _ _ _ _

theorem originalLocalFourierQuadraticLaurent_leftInverse (s : Kˣ) :
    (originalLocalFourierQuadraticLaurentBackward s).comp
      (originalLocalFourierQuadraticLaurentForward s) = AlgHom.id K _ := by
  apply AlgHom.coe_ringHom_injective
  apply AdjoinRoot.ringHom_ext
  · apply IsLocalization.ringHom_ext (Submonoid.powers (X : K[X]))
    apply Polynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, AlgHom.comp_apply, AlgHom.id_apply,
        LaurentPolynomial.algebraMap_eq_toLaurent, Polynomial.toLaurent_C]
      change originalLocalFourierQuadraticLaurentBackward s
        (originalLocalFourierQuadraticLaurentForward s
          (algebraMap K (OriginalLocalFourierQuadraticLaurentAlgebra s) a)) =
        algebraMap K (OriginalLocalFourierQuadraticLaurentAlgebra s) a
      rw [AlgHom.commutes, AlgHom.commutes]
    · simp only [RingHom.comp_apply, AlgHom.comp_apply, AlgHom.id_apply,
        LaurentPolynomial.algebraMap_eq_toLaurent, Polynomial.toLaurent_X]
      change originalLocalFourierQuadraticLaurentBackward s
        (originalLocalFourierQuadraticLaurentForward s
          (algebraMap K[T;T⁻¹] (OriginalLocalFourierQuadraticLaurentAlgebra s)
            (LaurentPolynomial.T 1))) =
        algebraMap K[T;T⁻¹] (OriginalLocalFourierQuadraticLaurentAlgebra s)
          (LaurentPolynomial.T 1)
      have hf : originalLocalFourierQuadraticLaurentForward s
          (algebraMap K[T;T⁻¹] (OriginalLocalFourierQuadraticLaurentAlgebra s)
            (LaurentPolynomial.T 1)) =
          originalLocalFourierQuadraticLaurentMap s (LaurentPolynomial.T 1) :=
        AdjoinRoot.liftAlgHom_of
          (quadraticKummerPolynomial
            (↑(laurentConstantUnit s * multiplicativeCoordinate K) : K[T;T⁻¹]))
          (originalLocalFourierQuadraticLaurentAlgHom s) (LaurentPolynomial.T 1)
          (originalLocalFourierQuadraticLaurentRoot s) (LaurentPolynomial.T 1)
      rw [hf]
      change originalLocalFourierQuadraticLaurentBackward s
        (originalLocalFourierQuadraticLaurentMap s (LaurentPolynomial.T 1)) = _
      rw [originalLocalFourierQuadraticLaurentMap_T]
      change LaurentPolynomial.eval₂
        (algebraMap K (OriginalLocalFourierQuadraticLaurentAlgebra s))
        (quadraticKummerRootUnit (laurentConstantUnit s * multiplicativeCoordinate K))
          (LaurentPolynomial.C (↑s⁻¹ : K) * LaurentPolynomial.T 1 ^ 2) = _
      rw [map_mul, map_pow, LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T]
      simp only [zpow_one]
      change algebraMap K (OriginalLocalFourierQuadraticLaurentAlgebra s) (↑s⁻¹ : K) *
        quadraticKummerGenerator
          (↑(laurentConstantUnit s * multiplicativeCoordinate K) : K[T;T⁻¹]) ^ 2 = _
      rw [quadraticKummerGenerator_equation]
      change algebraMap K[T;T⁻¹] (OriginalLocalFourierQuadraticLaurentAlgebra s)
        (LaurentPolynomial.C (↑s⁻¹ : K)) *
        algebraMap K[T;T⁻¹] (OriginalLocalFourierQuadraticLaurentAlgebra s)
          (LaurentPolynomial.C (s : K) * LaurentPolynomial.T 1) = _
      rw [← map_mul, ← mul_assoc, ← map_mul]
      simp
  · change originalLocalFourierQuadraticLaurentBackward s
      (originalLocalFourierQuadraticLaurentForward s
        (quadraticKummerGenerator
          (↑(laurentConstantUnit s * multiplicativeCoordinate K) : K[T;T⁻¹]))) = _
    rw [originalLocalFourierQuadraticLaurentForward_root]
    change LaurentPolynomial.eval₂ _
      (quadraticKummerRootUnit (laurentConstantUnit s * multiplicativeCoordinate K))
        (LaurentPolynomial.T 1) = _
    simp only [LaurentPolynomial.eval₂_T, zpow_one]
    rfl

theorem originalLocalFourierQuadraticLaurent_rightInverse (s : Kˣ) :
    (originalLocalFourierQuadraticLaurentForward s).comp
      (originalLocalFourierQuadraticLaurentBackward s) = AlgHom.id K _ := by
  apply AlgHom.coe_ringHom_injective
  apply IsLocalization.ringHom_ext (Submonoid.powers (X : K[X]))
  apply Polynomial.ringHom_ext
  · intro a
    simp only [RingHom.comp_apply, AlgHom.comp_apply, AlgHom.id_apply,
      LaurentPolynomial.algebraMap_eq_toLaurent, Polynomial.toLaurent_C]
    change originalLocalFourierQuadraticLaurentForward s
      (originalLocalFourierQuadraticLaurentBackward s (algebraMap K K[T;T⁻¹] a)) =
      algebraMap K K[T;T⁻¹] a
    rw [AlgHom.commutes, AlgHom.commutes]
  · simp only [RingHom.comp_apply, AlgHom.comp_apply, AlgHom.id_apply,
      LaurentPolynomial.algebraMap_eq_toLaurent, Polynomial.toLaurent_X]
    change originalLocalFourierQuadraticLaurentForward s
      (originalLocalFourierQuadraticLaurentBackward s (LaurentPolynomial.T 1)) =
      LaurentPolynomial.T 1
    change originalLocalFourierQuadraticLaurentForward s
      (LaurentPolynomial.eval₂ _
        (quadraticKummerRootUnit (laurentConstantUnit s * multiplicativeCoordinate K))
          (LaurentPolynomial.T 1)) = _
    simp only [LaurentPolynomial.eval₂_T, zpow_one]
    exact originalLocalFourierQuadraticLaurentForward_root s

def originalLocalFourierQuadraticLaurentEquiv (s : Kˣ) :
    OriginalLocalFourierQuadraticLaurentAlgebra s ≃ₐ[K] K[T;T⁻¹] where
  __ := originalLocalFourierQuadraticLaurentForward s
  invFun := originalLocalFourierQuadraticLaurentBackward s
  left_inv a := AlgHom.congr_fun (originalLocalFourierQuadraticLaurent_leftInverse s) a
  right_inv a := AlgHom.congr_fun (originalLocalFourierQuadraticLaurent_rightInverse s) a

def originalLocalFourierQuadraticLaurentCoverIso (s : Kˣ) :
    Spec (.of K[T;T⁻¹]) ≅ quadraticKummerCover (laurentConstantUnit s * multiplicativeCoordinate K) :=
  Scheme.Spec.mapIso (originalLocalFourierQuadraticLaurentEquiv s).toRingEquiv.toCommRingCatIso.op

theorem originalLocalFourierQuadraticLaurentCoverIso_projection (s : Kˣ) :
    (originalLocalFourierQuadraticLaurentCoverIso s).hom ≫
      quadraticKummerCoverMap (laurentConstantUnit s * multiplicativeCoordinate K) =
        Spec.map (CommRingCat.ofHom (originalLocalFourierQuadraticLaurentMap s)) := by
  change Spec.map (CommRingCat.ofHom (originalLocalFourierQuadraticLaurentEquiv s).toRingHom) ≫
    Spec.map (CommRingCat.ofHom (algebraMap K[T;T⁻¹]
      (OriginalLocalFourierQuadraticLaurentAlgebra s))) = _
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro p
  change originalLocalFourierQuadraticLaurentForward s
    (algebraMap K[T;T⁻¹] (OriginalLocalFourierQuadraticLaurentAlgebra s) p) =
      originalLocalFourierQuadraticLaurentMap s p
  exact AdjoinRoot.liftAlgHom_of
    (quadraticKummerPolynomial (↑(laurentConstantUnit s * multiplicativeCoordinate K) : K[T;T⁻¹]))
    (originalLocalFourierQuadraticLaurentAlgHom s) (LaurentPolynomial.T 1)
    (originalLocalFourierQuadraticLaurentRoot s) p

end Ree
