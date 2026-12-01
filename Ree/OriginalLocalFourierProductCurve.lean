/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.ReeQuadraticCurveQuotient
public import Ladic.QuadraticKummerBaseChange
public import Mathlib.AlgebraicGeometry.Pullbacks

/-! The descended quadratic-times-cubic cover is the original local
quadratic curve. Both affine projections and the quadratic universal root
are retained. This supplies the geometric cover comparison; cohomological
proper comparison and original numerical rank are separate. -/

@[expose] public noncomputable section
namespace Ree
open Polynomial Ladic CategoryTheory Limits AlgebraicGeometry
open scoped TensorProduct
variable {K : Type} [Field K] [CharP K 3]
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

abbrev OriginalLocalFourierQuadraticAlgebra (s : K) :=
  QuadraticKummerAlgebra (C s * X)

abbrev OriginalLocalFourierProductAlgebra (n : ℕ) (s : K) :=
  LocalQuotientCurveAlgebra n s ⊗[K[X]] OriginalLocalFourierQuadraticAlgebra s

theorem localFourierQuadraticParameter (n : ℕ) (s : K) :
    algebraMap K[X] (LocalQuotientCurveAlgebra n s) (C s * X) =
      quadraticCurveQuotientParameter n s := by
  rw [map_mul]
  change algebraMap K (LocalQuotientCurveAlgebra n s) s *
    algebraMap K[X] (LocalQuotientCurveAlgebra n s) X = _
  rfl

def localFourierQuadraticParameterEquiv (n : ℕ) (s : K) :
    QuadraticKummerAlgebra
      (algebraMap K[X] (LocalQuotientCurveAlgebra n s) (C s * X)) ≃ₐ[
        LocalQuotientCurveAlgebra n s]
      QuadraticCurvePresentation n s :=
  AdjoinRoot.mapAlgEquiv (AlgEquiv.refl :
    LocalQuotientCurveAlgebra n s ≃ₐ[LocalQuotientCurveAlgebra n s]
      LocalQuotientCurveAlgebra n s)
    (quadraticKummerPolynomial
      (algebraMap K[X] (LocalQuotientCurveAlgebra n s) (C s * X)))
    (quadraticKummerPolynomial (quadraticCurveQuotientParameter n s)) (by
      change Associated ((quadraticKummerPolynomial
        (algebraMap K[X] (LocalQuotientCurveAlgebra n s) (C s * X))).map
          (RingHom.id (LocalQuotientCurveAlgebra n s)))
          (quadraticKummerPolynomial (quadraticCurveQuotientParameter n s))
      rw [Polynomial.map_id, localFourierQuadraticParameter]
      )

def originalLocalFourierProductCurveEquiv (n : ℕ) (s : K) (hs : s ≠ 0) :
    letI := quadraticCurveQuotientAlgebra n s
    OriginalLocalFourierProductAlgebra n s ≃ₐ[LocalQuotientCurveAlgebra n s]
      QuadraticLocalCurveAlgebra n s := by
  letI := quadraticCurveQuotientAlgebra n s
  exact ((quadraticKummerBaseChangeEquiv
    (B := LocalQuotientCurveAlgebra n s) (C s * X)).trans
      (localFourierQuadraticParameterEquiv n s)).trans
        (quadraticCurvePresentationEquivOverQuotient n s hs)

theorem originalLocalFourierProductCurveEquiv_root (n : ℕ) (s : K) (hs : s ≠ 0) :
    originalLocalFourierProductCurveEquiv n s hs
      ((Algebra.TensorProduct.includeRight : OriginalLocalFourierQuadraticAlgebra s →ₐ[K[X]]
        OriginalLocalFourierProductAlgebra n s) (quadraticKummerGenerator (C s * X))) =
      quadraticLocalCurveX n s := by
  letI := quadraticCurveQuotientAlgebra n s
  change quadraticCurvePresentationForward n s hs
    (localFourierQuadraticParameterEquiv n s
      (quadraticKummerTensorForward (B := LocalQuotientCurveAlgebra n s) (C s * X)
        ((Algebra.TensorProduct.includeRight : OriginalLocalFourierQuadraticAlgebra s →ₐ[K[X]]
          OriginalLocalFourierProductAlgebra n s) (quadraticKummerGenerator (C s * X))))) = _
  rw [quadraticKummerTensorForward_generator]
  change quadraticCurvePresentationForward n s hs
    (AdjoinRoot.mapAlgEquiv _ _ _ _ (AdjoinRoot.root _)) = _
  simp only [AdjoinRoot.coe_mapAlgEquiv, AdjoinRoot.map_root]
  exact quadraticCurvePresentationForward_root n s hs

def originalLocalFourierQuadraticCoverMap (s : K) :
    Spec (.of (OriginalLocalFourierQuadraticAlgebra s)) ⟶ Spec (.of K[X]) :=
  Spec.map (CommRingCat.ofHom (algebraMap K[X] (OriginalLocalFourierQuadraticAlgebra s)))

def originalLocalFourierCubicCoverMap (n : ℕ) (s : K) :
    localQuotientCurve n s ⟶ Spec (.of K[X]) :=
  Spec.map (CommRingCat.ofHom (algebraMap K[X] (LocalQuotientCurveAlgebra n s)))

def originalLocalFourierProductCurveIso (n : ℕ) (s : K) (hs : s ≠ 0) :
    quadraticLocalCurve n s ≅ pullback (originalLocalFourierCubicCoverMap n s)
      (originalLocalFourierQuadraticCoverMap s) := by
  letI := quadraticCurveQuotientAlgebra n s
  exact Scheme.Spec.mapIso (originalLocalFourierProductCurveEquiv n s hs).toRingEquiv.toCommRingCatIso.op ≪≫
    (pullbackSpecIso K[X] (LocalQuotientCurveAlgebra n s)
      (OriginalLocalFourierQuadraticAlgebra s)).symm

theorem originalLocalFourierProductCurveIso_cubic (n : ℕ) (s : K) (hs : s ≠ 0) :
    (originalLocalFourierProductCurveIso n s hs).hom ≫ pullback.fst _ _ =
      quadraticCurveQuotientMorphism n s := by
  letI := quadraticCurveQuotientAlgebra n s
  change (Spec.map (CommRingCat.ofHom
    (originalLocalFourierProductCurveEquiv n s hs).toRingHom) ≫
      (pullbackSpecIso K[X] (LocalQuotientCurveAlgebra n s)
        (OriginalLocalFourierQuadraticAlgebra s)).inv) ≫ pullback.fst _ _ = _
  rw [Category.assoc, pullbackSpecIso_inv_fst', ← Spec.map_comp]
  apply congrArg (fun f : CommRingCat.of (LocalQuotientCurveAlgebra n s) ⟶
    CommRingCat.of (QuadraticLocalCurveAlgebra n s) => Spec.map f)
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro b
  exact (originalLocalFourierProductCurveEquiv n s hs).commutes b

def originalLocalFourierQuadraticProjection (n : ℕ) (s : K) (hs : s ≠ 0) :
    quadraticLocalCurve n s ⟶ Spec (.of (OriginalLocalFourierQuadraticAlgebra s)) :=
  Spec.map (CommRingCat.ofHom
    ((originalLocalFourierProductCurveEquiv n s hs).toRingHom.comp
      (Algebra.TensorProduct.includeRight : OriginalLocalFourierQuadraticAlgebra s →ₐ[K[X]]
        OriginalLocalFourierProductAlgebra n s).toRingHom))

theorem originalLocalFourierProductCurveIso_quadratic (n : ℕ) (s : K) (hs : s ≠ 0) :
    (originalLocalFourierProductCurveIso n s hs).hom ≫ pullback.snd _ _ =
      originalLocalFourierQuadraticProjection n s hs := by
  change (Spec.map (CommRingCat.ofHom
    (originalLocalFourierProductCurveEquiv n s hs).toRingHom) ≫
      (pullbackSpecIso K[X] (LocalQuotientCurveAlgebra n s)
        (OriginalLocalFourierQuadraticAlgebra s)).inv) ≫ pullback.snd _ _ = _
  rw [Category.assoc, pullbackSpecIso_inv_snd, ← Spec.map_comp]
  rfl

end Ree
