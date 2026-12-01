/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.OriginalLocalFourierProductCurve
public import Ree.ReeQuadraticSign

/-! The quadratic deck generator of the original local product cover is the
original curve reflection under the constructed cover comparison. This
keeps the Fourier sign and proper negative cohomology characters on the
same geometric object. -/

@[expose] public noncomputable section
namespace Ree
open Polynomial Ladic CategoryTheory AlgebraicGeometry
open scoped TensorProduct
variable {K : Type} [Field K] [CharP K 3]
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

def originalLocalFourierQuadraticTensorReflection (n : ℕ) (s : K) :
    OriginalLocalFourierProductAlgebra n s →ₐ[LocalQuotientCurveAlgebra n s]
      OriginalLocalFourierProductAlgebra n s :=
  AlgHom.liftEquiv K[X] (LocalQuotientCurveAlgebra n s)
    (OriginalLocalFourierQuadraticAlgebra s) (OriginalLocalFourierProductAlgebra n s)
    ((Algebra.TensorProduct.includeRight : OriginalLocalFourierQuadraticAlgebra s →ₐ[K[X]]
      OriginalLocalFourierProductAlgebra n s).comp (quadraticKummerDeck (C s * X) (-1)))

theorem originalLocalFourierProductCurveEquiv_reflection (n : ℕ) (s : K) (hs : s ≠ 0) :
    letI := quadraticCurveQuotientAlgebra n s
    (originalLocalFourierProductCurveEquiv n s hs).toAlgHom.comp
        (originalLocalFourierQuadraticTensorReflection n s) =
      (quadraticCurveReflectionOverQuotient n s).toAlgHom.comp
        (originalLocalFourierProductCurveEquiv n s hs).toAlgHom := by
  let AQ := quadraticCurveQuotientAlgebra n s
  let AR : Algebra K[X] (QuadraticLocalCurveAlgebra n s) :=
    ((quadraticCurveQuotientHom n s).toRingHom.comp
      (algebraMap K[X] (LocalQuotientCurveAlgebra n s))).toAlgebra
  letI := AQ
  letI := AR
  letI : SMul (LocalQuotientCurveAlgebra n s) (QuadraticLocalCurveAlgebra n s) :=
    AQ.toSMul
  letI : SMul K[X] (QuadraticLocalCurveAlgebra n s) := AR.toSMul
  letI : IsScalarTower K[X] (LocalQuotientCurveAlgebra n s)
      (QuadraticLocalCurveAlgebra n s) :=
    IsScalarTower.of_algebraMap_eq' (R := K[X])
      (S := LocalQuotientCurveAlgebra n s) (A := QuadraticLocalCurveAlgebra n s) rfl
  have hi : ((originalLocalFourierQuadraticTensorReflection n s).restrictScalars K[X]).comp
      (Algebra.TensorProduct.includeRight : OriginalLocalFourierQuadraticAlgebra s →ₐ[K[X]]
        OriginalLocalFourierProductAlgebra n s) =
      (Algebra.TensorProduct.includeRight : OriginalLocalFourierQuadraticAlgebra s →ₐ[K[X]]
        OriginalLocalFourierProductAlgebra n s).comp (quadraticKummerDeck (C s * X) (-1)) :=
    (AlgHom.liftEquiv K[X] (LocalQuotientCurveAlgebra n s)
      (OriginalLocalFourierQuadraticAlgebra s) (OriginalLocalFourierProductAlgebra n s)).left_inv _
  have hir := AlgHom.congr_fun hi (quadraticKummerGenerator (C s * X))
  have hd : quadraticKummerDeck (C s * X) (-1) (quadraticKummerGenerator (C s * X)) =
      -quadraticKummerGenerator (C s * X) := by
    rw [quadraticKummerDeck_generator]
    norm_num
  apply Algebra.TensorProduct.ext_ring
  apply quadraticKummerAlgebra_hom_ext (C s * X)
  change originalLocalFourierProductCurveEquiv n s hs
      (originalLocalFourierQuadraticTensorReflection n s
        ((Algebra.TensorProduct.includeRight : OriginalLocalFourierQuadraticAlgebra s →ₐ[K[X]]
          OriginalLocalFourierProductAlgebra n s) (quadraticKummerGenerator (C s * X)))) =
    quadraticLocalCurveReflection n s
      (originalLocalFourierProductCurveEquiv n s hs
        ((Algebra.TensorProduct.includeRight : OriginalLocalFourierQuadraticAlgebra s →ₐ[K[X]]
          OriginalLocalFourierProductAlgebra n s) (quadraticKummerGenerator (C s * X))))
  change originalLocalFourierQuadraticTensorReflection n s
      (Algebra.TensorProduct.includeRight (quadraticKummerGenerator (C s * X))) =
    Algebra.TensorProduct.includeRight
      (quadraticKummerDeck (C s * X) (-1) (quadraticKummerGenerator (C s * X))) at hir
  rw [hir, hd, map_neg, map_neg, originalLocalFourierProductCurveEquiv_root,
    quadraticLocalCurveReflection_X]

theorem originalLocalFourierProductSpec_reflection (n : ℕ) (s : K) (hs : s ≠ 0) :
    letI := quadraticCurveQuotientAlgebra n s
    (quadraticLocalCurveReflectionIso n s).hom ≫
        Spec.map (CommRingCat.ofHom (originalLocalFourierProductCurveEquiv n s hs).toRingHom) =
      Spec.map (CommRingCat.ofHom (originalLocalFourierProductCurveEquiv n s hs).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (originalLocalFourierQuadraticTensorReflection n s).toRingHom) := by
  letI := quadraticCurveQuotientAlgebra n s
  change Spec.map (CommRingCat.ofHom (quadraticLocalCurveReflection n s).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (originalLocalFourierProductCurveEquiv n s hs).toRingHom) = _
  rw [← Spec.map_comp, ← Spec.map_comp]
  apply congrArg (fun f : CommRingCat.of (OriginalLocalFourierProductAlgebra n s) ⟶
    CommRingCat.of (QuadraticLocalCurveAlgebra n s) => Spec.map f)
  apply CommRingCat.hom_ext
  exact (congrArg AlgHom.toRingHom
    (originalLocalFourierProductCurveEquiv_reflection n s hs)).symm

end Ree
