/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.SuzukiQuadraticCechPresentation
import Ladic.OpenAffineChartConstants
import Ladic.NativeModuleScalarCohomology
import Ladic.SheafCohomologyCoefficientModule

/-! Original-constant scalars on representable cohomology and its Ext boundary. -/
noncomputable section
namespace Suzuki
variable {K : Type} [Field K]
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme Ladic Opposite

def quadraticCoherentConstantsMap (n : ℕ) : K →+* Γ(quadraticGluedCurve (K := K) n, ⊤) :=
  schemeGlobalConstants (quadraticGluedCurveStructureMap (K := K) n)

theorem quadraticCoherentOverlap_structure_constants (n : ℕ) :
    (quadraticCurveOverlapToAffine (K := K) n ≫ quadraticGluedAffineInclusion (K := K) n) ≫
      quadraticGluedCurveStructureMap (K := K) n =
        Spec.map (CommRingCat.ofHom (algebraMap K (QuadraticAffineOverlap K n))) := by
  rw [Category.assoc, quadraticGluedAffineInclusion_over]
  change Spec.map (CommRingCat.ofHom (algebraMap _ (QuadraticAffineOverlap K n))) ≫
    Spec.map (CommRingCat.ofHom (algebraMap K _)) = _
  rw [← Spec.map_comp]
  congr 1

theorem quadraticCoherentOverlapSectionsIso_constant (n : ℕ) (a : K) :
    (quadraticCoherentOverlapSectionsIso (K := K) n).hom
      (structuralConstantSection (quadraticGluedCurve (K := K) n)
        (quadraticCoherentConstantsMap (K := K) n) (quadraticCoherentOverlapOpen (K := K) n) a) =
      algebraMap K (QuadraticAffineOverlap K n) a :=
  @openAffineChartSectionsIso_constant
    (.of K) (.of (QuadraticAffineOverlap K n)) (quadraticGluedCurve (K := K) n)
    (quadraticCurveOverlapToAffine (K := K) n ≫ quadraticGluedAffineInclusion (K := K) n)
    (inferInstanceAs (IsOpenImmersion
      (quadraticCurveOverlapToAffine (K := K) n ≫ quadraticGluedAffineInclusion (K := K) n)))
    (quadraticGluedCurveStructureMap (K := K) n)
    (CommRingCat.ofHom (algebraMap K (QuadraticAffineOverlap K n)))
    (quadraticCoherentOverlap_structure_constants (K := K) n) a

def quadraticCoherentScalarAction (n : ℕ) :
    K →+* End (structuralAdditiveSheaf (quadraticGluedCurve (K := K) n)) :=
  nativeModuleScalarAction (quadraticGluedCurve (K := K) n) (quadraticCoherentConstantsMap (K := K) n)
    (SheafOfModules.unit (quadraticGluedCurve (K := K) n).ringCatSheaf)

instance (priority := 2000) quadraticCoherentCoefficientModule (n i : ℕ)
    (U : (quadraticGluedCurve (K := K) n).Opens) :
    Module (K) ((structuralAdditiveSheaf (quadraticGluedCurve (K := K) n)).H'.{0} i U) :=
  sheafCohomologyCoefficientModule _ (quadraticCoherentScalarAction (K := K) n) i U

theorem quadraticCoherentScalarAction_apply (n : ℕ) (a : K)
    (U : (quadraticGluedCurve (K := K) n).Opens) (x : Γ(quadraticGluedCurve (K := K) n, U)) :
    (quadraticCoherentScalarAction (K := K) n a).hom.app (op U) x =
      structuralConstantSection (quadraticGluedCurve (K := K) n) (quadraticCoherentConstantsMap (K := K) n) U a * x := rfl

set_option backward.isDefEq.respectTransparency false in
theorem quadraticCoherentOverlapZeroEquiv_smul (n : ℕ) (a : K)
    (x : (structuralAdditiveSheaf (quadraticGluedCurve (K := K) n)).H'.{0} 0 (quadraticCoherentOverlapOpen (K := K) n)) :
    quadraticCoherentOverlapZeroEquiv (K := K) n (a • x) = a • quadraticCoherentOverlapZeroEquiv (K := K) n x := by
  change (quadraticCoherentOverlapSectionsIso (K := K) n).hom
    (sheafCohomologyRepresentableZeroEquiv _ _ _ (a • x)) = _
  rw [sheafCohomologyRepresentableZeroEquiv_smul
    (structuralAdditiveSheaf (quadraticGluedCurve (K := K) n)) (quadraticCoherentScalarAction (K := K) n)]
  rw [quadraticCoherentScalarAction_apply]
  rw [map_mul, quadraticCoherentOverlapSectionsIso_constant]
  exact (Algebra.smul_def a (quadraticCoherentOverlapZeroEquiv (K := K) n x)).symm

def quadraticCoherentOverlapZeroLinearEquiv (n : ℕ) :
    (structuralAdditiveSheaf (quadraticGluedCurve (K := K) n)).H'.{0} 0 (quadraticCoherentOverlapOpen (K := K) n)
      ≃ₗ[K] QuadraticAffineOverlap K n :=
  { quadraticCoherentOverlapZeroEquiv (K := K) n with
    map_smul' := quadraticCoherentOverlapZeroEquiv_smul (K := K) n }

def quadraticCoherentOverlapBoundaryLinearMap (n : ℕ) :
    QuadraticAffineOverlap K n →ₗ[K] QuadraticCoherentHOne (K := K) n :=
  (mayerVietorisBoundaryLinearMap (structuralAdditiveSheaf (quadraticGluedCurve (K := K) n))
    (quadraticCoherentScalarAction (K := K) n) (quadraticCoherentMayerVietorisSquare (K := K) n) 0 1 rfl).comp
    (quadraticCoherentOverlapZeroLinearEquiv (K := K) n).symm.toLinearMap

theorem quadraticCoherentOverlapBoundaryLinearMap_toAddMonoidHom (n : ℕ) :
    (quadraticCoherentOverlapBoundaryLinearMap (K := K) n).toAddMonoidHom =
      quadraticCoherentOverlapBoundary (K := K) n := rfl

end Suzuki
