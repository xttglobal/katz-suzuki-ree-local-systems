/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.NativeRationalBaseLaurentFrameTransition
import Ladic.OpenAffineChartConstants

/-! Base constants in the original rational base overlap have their
Laurent constant coordinates. -/
noncomputable section
namespace Ree.InfinityChart.RationalBase
open Ladic CategoryTheory AlgebraicGeometry Opposite
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {K : Type} [Field K] [CharP K 3]

theorem nativeRationalBaseOverlap_structure :
    (negative (K := K) ≫ affine) ≫ structureMap =
      Spec.map (CommRingCat.ofHom (LaurentPolynomial.C : K →+* LaurentPolynomial K)) := by
  rw [Category.assoc, affine_structure]
  change Spec.map (CommRingCat.ofHom (oppositeCoordinate (K := K))) ≫
    Spec.map (CommRingCat.ofHom (Polynomial.C : K →+* Polynomial K)) = _
  rw [← Spec.map_comp]
  congr 1
  ext a
  simp [oppositeCoordinate]

theorem nativeRationalBaseOverlapSectionsIso_constant (a : K) :
    (nativeRationalBaseOverlapSectionsIso (K := K)).hom
      (structuralConstantSection (base (K := K)) (schemeGlobalConstants structureMap)
        (affine.opensRange ⊓ infinity.opensRange) a) = LaurentPolynomial.C a := by
  let j := negative (K := K) ≫ affine
  let h := originalRationalNormOverlap_range (K := K)
  have ht : (base (K := K)).presheaf.map (eqToIso h).op.hom
      (structuralConstantSection (base (K := K)) (schemeGlobalConstants structureMap)
        (affine.opensRange ⊓ infinity.opensRange) a) =
    structuralConstantSection (base (K := K)) (schemeGlobalConstants structureMap)
      j.opensRange a :=
    structuralConstantSection_res (base (K := K)) (schemeGlobalConstants structureMap)
      (eqToIso h).op.hom.unop a
  change (openAffineChartSectionsIso j).hom
    ((base (K := K)).presheaf.map (eqToIso h).op.hom
      (structuralConstantSection (base (K := K)) (schemeGlobalConstants structureMap)
        (affine.opensRange ⊓ infinity.opensRange) a)) = _
  rw [ht]
  exact openAffineChartSectionsIso_constant j structureMap
    (CommRingCat.ofHom (LaurentPolynomial.C : K →+* LaurentPolynomial K))
    nativeRationalBaseOverlap_structure a

end Ree.InfinityChart.RationalBase
