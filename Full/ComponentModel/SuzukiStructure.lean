/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.ComponentModel.SuzukiModel

/-! # The generic affine map lies over `Spec O`

`suzukiGenericAffine_structure`: `Spec A → 𝒞_z → Spec O` is `Spec` of the
composite `O → Ω → A`. This is the hypothesis of `outerNormalization_extend`. -/
noncomputable section
namespace Suzuki.ComponentModel
open Suzuki Polynomial Ladic Katz.GaussChartSpecialization Katz.ComponentModel
  CategoryTheory AlgebraicGeometry
open scoped TensorProduct
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

variable (n : ℕ) (hn : 1 ≤ n) [Fintype (SuzukiField n)ˣ]
  {Ω : Type} [Field Ω] [CharP Ω 2] [Algebra (OuterChartField n) Ω]
  (w : Valuation Ω NNReal)
  (extendsValue : ∀ x, w (algebraMap (OuterChartField n) Ω x) =
    originalSuzukiSecondRealValuation n x)
  (z : (SuzukiField n)ˣ)

local notation "O" => w.valuationSubring
local notation "A" => OuterGeometricAlgebra n Ω

theorem algebraMap_valuationSubring_outer :
    algebraMap O A = (algebraMap (Polynomial Ω) A).comp
      (Polynomial.C.comp w.valuationSubring.subtype) := by
  ext o
  rw [IsScalarTower.algebraMap_apply O Ω A, IsScalarTower.algebraMap_apply Ω (Polynomial Ω) A]
  rfl

theorem suzukiGenericAffine_structure :
    suzukiGenericAffine n hn w extendsValue z ≫ suzukiComponentStructure n hn w extendsValue z =
      Spec.map (CommRingCat.ofHom (algebraMap O A)) := by
  rw [suzukiGenericAffine, Category.assoc, asCoverAffineChart_structure]
  simp only [coverAProjection, asAffineStructure, ← Spec.map_comp]
  congr 1
  ext1
  rw [algebraMap_valuationSubring_outer]
  change ((suzukiAffineMap n hn w extendsValue z).comp
    (((algebraMap (asAffineRing O 2 (compF₀ n hn w extendsValue z)) (compAffineRing n hn w extendsValue z)).comp
      (algebraMap O[X] (asAffineRing O 2 (compF₀ n hn w extendsValue z)))).comp C)) = _
  rw [← IsScalarTower.algebraMap_eq, ← RingHom.comp_assoc, suzukiAffineMap_base]
  ext o
  simp [discCoord]

end Suzuki.ComponentModel

#print axioms Suzuki.ComponentModel.suzukiGenericAffine_structure
