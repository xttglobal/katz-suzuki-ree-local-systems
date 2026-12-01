/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.RationalLocalGlobalMap
public import Ree.RationalConstantField

@[expose] public noncomputable section

namespace Ree.RationalEquationField

open CategoryTheory AlgebraicGeometry

theorem localToGlued_constants (n : ℕ) :
    localToGlued n ≫ equationStructure n = constantsStructureMap n := by
  rw [localToGlued, Category.assoc, affineChart_structure, localToAffine_constants]

/-- The generic-point map lies over the constructed constant-field embedding. -/
theorem equationGenericPoint_constants (n : ℕ) :
    equationGenericPoint n ≫ equationStructure n =
      Spec.map (CommRingCat.ofHom
        (algebraMap (LaurentTower.Constants n) (embeddedField n))) := by
  rw [← localToGlued_generic, Category.assoc, localToGlued_constants]
  change Spec.map (CommRingCat.ofHom (algebraMap (valuationRing n) (embeddedField n))) ≫
      Spec.map (CommRingCat.ofHom (constantIntegralMap n)) = _
  rw [← Spec.map_comp]
  congr 1

end Ree.RationalEquationField
