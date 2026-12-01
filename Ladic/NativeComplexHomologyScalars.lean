/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Homology.Linear
import Mathlib.Algebra.Homology.ShortComplex.Linear
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-! Homology of the homological complex respects the scalar
multiplication on its maps. -/
noncomputable section
namespace Ladic
open CategoryTheory
universe u v w
variable {R : Type w} [Semiring R] {C : Type u} [Category.{v} C]
  [Preadditive C] [CategoryTheory.Linear R C] [CategoryWithHomology C]
  {ι : Type*} {c : ComplexShape ι}

theorem nativeComplexHomology_map_smul {K L : HomologicalComplex C c}
    (a : R) (φ : K ⟶ L) (i : ι) :
    HomologicalComplex.homologyMap (a • φ) i =
      a • HomologicalComplex.homologyMap φ i := by
  have hsc : (HomologicalComplex.shortComplexFunctor C c i).map (a • φ) =
      a • (HomologicalComplex.shortComplexFunctor C c i).map φ := by
    ext <;> rfl
  change ShortComplex.homologyMap
    ((HomologicalComplex.shortComplexFunctor C c i).map (a • φ)) =
      a • ShortComplex.homologyMap ((HomologicalComplex.shortComplexFunctor C c i).map φ)
  rw [hsc, ShortComplex.homologyMap_smul]

end Ladic
