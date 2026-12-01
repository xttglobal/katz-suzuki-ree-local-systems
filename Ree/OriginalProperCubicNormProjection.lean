/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.OriginalCubicProjectionFlat
import Ree.ProperCubicStructureTransportCompatibility

/-! The finite flat cubic projection on the same original proper-curve
interface. This is the geometric projection needed for a Picard norm
construction. -/
noncomputable section
namespace Ree.InfinityChart
open CategoryTheory AlgebraicGeometry
variable {K : Type} [Field K] [CharP K 3]
variable (n : ℕ) (s : K) (hs : s ≠ 0)

def originalProperCubicNormProjection :
    properCubicScheme n s hs ⟶ RationalBase.base (K := K) :=
  (eqToIso (properCubicScheme_eq n s hs)).hom ≫ cubicMap n s hs

instance originalProperCubicNormProjection_finite :
    IsFinite (originalProperCubicNormProjection n s hs) := by
  unfold originalProperCubicNormProjection
  infer_instance

instance originalProperCubicNormProjection_flat :
    Flat (originalProperCubicNormProjection n s hs) := by
  unfold originalProperCubicNormProjection
  infer_instance

theorem originalProperCubicNormProjection_over :
    originalProperCubicNormProjection n s hs ≫ RationalBase.structureMap =
      properCubicStructure n s hs := by
  unfold originalProperCubicNormProjection
  rw [Category.assoc, cubicMap_structure]
  exact properCubicStructure_transport n s hs

end Ree.InfinityChart
