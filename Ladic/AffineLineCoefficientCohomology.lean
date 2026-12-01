/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.AffineLineCompactification
public import Ladic.RelativeCompactificationCohomology

@[expose] public section

/-! Coefficient cohomology along an affine line using its constructed projective
compactification. This is the functor j! followed by R^n p*. No assertion about
them is encoded here. -/
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic
variable (R K : Type u) [CommRing R] [CommRing K]
  [TopologicalSpace K] [IsTopologicalRing K]

noncomputable def affineLineCoefficientCohomologyFunctor (n : ℕ) :
    SheafOfModules.{u+1} (largeCoefficientRing (Spec (.of (Polynomial R))) K) ⥤
      SheafOfModules.{u+1} (largeCoefficientRing (Spec (.of R)) K) :=
  relativeCompactificationCohomologyFunctor K _ (affineLineCompactification R) n

instance affineLineCoefficientCohomologyFunctor_additive (n : ℕ) :
    (affineLineCoefficientCohomologyFunctor R K n).Additive := by
  unfold affineLineCoefficientCohomologyFunctor
  infer_instance

noncomputable def affineLineCoefficientCohomologyZeroIso :
    affineLineCoefficientCohomologyFunctor R K 0 ≅
      largeCoefficientOpenExtension K (affineLineProjectiveInclusion R) ⋙
        largeCoefficientPushforward K (projectiveLineStructureMap R) :=
  relativeCompactificationCohomologyZeroIso K _ (affineLineCompactification R)

end Ladic
