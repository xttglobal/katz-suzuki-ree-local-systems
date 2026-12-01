/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ProjectiveLineChartInverse
public import Ladic.ProperCompactification

@[expose] public section

/-! A proper compactification of the affine line over every commutative ring. -/
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme HomogeneousLocalization
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace Ladic
variable (R : Type u) [CommRing R]
attribute [local instance] MvPolynomial.gradedAlgebra

noncomputable def affineLineProjectiveInclusion : Spec (.of (Polynomial R)) ⟶ projectiveLine R :=
  (Scheme.Spec.mapIso (projectiveLineChartEquiv R).toCommRingCatIso.op).inv ≫
    Proj.awayι (projectiveLineGrading R) (MvPolynomial.X false)
      (MvPolynomial.isHomogeneous_X R false) (by decide)

instance affineLineProjectiveInclusion_isOpenImmersion :
    IsOpenImmersion (affineLineProjectiveInclusion R) := by
  unfold affineLineProjectiveInclusion
  infer_instance

theorem affineLineProjectiveInclusion_over :
    affineLineProjectiveInclusion R ≫ projectiveLineStructureMap R =
      Spec.map (CommRingCat.ofHom (Polynomial.C : R →+* Polynomial R)) := by
  unfold affineLineProjectiveInclusion projectiveLineStructureMap
  rw [Category.assoc, ← Category.assoc (Proj.awayι ..), Proj.awayι_toSpecZero]
  change Spec.map (CommRingCat.ofHom (projectiveLineChartEquiv R).symm.toRingHom) ≫
      (Spec.map (CommRingCat.ofHom (fromZeroRingHom (projectiveLineGrading R) _)) ≫
        Spec.map (CommRingCat.ofHom (projectiveLineConstantEquiv R).toRingHom)) = _
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  exact RingHom.ext (projectiveLineChartToPolynomial_constant R)

noncomputable def affineLineCompactification :
    ProetaleCompactification (Spec.map (CommRingCat.ofHom (Polynomial.C : R →+* Polynomial R))) where
  ambient := projectiveLine R
  inclusion := affineLineProjectiveInclusion R
  structureMap := projectiveLineStructureMap R
  isOpenImmersion := inferInstance
  isProper := inferInstance
  fac := affineLineProjectiveInclusion_over R

end Ladic

-- Critical checkpoint: the constructed compactification and its structural proofs.
