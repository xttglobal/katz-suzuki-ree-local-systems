/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.ActualSpecAlgebraBaseChangeNaturality

/-! Base change of a specified affine open immersion is its coefficient
tensor spectrum. The chart retains the projection onto the original
affine spectrum. -/
noncomputable section
namespace Ladic
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
universe u
variable {X : Scheme.{u}} (K B A : Type u)
  [CommRing K] [CommRing B] [CommRing A] [Algebra K B] [Algebra K A]
  (f : X ⟶ Spec (CommRingCat.of K))
  (j : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion j]
  (hj : j ≫ f = Spec.map (CommRingCat.ofHom (algebraMap K A)))

include hj in
private theorem open_structure :
    j.opensRange.ι ≫ f =
      j.isoOpensRange.inv ≫ Spec.map (CommRingCat.ofHom (algebraMap K A)) := by
  calc
    _ = (j.isoOpensRange.inv ≫ j) ≫ f :=
      congrArg (fun a => a ≫ f) j.isoOpensRange_inv_comp.symm
    _ = j.isoOpensRange.inv ≫ (j ≫ f) := Category.assoc _ _ _
    _ = _ := congrArg (fun a => j.isoOpensRange.inv ≫ a) hj

def actualOpenSpecAlgebraBaseChangeCoordinateIso :
    pullback (j.opensRange.ι ≫ f)
      (Spec.map (CommRingCat.ofHom (algebraMap K B))) ≅
    pullback (Spec.map (CommRingCat.ofHom (algebraMap K A)))
      (Spec.map (CommRingCat.ofHom (algebraMap K B))) :=
  asIso (pullback.map _ _ _ _ j.isoOpensRange.inv (𝟙 _) (𝟙 _)
    ((Category.comp_id _).trans (open_structure K A f j hj))
    (by rw [Category.comp_id, Category.id_comp]))

def actualOpenSpecAlgebraBaseChangeChartIso :
    (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap K B))) ⁻¹ᵁ
      j.opensRange).toScheme ≅ Spec (CommRingCat.of (B ⊗[K] A)) :=
  actualSchemePullbackOpenRestrictionIso f _ j.opensRange ≪≫
    actualOpenSpecAlgebraBaseChangeCoordinateIso K B A f j hj ≪≫
      actualSpecAlgebraBaseChangeIso K B A

private theorem coordinate_hom_fst :
    (actualOpenSpecAlgebraBaseChangeCoordinateIso K B A f j hj).hom ≫
      pullback.fst _ _ = pullback.fst _ _ ≫ j.isoOpensRange.inv := by
  dsimp [actualOpenSpecAlgebraBaseChangeCoordinateIso]
  exact pullback.lift_fst _ _ _

theorem actualOpenSpecAlgebraBaseChangeChartIso_hom_projection :
    (actualOpenSpecAlgebraBaseChangeChartIso K B A f j hj).hom ≫
      Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight : A →ₐ[K] B ⊗[K] A).toRingHom) =
    ((pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap K B)))) ∣_ j.opensRange) ≫
      j.isoOpensRange.inv := by
  let E := actualSpecAlgebraBaseChangeIso K B A
  have he : E.hom ≫ Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.includeRight : A →ₐ[K] B ⊗[K] A).toRingHom) =
      pullback.fst _ _ := by
    rw [← actualSpecAlgebraBaseChangeIso_inv_fst K B A]
    exact E.hom_inv_id_assoc _
  simp only [actualOpenSpecAlgebraBaseChangeChartIso, Iso.trans_hom, Category.assoc]
  rw [he, coordinate_hom_fst K B A f j hj]
  rw [← Category.assoc, actualSchemePullbackOpenRestrictionIso_hom_fst]

end Ladic
