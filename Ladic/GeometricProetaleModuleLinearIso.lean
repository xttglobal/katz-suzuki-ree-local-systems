/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.GeometricProetaleModuleComparison

/-! Algebraic linear equivalences induce geometric module-sheaf
isomorphisms on the pro-etale site, with the original restriction maps. -/

@[expose] public noncomputable section
universe u v w t
namespace Ladic
open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

section Algebra
variable {C : Type w} [Category.{t} C] {R : Type u} [CommRing R]
  (A : Cᵒᵖ ⥤ CommAlgCat.{v} R)
  {M N : Type u} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]

/-- An algebraic equivalence gives an isomorphism of the scalar
extension presheaves, before any sheafification. -/
def algebraTensorPresheafIso (e : M ≃ₗ[R] N) :
    algebraTensorPresheaf A M ≅ algebraTensorPresheaf A N where
  hom := algebraTensorPresheafMap A e.toLinearMap
  inv := algebraTensorPresheafMap A e.symm.toLinearMap
  hom_inv_id := by
    rw [algebraTensorPresheafMap_comp]
    have he : e.symm.toLinearMap.comp e.toLinearMap = LinearMap.id := by
      ext x
      exact e.symm_apply_apply x
    rw [he, algebraTensorPresheafMap_id]
  inv_hom_id := by
    rw [algebraTensorPresheafMap_comp]
    have he : e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id := by
      ext x
      exact e.apply_symm_apply x
    rw [he, algebraTensorPresheafMap_id]
end Algebra

variable (R : Type u) [CommRing R]
  {M N : Type u} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
  [Module.Finite R M] [Module.Projective R M]
  [Module.Finite R N] [Module.Projective R N]

/-- The finite-projective tensor sheaves retain algebraic equivalences. -/
def affineProetaleModuleLinearIso (e : M ≃ₗ[R] N) :
    affineProetaleModule R M ≅ affineProetaleModule R N :=
  (SheafOfModules.fullyFaithfulForget _).preimageIso
    (algebraTensorPresheafIso (affineProetaleAlgebraPresheaf R) e)

/-- Linear equivalences act on the geometric pullback-section sheaves. -/
def geometricProetaleModuleLinearIso (e : M ≃ₗ[R] N) :
    geometricProetaleModule R M ≅ geometricProetaleModule R N :=
  (affineProetaleModuleGeometricIso R M).symm ≪≫
    affineProetaleModuleLinearIso R e ≪≫ affineProetaleModuleGeometricIso R N

end Ladic
