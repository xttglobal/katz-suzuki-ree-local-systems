/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.GeometricProetaleModuleAffine
public import Ladic.TildePullbackSectionsFiniteProjective

/-! Canonical universe lifting of the tensor/geometric-sections
comparison. The lifted coefficients are exactly those of the structural
pro-etale module, and tensor restriction commutes with this lifting. -/

@[expose] public noncomputable section
universe u v
namespace Ladic
open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.Scheme TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

section Algebra
variable (R A M : Type u) [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module R M]

/-- Lifting the coefficient ring commutes canonically with scalar extension,
as an equivalence linear over the lifted coefficient ring itself. -/
def uliftAlgebraTensorEquiv :
    (ULift.{v} A ⊗[R] M) ≃ₗ[ULift.{v} A] ULift.{v} (A ⊗[R] M) :=
  (AlgebraTensorModule.congr
    (ULift.moduleEquiv : ULift.{v} A ≃ₗ[ULift.{v} A] A)
    (LinearEquiv.refl R M)).trans
      (ULift.moduleEquiv : ULift.{v} (A ⊗[R] M) ≃ₗ[ULift.{v} A] A ⊗[R] M).symm

@[simp] theorem uliftAlgebraTensorEquiv_tmul (a : ULift.{v} A) (m : M) :
    uliftAlgebraTensorEquiv.{u,v} R A M (a ⊗ₜ[R] m) =
      ULift.up (a.down ⊗ₜ[R] m) := rfl

variable {R A M} {B N : Type u} [CommRing B] [Algebra R B]
  [AddCommGroup N] [Module R N]

/-- The canonical lifted algebra map, using the same definition as
CommAlgCat's universe-lift functor. -/
def uliftCoefficientAlgHom (f : A →ₐ[R] B) : ULift.{v} A →ₐ[R] ULift.{v} B :=
  ULift.algEquiv.symm.toAlgHom.comp (f.comp ULift.algEquiv.toAlgHom)

/-- Universe lifting commutes with both coefficient restriction and module
maps, on every tensor (not merely on elementary tensors). -/
theorem uliftAlgebraTensorEquiv_naturality (f : A →ₐ[R] B) (g : M →ₗ[R] N)
    (x : ULift.{v} A ⊗[R] M) :
    (uliftAlgebraTensorEquiv.{u,v} R B N
      (TensorProduct.map (uliftCoefficientAlgHom.{u,v} f).toLinearMap g x)).down =
      TensorProduct.map f.toLinearMap g
        (uliftAlgebraTensorEquiv.{u,v} R A M x).down := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a m => rfl
  | add x y hx hy => simp only [map_add, ULift.add_down, hx, hy]

end Algebra

/-- Raising both modules and the coefficient ring preserves a linear
equivalence. This is just ULift applied to the original map and inverse. -/
def uliftCoefficientLinearEquiv {A M N : Type u} [CommRing A]
    [AddCommGroup M] [AddCommGroup N] [Module A M] [Module A N]
    (e : M ≃ₗ[A] N) : ULift.{v} M ≃ₗ[ULift.{v} A] ULift.{v} N where
  toFun x := ULift.up (e x.down)
  invFun y := ULift.up (e.symm y.down)
  left_inv x := by apply ULift.ext; exact e.symm_apply_apply x.down
  right_inv y := by apply ULift.ext; exact e.apply_symm_apply y.down
  map_add' x y := by apply ULift.ext; exact e.map_add x.down y.down
  map_smul' r x := by apply ULift.ext; exact e.map_smul r.down x.down

@[simp] theorem uliftCoefficientLinearEquiv_apply {A M N : Type u} [CommRing A]
    [AddCommGroup M] [AddCommGroup N] [Module A M] [Module A N]
    (e : M ≃ₗ[A] N) (x : ULift.{v} M) :
    uliftCoefficientLinearEquiv.{u,v} e x = ULift.up (e x.down) := rfl

section Geometry
variable {X : Scheme.{u}} {R : CommRingCat.{u}} (f : X ⟶ Spec R)
  (M : ModuleCat.{u} R) [Module.Finite R M] [Module.Projective R M]

/-- The canonical geometric sections comparison in the coefficient universe
used by structural pro-etale modules. It is linear over ULift Γ(X,O). -/
def tildePullbackLiftedTensorSectionsEquiv :
    (ULift.{u+1} (affineMapSectionAlgebra f) ⊗[R] M) ≃ₗ[
      ULift.{u+1} (affineMapSectionAlgebra f)]
      ULift.{u+1} ((SheafOfModules.evaluation X.ringCatSheaf (op ⊤)).obj
        ((Scheme.Modules.pullback f).obj (tilde M))) :=
  (uliftAlgebraTensorEquiv.{u,u+1} R (affineMapSectionAlgebra f) M).trans
    (uliftCoefficientLinearEquiv.{u,u+1} (tildePullbackTensorSectionsIso f M).toLinearEquiv)

/-- The lifted comparison uses exactly the original geometric map. -/
theorem tildePullbackLiftedTensorSectionsEquiv_down
    (x : ULift.{u+1} (affineMapSectionAlgebra f) ⊗[R] M) :
    (tildePullbackLiftedTensorSectionsEquiv f M x).down =
      (tildePullbackTensorSectionsIso f M).hom
        (uliftAlgebraTensorEquiv.{u,u+1} R (affineMapSectionAlgebra f) M x).down := rfl

end Geometry

section Proetale
variable (R : Type u) [CommRing R] (M : Type u) [AddCommGroup M] [Module R M]

/-- Compatibility with the restriction maps of the pro-etale structural
tensor presheaf. -/
theorem affineProetaleModule_uliftTensor_restriction
    {U V : (Spec (.of R)).ProEtᵒᵖ} (f : U ⟶ V)
    (x : (affineProetaleModulePresheaf R M).obj U) :
    (uliftAlgebraTensorEquiv.{u,u+1} R ((affineProetaleSmallAlgebraPresheaf R).obj V) M
      ((affineProetaleModulePresheaf R M).map f x)).down =
      TensorProduct.map
        ((affineProetaleSmallAlgebraPresheaf R).map f).hom.toLinearMap LinearMap.id
        (uliftAlgebraTensorEquiv.{u,u+1} R ((affineProetaleSmallAlgebraPresheaf R).obj U) M x).down :=
  uliftAlgebraTensorEquiv_naturality.{u,u+1}
    ((affineProetaleSmallAlgebraPresheaf R).map f).hom LinearMap.id x

/-- The lifted geometric sections carry the large structural-ring action.
The evaluation module fixes its scalar instance explicitly. -/
instance affineProetaleGeometricSectionsModule (U : (Spec (.of R)).ProEt) :
    Module ((largeProetaleStructureRing (Spec (.of R))).obj.obj (op U))
      (ULift.{u+1} ((SheafOfModules.evaluation U.left.ringCatSheaf (op ⊤)).obj
        ((Scheme.Modules.pullback U.hom).obj (tilde (ModuleCat.of R M))))) :=
  inferInstanceAs (Module (ULift.{u+1} (U.left.ringCatSheaf.obj.obj (op ⊤)))
    (ULift.{u+1} ((SheafOfModules.evaluation U.left.ringCatSheaf (op ⊤)).obj
      ((Scheme.Modules.pullback U.hom).obj (tilde (ModuleCat.of R M))))))

variable [Module.Finite R M] [Module.Projective R M]

/-- The structural pro-etale module has the geometric pullback sections on every
object, via the canonical comparison, with its full scalar action. -/
def affineProetaleModuleGeometricSectionsEquiv (U : (Spec (.of R)).ProEt) :
    (affineProetaleModule R M).val.obj (op U) ≃ₗ[
      (largeProetaleStructureRing (Spec (.of R))).obj.obj (op U)]
      ULift.{u+1} ((SheafOfModules.evaluation U.left.ringCatSheaf (op ⊤)).obj
        ((Scheme.Modules.pullback U.hom).obj (tilde (ModuleCat.of R M)))) :=
  tildePullbackLiftedTensorSectionsEquiv U.hom (ModuleCat.of R M)

end Proetale
end Ladic
