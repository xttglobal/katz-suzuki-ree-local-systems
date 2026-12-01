/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.GeometricProetaleModuleComparisonTransport
public import Ladic.GmTorsorZariskiModuleCoefficients

/-! Isolate section modules before specializing geometric comparisons. The
maps below are identity maps on elements, proved for abstract module sheaves
so no geometric inverse is unfolded to compare scalar instances. -/

@[expose] public noncomputable section
universe u v w t
namespace Ladic
open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

section Copy
variable {C : Type w} [Category.{t} C] {R : Cᵒᵖ ⥤ RingCat.{u}}
  (A : PresheafOfModules.{v} R) (B : ∀ U, ModuleCat.{v} (R.obj U))
  (e : ∀ U, A.obj U ≅ B U)

/-- The copy construction has exactly the prescribed module at each
object, independently of the isomorphisms used for its restriction maps. -/
def geometricModuleCopyPresheafObjIso (U : Cᵒᵖ) :
    (geometricModuleCopyPresheaf A B e).obj U ≅ B U :=
  LinearEquiv.toModuleIso
    (X₁ := (geometricModuleCopyPresheaf A B e).obj U) (X₂ := B U)
    { toAddEquiv := AddEquiv.refl (B U)
      map_smul' := fun _ _ => rfl }

@[simp] theorem geometricModuleCopyPresheafObjIso_hom_apply (U : Cᵒᵖ) (x : B U) :
    (geometricModuleCopyPresheafObjIso A B e U).hom x = x := rfl
end Copy

/-- Coefficient restriction on an open has the original section module
with the displayed restricted scalar action. -/
def proetaleZariskiNativeModuleSectionIso (X : Scheme.{u})
    (N : SheafOfModules.{v} (frameCoefficientRing (largeProetaleStructureRing X)))
    (U : X.Opens) :
    ((proetaleZariskiNativeModuleRestriction X).obj N).val.obj (op U) ≅
      (ModuleCat.restrictScalars ((proetaleZariskiNativeCoefficientMap X).app (op U))).obj
        (N.val.obj (op (ProEt.mk U.ι))) :=
  LinearEquiv.toModuleIso
    (X₁ := ((proetaleZariskiNativeModuleRestriction X).obj N).val.obj (op U))
    (X₂ := (ModuleCat.restrictScalars
      ((proetaleZariskiNativeCoefficientMap X).app (op U))).obj
        (N.val.obj (op (ProEt.mk U.ι))))
    { toAddEquiv := AddEquiv.refl (N.val.obj (op (ProEt.mk U.ι)))
      map_smul' := fun _ _ => rfl }

@[simp] theorem proetaleZariskiNativeModuleSectionIso_hom_apply (X : Scheme.{u})
    (N : SheafOfModules.{v} (frameCoefficientRing (largeProetaleStructureRing X)))
    (U : X.Opens) (x : N.val.obj (op (ProEt.mk U.ι))) :
    (proetaleZariskiNativeModuleSectionIso X N U).hom x = x := rfl

end Ladic
