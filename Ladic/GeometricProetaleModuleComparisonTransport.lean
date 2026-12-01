/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.Algebra.Category.ModuleCat.Sheaf

/-! Transport a structural module presheaf along objectwise module isomorphisms.
The map formula and structural module isomorphism are retained explicitly. -/

@[expose] public noncomputable section
universe u v w t
namespace Ladic
open CategoryTheory Opposite
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {C : Type w} [Category.{t} C] {R : Cᵒᵖ ⥤ RingCat.{u}}
  (A : PresheafOfModules.{v} R) (B : ∀ U, ModuleCat.{v} (R.obj U))
  (e : ∀ U, A.obj U ≅ B U)

def geometricModuleCopyAbPresheaf : Cᵒᵖ ⥤ Ab.{v} :=
  A.presheaf.copyObj (fun U => (forget₂ (ModuleCat (R.obj U)) Ab).obj (B U))
    (fun U => (forget₂ (ModuleCat (R.obj U)) Ab).mapIso (e U))

def geometricModuleCopyAbIso : A.presheaf ≅ geometricModuleCopyAbPresheaf A B e :=
  A.presheaf.isoCopyObj _ _

/-- Pointwise module isomorphisms transport the full scalar-compatible
presheaf structure, including its functor laws. -/
def geometricModuleCopyPresheaf : PresheafOfModules.{v} R := by
  letI : ∀ U, Module (R.obj U) ((geometricModuleCopyAbPresheaf A B e).obj U) :=
    fun U => (B U).isModule
  refine PresheafOfModules.ofPresheaf (geometricModuleCopyAbPresheaf A B e) ?_
  intro U V f r x
  change (e V).hom (A.map f ((e U).inv (r • x))) =
    R.map f r • (e V).hom (A.map f ((e U).inv x))
  exact (congrArg (fun z => (e V).hom (A.map f z))
      ((e U).inv.hom.map_smul r x)).trans
    ((congrArg (fun z => (e V).hom z) (A.map_smul f r ((e U).inv x))).trans
      ((e V).hom.hom.map_smul (R.map f r) (A.map f ((e U).inv x))))

@[simp] theorem geometricModuleCopyPresheaf_map {U V : Cᵒᵖ} (f : U ⟶ V)
    (x : B U) :
    (geometricModuleCopyPresheaf A B e).map f x =
      (e V).hom (A.map f ((e U).inv x)) := rfl

/-- This is an isomorphism of structural module presheaves, not only of their
underlying sets. -/
def geometricModuleCopyPresheafIso : A ≅ geometricModuleCopyPresheaf A B e :=
  PresheafOfModules.isoMk e (by
    intro U V f
    ext x
    change (e V).hom (A.map f x) =
      (e V).hom (A.map f ((e U).inv ((e U).hom x)))
    exact congrArg (fun z => (e V).hom (A.map f z))
      ((e U).toLinearEquiv.symm_apply_apply x).symm)

variable (J : GrothendieckTopology C)

/-- Sheafness is retained because the underlying abelian presheaf is
canonically isomorphic to the original sheaf. -/
theorem geometricModuleCopyPresheaf_isSheaf (hA : Presheaf.IsSheaf J A.presheaf) :
    Presheaf.IsSheaf J (geometricModuleCopyPresheaf A B e).presheaf :=
  (Presheaf.isSheaf_of_iso_iff (geometricModuleCopyAbIso A B e)).mp hA

end Ladic
