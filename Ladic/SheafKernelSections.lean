/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Submodule
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
public import Mathlib.Algebra.Category.ModuleCat.Kernels
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-! A concrete kernel of sheaves of modules, with its section modules. The
sheaf condition follows from the kernel universal property. -/
@[expose] public noncomputable section
namespace Ladic
open CategoryTheory CategoryTheory.Limits
universe u v
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {R : Sheaf J RingCat.{u}} {M N : SheafOfModules.{u} R}

def sheafKernelSubmodule (f : M ⟶ N) : M.val.Submodule where
  obj U := (f.val.app U).hom.ker
  map {X Y} a := by
    intro m hm
    change f.val.app Y (M.val.map a m) = 0
    rw [PresheafOfModules.naturality_apply]
    change N.val.map a (f.val.app X m) = 0
    rw [show f.val.app X m = 0 from hm, map_zero]

def sheafKernelFork (f : M ⟶ N) : KernelFork f.val :=
  KernelFork.ofι (sheafKernelSubmodule f).ι (by
    ext U m
    exact m.property)

def sheafKernelForkIsLimit (f : M ⟶ N) : IsLimit (sheafKernelFork f) := by
  apply PresheafOfModules.evaluationJointlyReflectsLimits
  intro U
  exact (KernelFork.isLimitMapConeEquiv _ _).symm
    (ModuleCat.kernelIsLimit (f.val.app U))

def sheafConcreteKernel (f : M ⟶ N) : SheafOfModules.{u} R where
  val := (sheafKernelSubmodule f).toPresheafOfModules
  isSheaf := PresheafOfModules.isSheaf_of_isLimit (sheafKernelForkIsLimit f)
    (fun j => by cases j <;> first | exact M.isSheaf | exact N.isSheaf)

def sheafConcreteKernelι (f : M ⟶ N) : sheafConcreteKernel f ⟶ M :=
  ⟨(sheafKernelSubmodule f).ι⟩

theorem sheafConcreteKernelι_comp (f : M ⟶ N) : sheafConcreteKernelι f ≫ f = 0 := by
  ext U m
  exact m.property

theorem sheafConcreteKernel_sections (f : M ⟶ N) (U : Cᵒᵖ) :
    (sheafConcreteKernel f).val.obj U = ModuleCat.of (R.obj.obj U) (f.val.app U).hom.ker := rfl

end Ladic
