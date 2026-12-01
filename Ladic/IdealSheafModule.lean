/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.SheafKernelSections
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme

/-! The ideal module sheaf of a closed subscheme. Its sections on an
affine open are the given quasi-coherent ideal. -/
@[expose] public noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {X Y : Scheme.{u}}

def schemeStructureModuleMap (f : Y ⟶ X) :
    SheafOfModules.unit X.ringCatSheaf ⟶
      (Scheme.Modules.pushforward f).obj (SheafOfModules.unit Y.ringCatSheaf) :=
  SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom

def idealSheafModule (I : X.IdealSheafData) : X.Modules :=
  sheafConcreteKernel (schemeStructureModuleMap I.subschemeι)

def idealSheafModuleι (I : X.IdealSheafData) :
    idealSheafModule I ⟶ SheafOfModules.unit X.ringCatSheaf :=
  sheafConcreteKernelι (schemeStructureModuleMap I.subschemeι)

theorem idealSheafModuleι_comp (I : X.IdealSheafData) :
    idealSheafModuleι I ≫ schemeStructureModuleMap I.subschemeι = 0 :=
  sheafConcreteKernelι_comp _

theorem idealSheafModule_sections (I : X.IdealSheafData) (U : X.Opens) :
    (Γ(idealSheafModule I, U) : Type u) =
      RingHom.ker (I.subschemeι.app U).hom := rfl

theorem idealSheafModule_affine_sections (I : X.IdealSheafData) (U : X.affineOpens) :
    (Γ(idealSheafModule I, U.1) : Type u) = I.ideal U := by
  rw [idealSheafModule_sections, I.ker_subschemeι_app U]

theorem idealSheafModuleι_app (I : X.IdealSheafData) (U : X.Opens)
    (s : Γ(idealSheafModule I, U)) :
    (idealSheafModuleι I).app U s = s.val := rfl

end Ladic
