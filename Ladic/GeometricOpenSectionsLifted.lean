/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.GeometricOpenSections
public import Ladic.GeometricOpenSectionsCategorical

/-! Lift the generic open-section comparison before specializing the module
to an affine tilde sheaf. All scalar-instance matching happens here with an
abstract geometric module. -/

@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.Scheme

variable {X : Scheme.{u}} (F : X.Modules) (U : X.Opens)

/-- The open-pullback comparison with its carrier universe raised,
retaining the exact restricted scalar action from the open's ring iso. -/
def geometricOpenLiftedSectionsIso :
    ringIsoLiftedModule U.topIso
        ((SheafOfModules.evaluation U.toScheme.ringCatSheaf (op ⊤)).obj
          ((Scheme.Modules.pullback U.ι).obj F)) ≅
      moduleCatULift (F.val.obj (op U)) :=
  ringIsoLiftedModuleIsoOfSource U.topIso
    ((SheafOfModules.evaluation U.toScheme.ringCatSheaf (op ⊤)).obj
      ((Scheme.Modules.pullback U.ι).obj F))
    (F.val.obj (op U)) _ (Iso.refl _)
    (geometricOpenSectionsIso F U)

/-- This lifted map is exactly the original geometric comparison on sections. -/
theorem geometricOpenLiftedSectionsIso_down
    (x : ringIsoLiftedModule U.topIso
      ((SheafOfModules.evaluation U.toScheme.ringCatSheaf (op ⊤)).obj
        ((Scheme.Modules.pullback U.ι).obj F))) :
    ((geometricOpenLiftedSectionsIso F U).hom x).down =
      (geometricOpenSectionsIso F U).hom x.down :=
  ringIsoLiftedModuleIsoOfSource_down U.topIso
    ((SheafOfModules.evaluation U.toScheme.ringCatSheaf (op ⊤)).obj
      ((Scheme.Modules.pullback U.ι).obj F))
    (F.val.obj (op U)) _ (Iso.refl _) (geometricOpenSectionsIso F U) x

end Ladic
