/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-! The adjoint of the restricted unit Iso is the original scheme
structural ring map on every open. This computes the ordinary unit
coefficient used by the original matching-module clutching map. -/
noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry
universe u
variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]

 theorem nativeRestrictedUnitIso_apply (U : X.Opens)
    (x : Γ(Scheme.Modules.restrict (SheafOfModules.unit Y.ringCatSheaf) f, U)) :
    (Scheme.Modules.restrictUnitIso f).hom.app U x = (f.appIso U).hom x := rfl

 theorem nativeRestrictedUnitAdjointCoefficient (U : Y.Opens) (x : Γ(Y, U)) :
    (((Scheme.Modules.restrictAdjunction f).homEquiv _ _)
      (Scheme.Modules.restrictUnitIso f).hom).app U x = f.app U x := by
  change (f.appIso (f ⁻¹ᵁ U)).hom
    (Y.presheaf.map (homOfLE (f.image_preimage_le U)).op x) = f.app U x
  let E := (f.appIso (f ⁻¹ᵁ U)).commRingCatIsoToRingEquiv
  have hx : E.symm (f.app U x) =
      Y.presheaf.map (homOfLE (f.image_preimage_le U)).op x :=
    ConcreteCategory.congr_hom (f.app_appIso_inv U) x
  exact (congrArg E hx.symm).trans (E.apply_symm_apply (f.app U x))

end Ladic
